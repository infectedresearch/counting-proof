"""Standalone executable model for the verified counting state machine.

The model intentionally works on abstract parser outcomes rather than raw chat
strings. A production parser maps a Discord message into one of:

- ``chatter``: not a count attempt
- ``expected``: syntactically valid and equal to the expected next count
- ``wrong``: syntactically valid but not the expected count
- ``invalid``: clearly a botched count attempt
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

FRESH = -1
NO_USER = -1
ROMAN = -1


class MessageKind(str, Enum):
    CHATTER = "chatter"
    EXPECTED = "expected"
    WRONG = "wrong"
    INVALID = "invalid"


class EffectKind(str, Enum):
    CHATTER = "chatter"
    CORRECT = "correct"
    FAIL = "fail"
    SET_BASE = "setbase"
    UNDO_OK = "undo_ok"
    UNDO_BLOCKED = "undo_blocked"


@dataclass(frozen=True)
class UndoSnapshot:
    pre_current: int
    pre_base: int
    pre_last_user: int
    pre_run: int
    post_fail_run: int
    fail_cursor: int


@dataclass(frozen=True)
class State:
    current: int = FRESH
    base: int = 10
    last_user: int = NO_USER
    run: int = 1
    high: int = 0
    cursor: int = 0
    undo: UndoSnapshot | None = None


@dataclass(frozen=True)
class Effect:
    kind: EffectKind
    from_current: int
    to_current: int
    from_run: int
    to_run: int
    from_base: int
    to_base: int
    from_cursor: int
    to_cursor: int


@dataclass(frozen=True)
class StepResult:
    state: State
    effect: Effect


@dataclass(frozen=True)
class MessageAction:
    user: int
    kind: MessageKind
    fail_base: int = 10


@dataclass(frozen=True)
class SetBaseAction:
    base: int


@dataclass(frozen=True)
class UndoAction:
    pass


Action = MessageAction | SetBaseAction | UndoAction


def start_value(base: int) -> int:
    return 1 if base == ROMAN else 0


def expected_value(current: int, base: int) -> int:
    return start_value(base) if current == FRESH else current + 1


def valid_action(action: Action) -> bool:
    if isinstance(action, MessageAction):
        return action.user >= 0
    return True


def invariant(state: State) -> bool:
    if state.current < FRESH:
        return False
    if state.last_user < NO_USER:
        return False
    if state.run < 1:
        return False
    if state.high < 0:
        return False
    if state.cursor < 0:
        return False
    if state.current == FRESH and state.last_user != NO_USER:
        return False
    if state.current >= 0 and state.high < state.current:
        return False
    if state.undo is not None:
        undo = state.undo
        if undo.pre_current < FRESH:
            return False
        if undo.pre_last_user < NO_USER:
            return False
        if undo.pre_run < 1:
            return False
        if undo.post_fail_run != undo.pre_run + 1:
            return False
        if undo.fail_cursor < 0:
            return False
        if undo.pre_current == FRESH and undo.pre_last_user != NO_USER:
            return False
        if undo.pre_current >= 0 and state.high < undo.pre_current:
            return False
    return True


def is_correct(state: State, action: MessageAction) -> bool:
    return action.kind == MessageKind.EXPECTED and action.user != state.last_user


def _effect(kind: EffectKind, before: State, after: State) -> Effect:
    return Effect(
        kind=kind,
        from_current=before.current,
        to_current=after.current,
        from_run=before.run,
        to_run=after.run,
        from_base=before.base,
        to_base=after.base,
        from_cursor=before.cursor,
        to_cursor=after.cursor,
    )


def step(state: State, action: Action) -> StepResult:
    if isinstance(action, MessageAction):
        if action.kind == MessageKind.CHATTER:
            after = State(
                current=state.current,
                base=state.base,
                last_user=state.last_user,
                run=state.run,
                high=state.high,
                cursor=state.cursor + 1,
                undo=state.undo,
            )
            return StepResult(after, _effect(EffectKind.CHATTER, state, after))

        if is_correct(state, action):
            new_count = expected_value(state.current, state.base)
            after = State(
                current=new_count,
                base=state.base,
                last_user=action.user,
                run=state.run,
                high=max(state.high, new_count),
                cursor=state.cursor + 1,
                undo=state.undo,
            )
            return StepResult(after, _effect(EffectKind.CORRECT, state, after))

        after_cursor = state.cursor + 1
        next_run = state.run + 1
        undo = UndoSnapshot(
            pre_current=state.current,
            pre_base=state.base,
            pre_last_user=state.last_user,
            pre_run=state.run,
            post_fail_run=next_run,
            fail_cursor=after_cursor,
        )
        after = State(
            current=FRESH,
            base=action.fail_base,
            last_user=NO_USER,
            run=next_run,
            high=state.high,
            cursor=after_cursor,
            undo=undo,
        )
        return StepResult(after, _effect(EffectKind.FAIL, state, after))

    if isinstance(action, SetBaseAction):
        if state.current <= 0:
            after = State(
                current=FRESH,
                base=action.base,
                last_user=NO_USER,
                run=state.run + 1,
                high=state.high,
                cursor=state.cursor,
                undo=state.undo,
            )
        else:
            after = state
        return StepResult(after, _effect(EffectKind.SET_BASE, state, after))

    if isinstance(action, UndoAction):
        undo = state.undo
        if undo is not None and state.run == undo.post_fail_run and state.current == FRESH:
            after = State(
                current=undo.pre_current,
                base=undo.pre_base,
                last_user=undo.pre_last_user,
                run=undo.pre_run,
                high=state.high,
                cursor=undo.fail_cursor,
                undo=None,
            )
            return StepResult(after, _effect(EffectKind.UNDO_OK, state, after))
        return StepResult(state, _effect(EffectKind.UNDO_BLOCKED, state, state))

    raise TypeError(f"unknown action: {action!r}")


def exec_trace(initial: State, trace: list[Action] | tuple[Action, ...]) -> State:
    state = initial
    for action in trace:
        if not valid_action(action):
            raise ValueError(f"invalid action: {action!r}")
        state = step(state, action).state
    return state


def effect_is_sound(result: StepResult) -> bool:
    effect = result.effect
    state = result.state
    if effect.to_current != state.current:
        return False
    if effect.to_run != state.run:
        return False
    if effect.to_base != state.base:
        return False
    if effect.to_cursor != state.cursor:
        return False
    if effect.kind == EffectKind.CORRECT:
        if effect.to_current != expected_value(effect.from_current, effect.from_base):
            return False
        if effect.to_run != effect.from_run or effect.to_base != effect.from_base:
            return False
    if effect.kind == EffectKind.FAIL:
        if effect.to_current != FRESH or effect.to_run != effect.from_run + 1:
            return False
    if effect.kind == EffectKind.CHATTER:
        if effect.to_current != effect.from_current:
            return False
        if effect.to_run != effect.from_run or effect.to_base != effect.from_base:
            return False
    if effect.kind in {EffectKind.CHATTER, EffectKind.CORRECT, EffectKind.FAIL}:
        if effect.to_cursor != effect.from_cursor + 1:
            return False
    if effect.kind in {EffectKind.SET_BASE, EffectKind.UNDO_BLOCKED}:
        if effect.to_cursor != effect.from_cursor:
            return False
    return True
