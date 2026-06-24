from __future__ import annotations

from dataclasses import dataclass
from itertools import product
from typing import Literal

from counting_proof.counting_core_model import (
    FRESH,
    NO_USER,
    Action,
    MessageAction,
    MessageKind,
    SetBaseAction,
    State,
    UndoAction,
    effect_is_sound,
    exec_trace,
    invariant,
    step,
)

BASES = (10, -1, 2)  # decimal, roman sentinel, arbitrary other base
USERS = (1, 2)
Kind = Literal["chatter", "expected", "wrong", "invalid"]


@dataclass(frozen=True)
class OracleUndo:
    pre_current: int
    pre_base: int
    pre_last_user: int
    pre_run: int
    post_fail_run: int
    fail_cursor: int


@dataclass(frozen=True)
class OracleState:
    current: int = FRESH
    base: int = 10
    last_user: int = NO_USER
    run: int = 1
    high: int = 0
    cursor: int = 0
    undo: OracleUndo | None = None


def _expected(current: int, base: int) -> int:
    return 1 if base == -1 and current == FRESH else (0 if current == FRESH else current + 1)


def _oracle_next_base(base: int) -> int:
    return BASES[(BASES.index(base) + 1) % len(BASES)]


def _oracle_step(state: OracleState, action: Action) -> OracleState:
    if isinstance(action, MessageAction):
        cursor = state.cursor + 1
        if action.kind == MessageKind.CHATTER:
            return OracleState(state.current, state.base, state.last_user, state.run, state.high, cursor, state.undo)
        if action.kind == MessageKind.EXPECTED and action.user != state.last_user:
            count = _expected(state.current, state.base)
            return OracleState(count, state.base, action.user, state.run, max(state.high, count), cursor, state.undo)
        run = state.run + 1
        undo = OracleUndo(state.current, state.base, state.last_user, state.run, run, cursor)
        return OracleState(FRESH, action.fail_base, NO_USER, run, state.high, cursor, undo)

    if isinstance(action, SetBaseAction):
        if state.current <= 0:
            return OracleState(FRESH, action.base, NO_USER, state.run + 1, state.high, state.cursor, state.undo)
        return state

    if isinstance(action, UndoAction):
        undo = state.undo
        if undo is not None and state.run == undo.post_fail_run and state.current == FRESH:
            return OracleState(undo.pre_current, undo.pre_base, undo.pre_last_user, undo.pre_run, state.high, undo.fail_cursor, None)
        return state

    raise AssertionError(f"unknown action: {action!r}")


def _assert_matches_oracle(state: State, oracle: OracleState) -> None:
    assert state.current == oracle.current
    assert state.base == oracle.base
    assert state.last_user == oracle.last_user
    assert state.run == oracle.run
    assert state.high == oracle.high
    assert state.cursor == oracle.cursor
    assert (state.undo is None) == (oracle.undo is None)
    if state.undo is not None and oracle.undo is not None:
        assert state.undo.pre_current == oracle.undo.pre_current
        assert state.undo.pre_base == oracle.undo.pre_base
        assert state.undo.pre_last_user == oracle.undo.pre_last_user
        assert state.undo.pre_run == oracle.undo.pre_run
        assert state.undo.post_fail_run == oracle.undo.post_fail_run
        assert state.undo.fail_cursor == oracle.undo.fail_cursor


def test_reference_model_conforms_to_abstract_message_replay_relation() -> None:
    actions: tuple[Action, ...] = tuple(
        MessageAction(user, kind, fail_base=_oracle_next_base(10))
        for user in USERS
        for kind in MessageKind
    )
    checked = 0
    for trace in product(actions, repeat=4):
        state = State(base=10)
        oracle = OracleState(base=10)
        for action in trace:
            result = step(state, action)
            assert effect_is_sound(result)
            assert invariant(result.state)
            state = result.state
            oracle = _oracle_step(oracle, action)
            _assert_matches_oracle(state, oracle)
        checked += 1
    assert checked == len(actions) ** 4


def test_reference_model_conforms_to_setbase_and_undo_relation() -> None:
    actions: tuple[Action, ...] = (
        MessageAction(1, MessageKind.EXPECTED, fail_base=2),
        MessageAction(2, MessageKind.EXPECTED, fail_base=2),
        MessageAction(1, MessageKind.WRONG, fail_base=2),
        MessageAction(2, MessageKind.INVALID, fail_base=2),
        MessageAction(1, MessageKind.CHATTER, fail_base=2),
        SetBaseAction(-1),
        SetBaseAction(2),
        UndoAction(),
    )
    checked = 0
    for trace in product(actions, repeat=4):
        state = State(base=10)
        oracle = OracleState(base=10)
        for action in trace:
            result = step(state, action)
            assert effect_is_sound(result)
            assert invariant(result.state)
            state = result.state
            oracle = _oracle_step(oracle, action)
            _assert_matches_oracle(state, oracle)
        checked += 1
    assert checked == len(actions) ** 4


def test_exec_trace_preserves_invariant_on_example_trace() -> None:
    trace: list[Action] = [
        MessageAction(1, MessageKind.EXPECTED, fail_base=2),
        MessageAction(2, MessageKind.CHATTER, fail_base=2),
        MessageAction(1, MessageKind.WRONG, fail_base=2),
        UndoAction(),
        MessageAction(2, MessageKind.EXPECTED, fail_base=10),
    ]
    final = exec_trace(State(base=10), trace)
    assert invariant(final)
    assert final.current == 1
    assert final.last_user == 2
