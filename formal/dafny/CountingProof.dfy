// Unbounded proof for the abstract Discord #counting state machine.
//
// This Dafny model mirrors the TLA+ transition relation in formal/tla/Counting.tla.
// It abstracts parsing into message kinds: chatter, expected, wrong, invalid.

datatype MsgKind = Chatter | ExpectedMsg | Wrong | Invalid

datatype Action =
  | Msg(user: int, kind: MsgKind, failBase: int)
  | SetBase(newBase: int)
  | Undo

datatype UndoSnap =
  | NoUndo
  | SomeUndo(
      preCurrent: int,
      preBase: int,
      preLastUser: int,
      preRun: int,
      postFailRun: int,
      failCursor: int
    )

datatype State = MkState(
  current: int,
  base: int,
  lastUser: int,
  run: int,
  high: int,
  cursor: int,
  undo: UndoSnap
)

datatype EffectKind =
  | InitEffect
  | ChatterEffect
  | CorrectEffect
  | FailEffect
  | SetBaseEffect
  | UndoOkEffect
  | UndoBlockedEffect

datatype Effect = MkEffect(
  kind: EffectKind,
  fromCurrent: int,
  toCurrent: int,
  fromRun: int,
  toRun: int,
  fromBase: int,
  toBase: int,
  fromCursor: int,
  toCursor: int
)

datatype StepResult = MkStepResult(st: State, eff: Effect)

const FRESH: int := -1
const NO_USER: int := -1
const ROMAN: int := -1

function StartValue(base: int): int
{
  if base == ROMAN then 1 else 0
}

function ExpectedValue(current: int, base: int): int
{
  if current == FRESH then StartValue(base) else current + 1
}

function Max(a: int, b: int): int
{
  if a >= b then a else b
}

predicate ValidAction(a: Action)
{
  match a
  case Msg(user, _, _) => user >= 0
  case SetBase(_) => true
  case Undo => true
}

predicate ValidUndo(u: UndoSnap, high: int)
{
  match u
  case NoUndo => true
  case SomeUndo(preCurrent, _, preLastUser, preRun, postFailRun, failCursor) =>
    && preCurrent >= FRESH
    && preLastUser >= NO_USER
    && preRun >= 1
    && postFailRun == preRun + 1
    && failCursor >= 0
    && (preCurrent == FRESH ==> preLastUser == NO_USER)
    && (preCurrent >= 0 ==> high >= preCurrent)
}

predicate Inv(s: State)
{
  && s.current >= FRESH
  && s.lastUser >= NO_USER
  && s.run >= 1
  && s.high >= 0
  && s.cursor >= 0
  && (s.current == FRESH ==> s.lastUser == NO_USER)
  && (s.current >= 0 ==> s.high >= s.current)
  && ValidUndo(s.undo, s.high)
}

function IsCorrect(s: State, user: int, kind: MsgKind): bool
{
  kind == ExpectedMsg && user != s.lastUser
}

function Eff(
  kind: EffectKind,
  s: State,
  toCurrent: int,
  toRun: int,
  toBase: int,
  toCursor: int
): Effect
{
  MkEffect(kind, s.current, toCurrent, s.run, toRun, s.base, toBase, s.cursor, toCursor)
}

function DoStep(s: State, a: Action): StepResult
{
  match a
  case Msg(user, kind, failBase) =>
    if kind == Chatter then
      var ns := MkState(s.current, s.base, s.lastUser, s.run, s.high, s.cursor + 1, s.undo);
      MkStepResult(ns, Eff(ChatterEffect, s, ns.current, ns.run, ns.base, ns.cursor))
    else if IsCorrect(s, user, kind) then
      var nc := ExpectedValue(s.current, s.base);
      var ns := MkState(nc, s.base, user, s.run, Max(s.high, nc), s.cursor + 1, s.undo);
      MkStepResult(ns, Eff(CorrectEffect, s, ns.current, ns.run, ns.base, ns.cursor))
    else
      var nr := s.run + 1;
      var ncurs := s.cursor + 1;
      var snap := SomeUndo(s.current, s.base, s.lastUser, s.run, nr, ncurs);
      var ns := MkState(FRESH, failBase, NO_USER, nr, s.high, ncurs, snap);
      MkStepResult(ns, Eff(FailEffect, s, ns.current, ns.run, ns.base, ns.cursor))
  case SetBase(newBase) =>
    if s.current <= 0 then
      var ns := MkState(FRESH, newBase, NO_USER, s.run + 1, s.high, s.cursor, s.undo);
      MkStepResult(ns, Eff(SetBaseEffect, s, ns.current, ns.run, ns.base, ns.cursor))
    else
      MkStepResult(s, Eff(SetBaseEffect, s, s.current, s.run, s.base, s.cursor))
  case Undo =>
    match s.undo
    case NoUndo =>
      MkStepResult(s, Eff(UndoBlockedEffect, s, s.current, s.run, s.base, s.cursor))
    case SomeUndo(preCurrent, preBase, preLastUser, preRun, postFailRun, failCursor) =>
      if s.run == postFailRun && s.current == FRESH then
        var ns := MkState(preCurrent, preBase, preLastUser, preRun, s.high, failCursor, NoUndo);
        MkStepResult(ns, Eff(UndoOkEffect, s, ns.current, ns.run, ns.base, ns.cursor))
      else
        MkStepResult(s, Eff(UndoBlockedEffect, s, s.current, s.run, s.base, s.cursor))
}

function Step(s: State, a: Action): State
{
  DoStep(s, a).st
}

predicate EffectMatchesState(r: StepResult)
{
  && r.eff.toCurrent == r.st.current
  && r.eff.toRun == r.st.run
  && r.eff.toBase == r.st.base
  && r.eff.toCursor == r.st.cursor
}

predicate CorrectEffectSound(r: StepResult)
{
  r.eff.kind == CorrectEffect ==>
    && r.eff.toCurrent == ExpectedValue(r.eff.fromCurrent, r.eff.fromBase)
    && r.eff.toRun == r.eff.fromRun
    && r.eff.toBase == r.eff.fromBase
}

predicate FailEffectSound(r: StepResult)
{
  r.eff.kind == FailEffect ==>
    && r.eff.toCurrent == FRESH
    && r.eff.toRun == r.eff.fromRun + 1
}

predicate ChatterEffectSound(r: StepResult)
{
  r.eff.kind == ChatterEffect ==>
    && r.eff.toCurrent == r.eff.fromCurrent
    && r.eff.toRun == r.eff.fromRun
    && r.eff.toBase == r.eff.fromBase
}

predicate SetBaseEffectSound(r: StepResult)
{
  r.eff.kind == SetBaseEffect ==>
    && (r.eff.toCurrent == FRESH || r.eff.toCurrent == r.eff.fromCurrent)
    && (r.eff.toRun == r.eff.fromRun + 1 || r.eff.toRun == r.eff.fromRun)
}

predicate ProcessedMessageConsumesOne(r: StepResult)
{
  r.eff.kind in {ChatterEffect, CorrectEffect, FailEffect} ==>
    r.eff.toCursor == r.eff.fromCursor + 1
}

predicate BlockedAndSetBaseDoNotConsume(r: StepResult)
{
  r.eff.kind in {SetBaseEffect, UndoBlockedEffect} ==>
    r.eff.toCursor == r.eff.fromCursor
}

predicate StepSound(r: StepResult)
{
  && Inv(r.st)
  && EffectMatchesState(r)
  && CorrectEffectSound(r)
  && FailEffectSound(r)
  && ChatterEffectSound(r)
  && SetBaseEffectSound(r)
  && ProcessedMessageConsumesOne(r)
  && BlockedAndSetBaseDoNotConsume(r)
}

lemma StepPreservesInvAndSound(s: State, a: Action)
  requires Inv(s)
  requires ValidAction(a)
  ensures StepSound(DoStep(s, a))
{
  match a
  case Msg(user, kind, failBase) =>
    if kind == Chatter {
    } else if IsCorrect(s, user, kind) {
      assert user >= 0;
      assert ExpectedValue(s.current, s.base) >= 0;
      assert Max(s.high, ExpectedValue(s.current, s.base)) >= ExpectedValue(s.current, s.base);
    } else {
      assert s.run + 1 >= 1;
      assert s.cursor + 1 >= 0;
      assert s.current >= FRESH;
      assert s.lastUser >= NO_USER;
      assert s.current == FRESH ==> s.lastUser == NO_USER;
      assert s.current >= 0 ==> s.high >= s.current;
    }
  case SetBase(_) =>
    if s.current <= 0 {
      assert s.run + 1 >= 1;
    }
  case Undo =>
    match s.undo
    case NoUndo =>
    case SomeUndo(preCurrent, preBase, preLastUser, preRun, postFailRun, failCursor) =>
      if s.run == postFailRun && s.current == FRESH {
        assert ValidUndo(s.undo, s.high);
        assert preCurrent >= FRESH;
        assert preLastUser >= NO_USER;
        assert preRun >= 1;
        assert failCursor >= 0;
        assert preCurrent == FRESH ==> preLastUser == NO_USER;
        assert preCurrent >= 0 ==> s.high >= preCurrent;
      }
}

function Exec(s: State, trace: seq<Action>): State
  decreases |trace|
{
  if |trace| == 0 then s else Exec(Step(s, trace[0]), trace[1..])
}

lemma TracePreservesInv(s: State, trace: seq<Action>)
  requires Inv(s)
  requires forall i :: 0 <= i < |trace| ==> ValidAction(trace[i])
  ensures Inv(Exec(s, trace))
  decreases |trace|
{
  if |trace| == 0 {
  } else {
    StepPreservesInvAndSound(s, trace[0]);
    assert Inv(Step(s, trace[0]));
    assert forall i :: 0 <= i < |trace[1..]| ==> ValidAction(trace[1..][i]);
    TracePreservesInv(Step(s, trace[0]), trace[1..]);
  }
}

lemma InitialStateValid(base: int)
  ensures Inv(MkState(FRESH, base, NO_USER, 1, 0, 0, NoUndo))
{
}

lemma AnyFiniteTraceFromInitialStatePreservesInv(base: int, trace: seq<Action>)
  requires forall i :: 0 <= i < |trace| ==> ValidAction(trace[i])
  ensures Inv(Exec(MkState(FRESH, base, NO_USER, 1, 0, 0, NoUndo), trace))
{
  InitialStateValid(base);
  TracePreservesInv(MkState(FRESH, base, NO_USER, 1, 0, 0, NoUndo), trace);
}
