# Proof Claims

This repository proves properties of an abstract counting-game state machine.

## Primary Theorem

For any initial state of the form:

```text
current = FRESH
last_user = NO_USER
run = 1
high = 0
cursor = 0
undo = NoUndo
```

and any finite trace of valid abstract actions, the invariant remains true after
executing the trace.

In Dafny, this is encoded as:

```dafny
lemma AnyFiniteTraceFromInitialStatePreservesInv(base: int, trace: seq<Action>)
  requires forall i :: 0 <= i < |trace| ==> ValidAction(trace[i])
  ensures Inv(Exec(MkState(FRESH, base, NO_USER, 1, 0, 0, NoUndo), trace))
```

## Invariant

The invariant includes:

- `current >= FRESH`
- fresh runs have no last user
- run ids are positive
- high score covers the active count and undo pre-count
- cursor is non-negative
- undo snapshots are internally consistent

## Transition Soundness

The proof also establishes step-level transition facts:

- correct messages set `current` to the expected next value
- failures reset to `FRESH` and increment `run`
- chatter preserves count, run, and base
- processed messages consume one cursor position
- non-message actions do not consume cursor positions

## Executable Reference

The Python module `counting_proof/counting_core_model.py` implements the same
abstract transitions. Tests in `tests/test_conformance.py` compare it against a
separate oracle for bounded generated traces.
