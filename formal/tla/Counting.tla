------------------------------ MODULE Counting ------------------------------
EXTENDS Integers, Sequences, TLC

CONSTANTS
    Users,       \* finite set of Discord users in the model
    Bases,       \* finite set of counting bases in the model
    Roman,       \* distinguished member of Bases
    NoUser,      \* sentinel not in Users
    MaxCount,    \* bound for model checking
    MaxMessages, \* maximum Discord log length to explore
    MaxRun       \* maximum run_id to explore

ASSUME /\ Users # {}
       /\ NoUser \notin Users
       /\ Bases # {}
       /\ Roman \in Bases
       /\ MaxCount \in Nat
       /\ MaxMessages \in Nat
       /\ MaxRun \in Nat
       /\ MaxCount >= 1
       /\ MaxMessages >= 1
       /\ MaxRun >= 2

FRESH == -1

Counts == FRESH..MaxCount
UserOrNone == Users \cup {NoUser}

MessageKinds == {"chatter", "expected", "wrong", "invalid"}

MessageType == [
    user: Users,
    kind: MessageKinds
]

NoUndo == [tag |-> "none"]

UndoType == {NoUndo} \cup [
    tag: {"some"},
    preCurrent: Counts,
    preBase: Bases,
    preLastUser: UserOrNone,
    preRun: 1..MaxRun,
    postFailRun: 1..MaxRun,
    failCursor: 0..MaxMessages
]

EffectKinds == {
    "init",
    "append",
    "chatter",
    "correct",
    "fail",
    "setbase",
    "undo_ok",
    "undo_blocked"
}

EffectType == [
    kind: EffectKinds,
    fromCurrent: Counts,
    toCurrent: Counts,
    fromRun: 1..MaxRun,
    toRun: 1..MaxRun,
    fromBase: Bases,
    toBase: Bases,
    fromCursor: 0..MaxMessages,
    cursor: 0..MaxMessages
]

VARIABLES
    log,        \* Discord channel history, including messages not yet handled
    cursor,     \* number of log entries handled; next message is cursor + 1
    current,    \* current count, or FRESH before the first valid count
    base,
    lastUser,
    run,
    high,
    undo,
    lastEffect

vars == <<log, cursor, current, base, lastUser, run, high, undo, lastEffect>>

StartValue(b) == IF b = Roman THEN 1 ELSE 0

Expected(c, b) == IF c = FRESH THEN StartValue(b) ELSE c + 1

Max(a, b) == IF a >= b THEN a ELSE b

Effect(k, oldCurrent, newCurrent, oldRun, newRun, oldBase, newBase, oldCursor, newCursor) ==
    [ kind |-> k,
      fromCurrent |-> oldCurrent,
      toCurrent |-> newCurrent,
      fromRun |-> oldRun,
      toRun |-> newRun,
      fromBase |-> oldBase,
      toBase |-> newBase,
      fromCursor |-> oldCursor,
      cursor |-> newCursor ]

Init ==
    /\ log = <<>>
    /\ cursor = 0
    /\ current = FRESH
    /\ base \in Bases
    /\ lastUser = NoUser
    /\ run = 1
    /\ high = 0
    /\ undo = NoUndo
    /\ lastEffect = Effect("init", FRESH, FRESH, 1, 1, base, base, 0, 0)

AppendMessage ==
    /\ Len(log) < MaxMessages
    /\ \E m \in MessageType:
        /\ log' = Append(log, m)
        /\ lastEffect' = Effect("append", current, current, run, run, base, base, cursor, cursor)
    /\ UNCHANGED <<cursor, current, base, lastUser, run, high, undo>>

IsCorrect(m) ==
    /\ m.kind = "expected"
    /\ m.user # lastUser

IsAttempt(m) == m.kind # "chatter"

ProcessChatter(m) ==
    /\ ~IsAttempt(m)
    /\ cursor' = cursor + 1
    /\ lastEffect' = Effect("chatter", current, current, run, run, base, base, cursor, cursor')
    /\ UNCHANGED <<log, current, base, lastUser, run, high, undo>>

ProcessCorrect(m) ==
    /\ IsCorrect(m)
    /\ Expected(current, base) \in Counts
    /\ cursor' = cursor + 1
    /\ current' = Expected(current, base)
    /\ lastUser' = m.user
    /\ high' = Max(high, current')
    /\ lastEffect' = Effect("correct", current, current', run, run, base, base, cursor, cursor')
    /\ UNCHANGED <<log, base, run, undo>>

ProcessFail(m) ==
    /\ IsAttempt(m)
    /\ ~IsCorrect(m)
    /\ run < MaxRun
    /\ cursor' = cursor + 1
    /\ current' = FRESH
    /\ lastUser' = NoUser
    /\ run' = run + 1
    /\ base' \in Bases
    /\ undo' = [ tag |-> "some",
                 preCurrent |-> current,
                 preBase |-> base,
                 preLastUser |-> lastUser,
                 preRun |-> run,
                 postFailRun |-> run',
                 failCursor |-> cursor' ]
    /\ lastEffect' = Effect("fail", current, FRESH, run, run', base, base', cursor, cursor')
    /\ UNCHANGED <<log, high>>

ProcessNext ==
    /\ cursor < Len(log)
    /\ LET m == log[cursor + 1] IN
        \/ ProcessChatter(m)
        \/ ProcessCorrect(m)
        \/ ProcessFail(m)

SetBase ==
    /\ current <= 0
    /\ run < MaxRun
    /\ \E b \in Bases:
        /\ base' = b
        /\ current' = FRESH
        /\ lastUser' = NoUser
        /\ run' = run + 1
        /\ lastEffect' = Effect("setbase", current, FRESH, run, run', base, b, cursor, cursor)
    /\ UNCHANGED <<log, cursor, high, undo>>

UndoOk ==
    IF undo.tag = "some" THEN
        /\ run = undo.postFailRun
        /\ current = FRESH
        /\ current' = undo.preCurrent
        /\ base' = undo.preBase
        /\ lastUser' = undo.preLastUser
        /\ run' = undo.preRun
        /\ cursor' = undo.failCursor
        /\ undo' = NoUndo
        /\ lastEffect' = Effect("undo_ok", current, current', run, run', base, base', cursor, cursor')
        /\ UNCHANGED <<log, high>>
    ELSE FALSE

UndoBlocked ==
    IF undo.tag = "some" THEN
        /\ ~(run = undo.postFailRun /\ current = FRESH)
        /\ lastEffect' = Effect("undo_blocked", current, current, run, run, base, base, cursor, cursor)
        /\ UNCHANGED <<log, cursor, current, base, lastUser, run, high, undo>>
    ELSE FALSE

Next ==
    \/ AppendMessage
    \/ ProcessNext
    \/ SetBase
    \/ UndoOk
    \/ UndoBlocked

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ log \in Seq(MessageType)
    /\ Len(log) <= MaxMessages
    /\ cursor \in 0..Len(log)
    /\ current \in Counts
    /\ base \in Bases
    /\ lastUser \in UserOrNone
    /\ run \in 1..MaxRun
    /\ high \in 0..MaxCount
    /\ undo \in UndoType
    /\ lastEffect \in EffectType

FreshHasNoLastUser == current = FRESH => lastUser = NoUser

HighScoreCoversCurrent == current >= 0 => high >= current

EffectMatchesState ==
    /\ lastEffect.toCurrent = current
    /\ lastEffect.toRun = run
    /\ lastEffect.toBase = base
    /\ lastEffect.cursor = cursor

CorrectEffectSound ==
    lastEffect.kind = "correct" =>
        /\ lastEffect.toCurrent = Expected(lastEffect.fromCurrent, lastEffect.fromBase)
        /\ lastEffect.toRun = lastEffect.fromRun
        /\ lastEffect.toBase = lastEffect.fromBase

FailEffectSound ==
    lastEffect.kind = "fail" =>
        /\ lastEffect.toCurrent = FRESH
        /\ lastEffect.toRun = lastEffect.fromRun + 1
        /\ lastEffect.fromRun < MaxRun

ChatterEffectSound ==
    lastEffect.kind = "chatter" =>
        /\ lastEffect.toCurrent = lastEffect.fromCurrent
        /\ lastEffect.toRun = lastEffect.fromRun
        /\ lastEffect.toBase = lastEffect.fromBase

SetBaseEffectSound ==
    lastEffect.kind = "setbase" =>
        /\ lastEffect.toCurrent = FRESH
        /\ lastEffect.toRun = lastEffect.fromRun + 1
        /\ lastEffect.fromRun < MaxRun

UndoSnapshotWellTyped ==
    IF undo.tag = "none" THEN TRUE ELSE
        /\ undo.postFailRun = undo.preRun + 1
        /\ undo.failCursor \in 0..Len(log)

\* If this model processes a Discord log entry, it always consumes exactly the
\* next unseen entry. Live delivery and history backfill differ only in how many
\* AppendMessage steps happen before ProcessNext catches up.
OrderedReplayOnly ==
    lastEffect.kind \in {"chatter", "correct", "fail"} =>
        lastEffect.cursor >= 1

ProcessedMessageConsumesOne ==
    lastEffect.kind \in {"chatter", "correct", "fail"} =>
        lastEffect.cursor = lastEffect.fromCursor + 1

NonMessageEffectsDoNotConsume ==
    lastEffect.kind \in {"init", "append", "setbase", "undo_blocked"} =>
        lastEffect.cursor = lastEffect.fromCursor

AppendEffectSound ==
    lastEffect.kind = "append" =>
        /\ lastEffect.toCurrent = lastEffect.fromCurrent
        /\ lastEffect.toRun = lastEffect.fromRun
        /\ lastEffect.toBase = lastEffect.fromBase

=============================================================================
