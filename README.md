# Verified Counting Core

This repository contains a small, publishable proof artifact for a Discord-style
counting game state machine. It is one of the public research projects around
[Fracktron](https://fracktron.com/about/) by
[infectedresearch](https://github.com/infectedresearch). See also the
[developer hub](https://fracktron.com/developers/).

It does **not** claim to verify a Discord bot implementation. It verifies the
abstract counting-game core and provides a standalone Python reference model
with conformance tests.

## Proof Chain

```text
parser output
  -> chatter | expected | wrong | invalid
  -> abstract transition model
  -> invariants
  -> executable Python reference model
```

The repository has three layers:

- **TLA+ model**: explores the transition system with TLC bounded model checking.
- **Dafny proof**: proves invariant preservation over arbitrary finite traces.
- **Python reference model**: executable standalone model tested against the same transition semantics.

## What Is Proven

For the abstract state machine:

- Correct messages advance exactly one count.
- Chatter consumes a message but does not change count, base, run, or last user.
- Wrong or invalid attempts reset the run and save an undo snapshot.
- Undo only restores a saved failure if the new run has not advanced.
- Processed messages consume exactly one cursor position.
- Non-message actions do not consume messages.
- The invariant is preserved for any finite valid trace.

The unbounded Dafny theorem is:

```dafny
lemma AnyFiniteTraceFromInitialStatePreservesInv(base: int, trace: seq<Action>)
  requires forall i :: 0 <= i < |trace| ==> ValidAction(trace[i])
  ensures Inv(Exec(MkState(FRESH, base, NO_USER, 1, 0, 0, NoUndo), trace))
```

This is unbounded in trace length, count value, cursor value, run id, and user id.

## What Is Not Proven

- Discord gateway delivery semantics.
- Database atomicity/durability.
- The string parser for Roman numerals, base-todd, or comments.
- A production bot implementation.
- Python interpreter correctness.

Those are explicit assumptions or separate proof targets.

## Repository Layout

```text
formal/
  dafny/CountingProof.dfy       # Unbounded inductive proof
  tla/Counting.tla              # TLA+ model
  tla/CountingSmoke.cfg         # Small TLC profile
  tla/CountingMedium.cfg        # Medium TLC profile
  tla/Counting.cfg              # Longer-log TLC profile
  tla/RESULTS.md                # Recorded verification output
counting_proof/
  counting_core_model.py        # Standalone Python reference model
tests/
  test_conformance.py           # Python conformance tests
docs/
  proof-claims.md
  assumptions.md
scripts/
  check.sh
```

## Quick Start

Install dependencies:

```sh
sudo apt-get update
sudo apt-get install -y openjdk-21-jre-headless curl dafny python3-pytest
mkdir -p "$HOME/.local/share/tla" "$HOME/.local/bin"
curl -L -o "$HOME/.local/share/tla/tla2tools.jar" \
  https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar
cat > "$HOME/.local/bin/tlc" <<'EOF'
#!/usr/bin/env sh
exec java -cp "$HOME/.local/share/tla/tla2tools.jar" tlc2.TLC "$@"
EOF
chmod +x "$HOME/.local/bin/tlc"
export PATH="$HOME/.local/bin:$PATH"
```

Run all checks:

```sh
./scripts/check.sh
```

Or run each layer manually:

```sh
dafny /compile:0 formal/dafny/CountingProof.dfy
tlc -workers auto -config formal/tla/CountingSmoke.cfg formal/tla/Counting.tla
python3 -m pytest -q
```

Ubuntu's packaged Dafny/Z3 combination may print noisy `model_compress` warnings.
The success criterion is the final line:

```text
Dafny program verifier finished with 13 verified, 0 errors
```

## License

MIT.
