# TLC Results

These are representative bounded model-checking runs for `Counting.tla`.

All listed runs completed with:

```text
Model checking completed. No error has been found.
```

## Smoke Profile

Command:

```sh
tlc -workers auto -config formal/tla/CountingSmoke.cfg formal/tla/Counting.tla
```

Summary from the source project run:

```text
793226 states generated, 254938 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 13.
Fingerprint collision estimate based on actual fingerprints: 1.7E-9.
```

## Medium Profile

Command:

```sh
tlc -workers auto -config formal/tla/CountingMedium.cfg formal/tla/Counting.tla
```

Summary from the source project run:

```text
54338550 states generated, 12525266 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 17.
Fingerprint collision estimate based on actual fingerprints: 5.3E-6.
```

## Dafny Unbounded Proof

Command:

```sh
dafny /compile:0 formal/dafny/CountingProof.dfy
```

Final verifier summary:

```text
Dafny program verifier finished with 13 verified, 0 errors
```

The Dafny proof is the unbounded theorem. TLC provides bounded exploration and
sanity checking of the TLA+ model.
