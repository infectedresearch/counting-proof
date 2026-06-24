# Assumptions And Non-Goals

## Assumptions

- A production parser maps raw chat strings into one of four abstract outcomes:
  `chatter`, `expected`, `wrong`, or `invalid`.
- Messages for a channel are processed in a stable order.
- A production implementation uses a single writer or a per-channel lock around
  state transitions.
- State persistence is atomic from the state machine's point of view.
- UI effects such as reactions or messages are emitted after state transitions
  and do not affect state correctness.

## Non-Goals

- This repository does not prove a Discord client implementation.
- This repository does not prove SQLite, Redis, or any database layer.
- This repository does not prove raw string parsing, Roman numerals, or custom
  base encoders.
- This repository does not prove Python interpreter correctness.
- This repository does not prove network delivery semantics.

## Honest Claim

The strongest honest claim is:

> This repository formally verifies an abstract counting-game state machine and
> provides a standalone Python reference implementation with conformance tests.

Do not claim that an entire Discord bot is formally verified unless the parser,
runtime, persistence layer, and deployment assumptions are also modeled or
proved separately.
