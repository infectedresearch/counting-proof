#!/usr/bin/env sh
set -eu

echo "== Dafny unbounded proof =="
dafny /compile:0 formal/dafny/CountingProof.dfy

echo "== TLA+ TLC smoke profile =="
tlc -workers auto -config formal/tla/CountingSmoke.cfg formal/tla/Counting.tla

echo "== Python conformance tests =="
if command -v pytest >/dev/null 2>&1; then
  pytest -q
elif python3 -c 'import pytest' >/dev/null 2>&1; then
  python3 -m pytest -q
elif command -v uv >/dev/null 2>&1; then
  uv run --with pytest pytest -q
else
  echo "pytest is not installed. Install python3-pytest or uv, then retry." >&2
  exit 1
fi
