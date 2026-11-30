# Recursive Switching · Parallel Cycle 18 · G9c Linux verification

## Reproduction

From a fresh extraction, with the official Linux Lean 4.36.0 on PATH:

```sh
(cd cycle18 && sha256sum -c SHA256SUMS.txt && sha256sum -c RUN_SHA256SUMS.txt)
(cd evidence && sha256sum -c SHA256SUMS.txt)
(cd cycle18 && python3 -B verify.py)
sh evidence/replay_controls.sh
```

The original Library archive was `RS_parallel_cycle_18_G9c_candidate.zip`,
SHA-256 `cf5a652fd3c400efc258446309fb96544bf7d7dcf435aa04097457c93e32a9e5`.
It passed all 15 original checksum records and had the exact verified G9b ZIP
and source. All 28 Python suites and the historical numeric example replayed.
Lean compiled the original source, reporting zero errors and one warning.
The strict verifier rejected the warning (unused simp argument `h` in
`g9c_copy_end`). The patch removes only that argument and does not change any
definition, statement, test, verifier, or historical source. The original
full compiler log, verifier output, status and patch are in `evidence/`.

## What the certificate says

- `g9c_language_transfer` checks the composition of G9b with two explicit,
  fixed-machine adapters. The forward adapter preserves the integer number of
  accepting paths on every input and oracle. The reverse adapter realizes only
  the particular GI1 suffix verifier needed for UP; its row uses the
  correctly scaled clock of the compiled table. Neither interface claims a
  uniformly polynomial variable-index interpreter.
- `g9c_target_exists_forall` identifies the actual unary target with the
  literal two-quantifier formula, including non-unary rejection and length
  zero. The inner relation's Lean table tests the unary flag and queries
  exactly `0||x||y` in linear native time. The standard-machine deterministic
  construction of the flag and query is straightforward polynomial work.
- `g9c_prefix_transfer` transports arbitrarily late unary errors and retains
  every prefix compatible with this **concrete** GI1 space. The density
  argument is analytical and concerns that space, not arbitrary fixed
  numberings.
- The standard multitape normalization and ordinary-machine realization of
  the explicit suffix verifier are mathematical proofs in
  `cycle18/ANALYTIC_AUDIT_18.md`, not Lean-verified implementations. The
  normalized one-tape reference compiler is executable Python with independent
  tests, not a general compiler verified in Lean. In particular its
  synchronous count contract is at exactly B*t; increasing that native
  clock is safe for the standard interpretation because the analytic
  normalization enforces the original source timeout internally.
- This is an oracle separation, not an unrelativized complexity-class
  separation, a certificate of claims about algebraic oracle access, or an
  independent scientific peer-review report. No public materials were changed.

## Additional independent Lean checks

The literal table accepts and rejects on the correct oracle bit, rejects a
false unary flag, and cannot accept one step before its query. The other two
controls check the actual encoded relation and the empty-input quantifier case.
The control build also rechecks each cumulative theorem's axiom dependencies.

## Replay result

`G9C_SEMANTIC_TRANSPORT_KERNEL_PASS`, Lean 4.36.0 on x86_64 Linux.
1,093/1,093 exact axiom reports: 63 without axioms, 371 with `propext`
only, 659 with `propext` and `Quot.sound`.
All 28 Python suites, the historical numeric example, and all six independent
Lean controls passed. All 1,075 inherited axiom dependency sets are unchanged.
No warnings, errors, `sorryAx` or `Classical.choice`.
