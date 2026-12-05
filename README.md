# Holmes reconstructed topos from ZC + LR

The end-to-end theorem `Holmes.Syntactic.relative_consistency_ZC_LR`
in `integration/MathlibFinal.lean` is kernel-checked. Its source is syntactic
consistency of the pure relational ZC + LR axiom family and its conclusion
is syntactic consistency of `TargetV1Candidate`. The strengthened target
includes reconstructed finite operations and uses a common Endomorphism
witness for reconstruction, ETCS and the large-set clauses.

The [current verification report](verification/CURRENT.md) gives the
proof-chain audit, the supported scope of the independent semantic
comparison, and the remaining qualification about the frozen prose.
[Exact principal statements](verification/current/principal-statements.log)
and [current run logs](verification/current/) accompany the report.
Earlier verification documents are historical checkpoints.

## Reproduce

Use Lean 4.36.0. Mathlib and all transitive revisions are pinned in
`lake-manifest.json`. The pinned Mathlib checkout also specifies Lean 4.36.0.
For a fresh dependency checkout, use `lake build` to build from source.
Mathlib's cache offers a faster build through the following commands.

```sh
lake exe cache get Mathlib.Order.Filter.Ultrafilter.Defs
bash scripts/verify-final.sh
```

Set `MATHLIB_CACHE_DIR` to a writable cache directory if the default
user cache is read-only. The verification script checks the frozen text
digest and git pins, rebuilds the project modules, audits their axiom
dependencies, and replays the main proof and its semantic comparators
with both the Lean kernel and Nanoda.

## Specifications

- `specification/TARGET-v1.md` is the unchanged frozen prose target.
- `specification/SOURCE-ZC-LR-v2.md` describes the source without
  Replacement or the general Rank axiom.
- `Holmes/ExactTargetV1.lean` defines the full first-order candidate.
- `Holmes/IndependentAmbient.lean` and the reconstruction and finite-operation
  reference modules compare the candidate with semantic clauses on a Boffa
  carrier. `Holmes/ArbitraryReference.lean` extends the comparison to
  arbitrary membership and sethood structures and proves deductive
  equivalence to the separate closed reference theory. The corresponding
  syntactic endpoint is `relative_consistency_ZC_LR_reference`.

Source for the original Endomorphism axiom and Kuratowski graph construction  
https://randall-holmes.github.io/Papers/preserves4.pdf

## CI driver for this Holmes branch

Run `bash scripts/five-lock.sh` after fetching the pinned dependencies.
This invokes the Holmes-specific `verify-final.sh`, rather than the old
NFUTopos/Solution Comparator configuration retained from the other project.
Fresh CI evidence goes to `verification/ci-holmes/`. The recorded evidence
in `verification/current/` is not replaced by this driver.

This driver checks the Holmes source and specification manifest, builds all
three Holmes Lake libraries, checks both relative-consistency endpoint types,
audits axioms, and replays the exported declarations with Lean and Nanoda.
It does not claim execution of the five-backend legacy Comparator suite or
an independent new human semantic review. See `verification/CI-REPAIR.md`.
