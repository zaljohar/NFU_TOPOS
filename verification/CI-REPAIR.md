# Holmes CI configuration repair

The uploaded branch combined a Holmes-specific Lake project and previously
recorded Holmes verification with an older NFUTopos workflow. The command
`lake build NFUTopos Solution` failed because neither target is declared.
Moreover, the old preflight and comparator checked a different mathematical
development. Changing just the first build command would not resolve that.

Changes in this repair:

- `scripts/five-lock.sh` invokes the existing Holmes `verify-final.sh` and
  resolves the toolchain binaries. It checks Holmes endpoints and uses a
  separate CI log directory.
- `scripts/check-source.py` scans Holmes and its integration/audit modules,
  not the historical NFUTopos code. Its scan is lexical and supplementary.
- `verification/holmes-frozen.json` pins the existing source and target prose,
  original target digest, toolchain, Lake configuration and dependency manifest.
  The original `verification/frozen.json`, which belongs to NFUTopos, is retained.
- `HolmesEndpointAudit.lean` checks both relative-consistency theorem types
  explicitly. `scripts/check-endpoints.py` performs only static name checks.
- `scripts/verify-final.sh` builds the actual three libraries, runs the new
  endpoint audit and checks recorded success messages of the Lean and Nanoda
  replay programs. Existing full-project axiom audit and exported declarations
  are retained.
- The workflow uses the pinned manifest rather than `lake update`, checks
  hashes before fetching the cache and uploads the fresh Holmes CI logs.

No existing Lean file, mathematical proof, dependency pin or frozen prose
has been modified. All archived evidence is preserved. In particular the
legacy Challenge, Solution, comparator.json and legacy verification reports
are not evidence for the Holmes endpoint.

Local checks in this repair: the new static preflight passes (72 Lean files),
endpoint names are present, shell syntax passes, and the original target hash
matches. A driver attempt stops with exit 2 because Lean/Lake are absent.
No fresh kernel run, additional independent checker run or fresh semantic
certification has been performed. In the uploaded archive the existing
Holmes-specific reports record a successful full build (1466 jobs), an audit
of 5278 declarations, and export replay by Lean and Nanoda (7630 declarations,
zero typechecker errors, one pretty-printer diagnostic). These are supplied
historical logs, not a newly reproduced result.

The existing Holmes semantic/deductive equivalence proofs are checked as part
of the build/replay. The comparison with frozen English prose retains the
qualifications in CURRENT.md. Running the five extra legacy Comparator
backends against independently frozen Holmes fixtures is not part of this
configuration repair; do not report those as passed for Holmes.
