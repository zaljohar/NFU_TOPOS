# V0.8: exact remaining obligations

## Source status
All three intended endpoint declarations are present. All newly written source is uncompiled. There is no known successful Lean build in any revision. Static scans do not establish either theorem. The preceding informal mathematical argument and the written Lean source must be distinguished.

## New specification choices requiring audit
- Use a classical signed tableau calculus with cut, finite equality derivations, fresh counterexample names and fresh names for arbitrary terms. This is an explicit deductive predicate, not a definition of consistency by models. Check soundness and completeness against the intended ordinary first-order logic with equality. No formal comparison to an arithmetized PA proof predicate is claimed.
- ZFC axiom templates are unchanged from v0.7; they were moved to `ZFCFormulaSpec.lean`. The complete theory contains their universal closures, including all Separation and Replacement instances.
- The target theory contains the universal closures of the complete NFU+F axiom encoding. The schema has finite type certificates; check `finite_certificate` to ensure the schema is equivalent to the original frozen `Comprehension`.
- PR includes both the graph support conjunct and unique representation. LF has exact graph equality including the prohibition on nonpair members. Ordinary comprehension excludes F. The source proof also provides both directions of semantic correspondence.
- The new SyntacticGoals statement and the expanded challenge/comparator target list are frozen. The original four semantic specification/goal files remain byte-identical; old challenge/comparator and their manifest are archived. There is no added model hypothesis on the syntactic endpoint.

## Build and verification
1. Obtain the pinned Lean v4.36.0 toolchain and its Mathlib dependency. Neither is installed here. DNS/network attempts failed.
2. Compile every module and repair elaboration/proof failures. The new proof modules use mathlib's Encodable deriving handler, tactics and the quotient API; exact pinned-release compatibility remains to be checked. Earlier modules have been inspected only partially. Explicit section-variable annotations were repaired in selected modules, but other errors may remain.
3. Preserve all frozen mathematical statements; if an encoding defect is discovered, record and review any necessary statement change rather than silently updating hashes.
4. Build `Solution.lean` and run all independent checkers in Comparator paranoid mode. Verify the allowed-axiom set. All checker results are currently NOT_RUN.
5. Perform all seven semantic audits against the actual compiled definitions and theorem dependencies. All audits remain OPEN. In particular S7 must inspect the full finite tableau calculus, Henkin construction and both model correspondences, not merely the presence of `relative_syntactic_consistency`.

## Actual checks in this environment
- 10 frozen SHA-256 files: matched.
- Static forbidden-token and solution-to-challenge import scan: passed.
- JSON/TOML parse: passed.
- All three endpoint names and Comparator targets: present.
- Lean/Lake check: blocked (not installed). No independent locks passed or were run.

This is a source-completion milestone only. Do not describe this revision as a completed, compiled, kernel-green, or independently certified proof.
