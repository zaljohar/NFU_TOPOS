# Verification record

## Five checks

The uploaded archive names a five-lock procedure without defining it. The following five checks record the reproducible procedure used for this revision.

| Check | Result | Evidence |
|---|---|---|
| Clean build | Pass | `build.log` and `toolchain.log` |
| Placeholder and axiom dependencies | Pass for the checked source and declarations | `verify.log` and `axioms.log` |
| Fresh Lean kernel replay | Pass for the exported declarations and their dependencies | `export.log` and `kernel-replay.log` |
| Independent type checking | Pass for the same export with the standard axiom allowlist | `nanoda.json` and `nanoda.log` |
| Frozen specification and candidate agreement | Partial | `specification-hash.log` verifies the text freeze. The independently phrased reference and the manual audits below expose missing endpoints. There is no machine-checked equivalence comparison. |

The authored Lean source scan found no proof placeholders or explicit axiom declarations. The transitive dependency output contains only Lean's `propext`, `Quot.sound`, and `Classical.choice`. The latter is a Lean logical principle. The model's internal Choice is an independent mathematical obligation. The hypotheses in `Recovered` and `RankData` are visible in the theorem types and need separate source-model proofs.

The default direct .olean replay route exited with status 139 in an exploratory run. The recorded fresh replay uses the supported export route. Nanoda reported a pretty-print diagnostic about axioms alongside zero typechecker errors. The export uses the declarations listed in Audit.lean and their dependency closure.

## Seven semantic audits

These are manual source-to-statement audits. The archive did not supply an audit protocol or an independent implementation for comparison.

| Area | Result |
|---|---|
| 1. Membership and underlying set theory | Conditional pass for recovered membership, its exact set graph, NFU weak extensionality and the stratified comprehension scheme in the implemented syntax. Syntactic satisfaction of the frozen specification and the intrinsic full separation interpretation are open. |
| 2. Kuratowski pairing and graph representation | Conditional pass. Pair codes are iterated ambient unordered pairs, coordinate translation is j² on pairs and j³ on whole graphs, and MapOn and BMapOn reject extraneous entries. Decode is inverse to encode, and identities and compositions have their actual ambient edges. |
| 3. Original Endomorphism | Conditional pass. The graph represents the full singleton-domain injection into all ambient sets, with exact entries and the direct-image identity for ambient sets. The statement of the direct-image law uses only the represented function and ambient membership. The same witness recovers the source membership relation. A uniqueness theorem for arbitrary witnesses remains open. |
| 4. Large sets and closure | Conditional pass for the properties listed in the draft. The proofs identify V, O and Sall, verify self-membership, verify Sall and set-of-sets membership in the object collection, show singleton containment and subset saturation, and show that O has ambient union V outside the category. |
| 5. Category and elementary topos | Conditional pass. The ambient-graph category laws, products, equalizers, terminal generator and nondegeneracy are verified. The conditional ETCS package includes the exponential evaluation equation and its uniqueness and the truth-classifier pullback and its uniqueness. |
| 6. Infinity, NNO and Choice | Conditional pass for categorical NNO from an in-rank Dedekind-infinite object and splitting ambient epis from represented well-ordering. An internal inductive set and membership asymmetry yield the required Dedekind-infinite witness. Dedekind Infinity and choice sets now also transfer to the ambient NFU model. Existence of an in-rank inductive set, choice sets and the source-theory well-ordering bridge remain to be supplied by the model construction. |
| 7. Relative consistency and strength | Open. The shift and its induced moved rank and model are verified conditional on the source term-hull hypotheses. The existence of those inputs from syntactic consistency and the exact target soundness bridge remain open. See OBLIGATIONS.md for the MAC + Rank obstruction and the remaining model-theoretic steps. |
