# NFU_ETCS semantic audit

The audit uses the Large Categories S1–S7 framework. The NFU_ETCS target is a theorem over a supplied model: the four properties hold together if and only if ambient splitting choice holds. “Partial” denotes checked evidence for part of the criterion. “Open” denotes a missing input or formal development.

| Audit | Result | Evidence and outstanding obligation |
| --- | --- | --- |
| S1 Language fidelity | Pass for the implemented named language | Equality and ordered pairs use same-type terms. Membership uses adjacent types. Erasure into one-sorted first-order terms and formulas preserves evaluation for every assignment. Variable names are pairs of type and numeric name. The lookup and shadowing lemmas check lexical scope. |
| S2 Axiom fidelity | Open | The source exposes each assumed condition as a field of `NFUModel` or `Theory`. An axiom-by-axiom comparison needs the cited *NFU Topos.pdf*, including the precise LF and PR clauses. |
| S3 Schema completeness | Partial | The comprehension field quantifies over the entire intrinsically typed syntax and all valuations. Erasure preserves semantics in the forward direction. Reverse coverage of the source theory's formula and parameter conventions has not been mechanized. |
| S4 Model integrity | Partial | `Theory` has one carrier and inherits nonemptiness. The checked conditional endpoint uses a supplied theory instance throughout and retains ambient splitting choice explicitly. A witness for the model, any proof of Choice in that witness, and the base elementary-topos construction are outside the result proved here. |
| S5 Induction fidelity | Pass for the stated internal NNO | `induction_and_recursion` checks induction over internal NFU subsets containing zero and closed under successor. The same object has an internal set-graph recursor, unique as a graph. The statement assumes no standardness or external induction principle on its carrier. |
| S6 Assumptions and dependencies | Pass locally | Lean is pinned to 4.36.0 and the expected commit. The project imports Lean and has no external Lake package dependency. Source digests and trust-zero axiom reports are checked by `verify.sh`. The reports allow only `propext`, `Classical.choice`, and `Quot.sound`. The model and splitting-choice premises remain explicit. |
| S7 First-order logic and syntactic consistency | Open | The named first-order syntax and semantic preservation lemma supply a semantic bridge. A deduction calculus, its adequacy and soundness, and a nonderivability theorem tied to a model witness or explicit model-existence premise remain to be formalized. |

## Five locks

Run `bash verify.sh` using the pinned Lean distribution. The script regenerates the endpoint export and checks Locks 2–5. It exits unsuccessfully while Lock 1 is uncertified. See `lock-verdict.tsv` for the latest checker outcomes.

Lock 1 needs an independently frozen NFU reference, a configured Comparator + Mathlib harness, and a host on which the Comparator sandbox can run. On this host Bubblewrap exits during UID mapping. The MLEST comparator fixture concerns a different theorem and cannot certify the NFU endpoint.

NanoDa reported zero typechecker errors and one axiom pretty-printing diagnostic. The axiom policy was also enforced independently through the trust-zero Lean reports.
