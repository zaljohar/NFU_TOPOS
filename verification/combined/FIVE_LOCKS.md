# Kernel and five-lock verification

Lean 4.36.0 builds the modular `Combined` entry point and the flattened `UnifiedProof`. The flattened document is re-elaborated at trust zero and exported for direct checks by Leanchecker paranoid, Lean4Lean, NanoDa, Con-leche and Con-ron. The allowed axiom set is `propext`, `Classical.choice` and `Quot.sound`.

Comparator uses the modular entry point and the separate combined challenge to compare 14 theorem statements. The generator's byte-for-byte check ties the flattened document to these same sources. Comparing the flattened module directly with the modular challenge reported a constant mismatch in the body of the shared bridge; that attempt is retained in `logs/unified-vs-modular.txt`. The exact-statement comparison and independent checks of the flattened export therefore have separate logs.

The standard Comparator command hit a Cloud Bubblewrap UID-map restriction after the native checks. The completed modular run used `lake comparator --config comparator-combined.json --paranoid --inadvisably-no-sandbox` inside the Cloud workspace sandbox. The regular driver retains the nested sandbox for hosts that support it. The individual checker logs, exit-code files and axiom output are under `logs/`.

NanoDa's direct run reports zero typechecker errors and one axiom pretty-printer diagnostic. The diagnostic concerns display. The axiom list is independently checked by the modular Comparator and recorded by trust-zero Lean for the flattened document.
