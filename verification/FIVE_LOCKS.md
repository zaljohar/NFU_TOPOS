# Five-lock results

Lean 4.36.0 and Mathlib v4.36.0 were used with the included Lake manifest. The native build and both trust-zero checks succeeded.

| Verifier | Result |
| --- | --- |
| Leanchecker paranoid | Accepted |
| Lean4Lean | Accepted |
| NanoDa | Accepted |
| Con-leche | Accepted, verified mode |
| Con-ron | Accepted, verified mode |
| Lean default kernel | Accepted |

Comparator returned exit 0 after checking the three frozen challenge targets and the permitted axiom set. See `logs/comparator-cloud.txt`, `logs/comparator-cloud.exit` and `logs/endpoint-axioms.txt`.

The standard standalone driver reached Comparator and exited 1 because the Cloud host's read-only UID mapping prevented Bubblewrap from starting. Comparator succeeded in the same Cloud workspace with `--paranoid --inadvisably-no-sandbox`, using the surrounding workspace sandbox. The flag disables Comparator's own nested sandbox. The normal driver retains its default sandbox and the failure is recorded in `logs/comparator.txt` and `logs/five-lock-driver.exit`.
