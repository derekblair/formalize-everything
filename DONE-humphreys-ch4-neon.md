# Humphreys Chapter IV verification

Branch `humphreys-ch4-neon` · [Draft PR #168](https://github.com/derekblair/formalize-everything/pull/168) · [Issue #69](https://github.com/derekblair/formalize-everything/issues/69)

The verified Lean source head is `fe7b39dbded4fe7ef6cffa14cb28aa4f13267adb`. The closing commit changes documentation only.

## Source and scope

J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer GTM 9 (1972), revised third printing (1980). Chapter IV covers printed pages 73–88, PDF pages 85–100. The staged copy at `/root/projects/formalize-everything/tasks/neon-review-humphreys-ch7-remainder-pins-20261120/humphreys-uci.pdf` matched the expected SHA-256 when rechecked with `sha256sum`.

```text
7e8bb8e186027e3051c3fb78713ce9fa6fe358577970930c0ba00df044a625b5
```

| Section | Headed results proved | Exercises proved | Held | Open | Total |
|---|---:|---:|---:|---:|---:|
| §14 Isomorphism theorem | 5 | 7 | 0 | 0 | 12 |
| §15 Cartan subalgebras | 7 | 5 | 1 | 0 | 13 |
| §16 Conjugacy theorems | 7 | 8 | 0 | 0 | 15 |
| **Chapter IV** | **19** | **20** | **1** | **0** | **40** |

**39 proved, 1 held with a kernel-proved counterexample and guarded repair, 0 open.** The [inventory](books/humphreys-lie-algebras/PROGRESS.md) maps each item to its Lean declarations. The [queue](books/humphreys-lie-algebras/QUEUE.md) records the exact corrections.

- **Exercise 15.1** remains a fidelity hold under the arbitrary-characteristic reading of §15. In characteristic two, zero in the nilpotent Lie algebra sl₂ is regular under the Cartan criterion and semisimple, yet its eigenvalues coincide and its minimal and characteristic polynomials differ. The declarations `HumphreysCh4.exercise_15_1_counterexample_charTwo`, `exercise_15_1_repaired` and `exercise_15_1_charZero` prove the counterexample, the repair excluding precisely the simultaneous case of characteristic two and size two, and the characteristic-zero specialization.
- **§16.1** has a separate prose correction. The zero epimorphism from gl₂ to the zero algebra disproves the literal image equality for the sets defined using nonzero adjoint eigenvalues. The equality holds when the target has such an eigenvalue. Adjoining zero on both sides gives the unconditional formula and preserves the elementary group.
- **§16.5** is counted separately from the 19 headings. The proof gives elementary membership for diagonal automorphisms, `E(L) = Int(L)` and the semidirect product in `HumphreysCh4.section_16_5_aut_decomp`. It uses Exercise 14.6 and the highest-weight argument for `innerAut_fixes_cartan_of_stabilizes_borel`.
- **Chapter III** reflects the coordinator's 2026-12-13 ruling in both documents. Exercise 13.5 closed with the G₂ × G₂ counterexample and irreducibility guard. All 81 blocks (85 lettered items) are done.

## Verification

The book used Lean `v4.36.0-rc2`, Mathlib `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` and TauCeti `83769e442d55cda9d85b3927a93b286831c595ff`. The restored Git checkout under the ignored book-local `.lake` matched the manifest and had a clean working tree. The final checks used this complete checkout. The earlier partial source recovery was excluded.

The original imports of `ConjugacyTheorems16.lean` compiled in a targeted build (7,958 jobs, exit 0). Both that module and `Exercises16.lean` are imported by `Humphreys.lean`. A §8 compatibility fix moves the scalar through the adjoint map before simplifying the bracket, preserving the theorem statement.

With a fresh book output directory and the locked dependencies, the following command ran from `books/humphreys-lie-algebras` and **exited 0**.

```sh
env GIT_ALLOW_PROTOCOL=file LEAN_NUM_THREADS=3 lake --keep-toolchain --no-cache build
```

Lake completed all 8,167 jobs. All 70 source modules under `Humphreys/`, including all 32 Chapter IV modules, produced compiled outputs. Style and linter warnings remain.

- **Proof placeholders** — zero uses of `sorry`, `admit` or `native_decide` in book code. Chapter IV has zero textual matches. The only textual hit elsewhere is the word `sorry` in a Chapter VII documentation comment at `BinomialBasis26_1.lean:646`.
- **Axiom audit** — exit 0. After importing `Humphreys`, the audit selected every constant by its defining module under the `Humphreys` prefix and ran Lean's `collectAxioms` on each. It checked 7,665 constants, including 6,661 theorems and 882 Chapter IV constants. There were no book-defined axioms. The union was exactly `propext`, `Classical.choice`, `Quot.sound`. Individual `#print axioms` checks confirmed all three for the seven §16 headings, all eight §16 exercises, the §16.5 decomposition and the counterexamples and repairs.
