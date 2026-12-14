# Peter Walters · An Introduction to Ergodic Theory

Springer GTM 79 (1982) · Chapters 1–9 · 14 December 2026 UTC · [FE #68](https://github.com/derekblair/formalize-everything/issues/68)

**Hold selection.** The best opportunity is to connect measure entropy to topological dynamics in Chapters 7–9. The principal uncertainty is whether the partition and pressure theories agree at the required generality. The [v4 crossed review](https://github.com/derekblair/formalize-everything/issues/68#issuecomment-6793987043) passed with issues and retained four Gate 4 prerequisites in the desk dossier (§6.2 item 3). The [November novelty ruling](https://github.com/derekblair/formalize-everything/issues/68#issuecomment-6980043286) says partial overlap. Neither selects the book. This independent source refresh leaves those gates in force.

## Repository evidence

GitHub default branches sampled 14 December. Dates are UTC head committer times. Follow each tree link and append the indicated path, or replace `tree` with `blob` and add the path and line anchor. Source inspection only. No compilation, transitive axiom audit or permission to redistribute follows from a declaration.

| Key | Repository and branch | Revision | UTC |
|---|---|---|---|
| M | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/611130ad06ebe04d7560638626983a5a8a1f5511) · master | `611130ad06ebe04d7560638626983a5a8a1f5511` | 2026-12-14T14:13:14Z |
| A | [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/tree/687b1d3b45dba9b2285840a00f2c387ebf94c2e0) · main | `687b1d3b45dba9b2285840a00f2c387ebf94c2e0` | 2026-12-14T15:12:40Z |
| R | [rwst/lean-code](https://github.com/rwst/lean-code/tree/a58c1a4348607997c806bb619a392954c693a358) · main | `a58c1a4348607997c806bb619a392954c693a358` | 2026-10-23T15:37:38Z |
| B | [mseri/bet](https://github.com/mseri/bet/tree/fb9abd4d030302299314f40b5816c87ccc1e737d) · main | `fb9abd4d030302299314f40b5816c87ccc1e737d` | 2026-12-11T15:42:08Z |
| E | [marcmorningstar/lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory/tree/ae16fa3851e3ff46b64d05e3a2639662ece39863) · main | `ae16fa3851e3ff46b64d05e3a2639662ece39863` | 2026-12-01T09:47:35Z |
| F | [prove2me/formalpedia](https://github.com/prove2me/formalpedia/tree/4734b79fd81f40118e7bcbbe64c9451668554304) · main | `4734b79fd81f40118e7bcbbe64c9451668554304` | 2026-12-14T14:03:34Z |

**M · upstream.** [PR 34031](https://github.com/leanprover-community/mathlib4/pull/34031) closed 5 November at 10:45:20 UTC with a Bors merge title and null GitHub `merged_at`. The [landed commit](https://github.com/leanprover-community/mathlib4/commit/994fb8edc8fe317229965ae18d488144e3fab7e3) at 10:35:38 and current `Mathlib/Dynamics/BirkhoffSum/Maximal.lean` settle inclusion. Lines 228, 236 and 258 give the positive-supremum integral and maximal bounds. A maximal inequality alone gives no identification of the pointwise limit. A second upstream win is `Mathlib/Dynamics/Ergodic/EmpiricalMeasure.lean` lines 111 and 144, invariant probability existence including a compact forward-invariant set variant.

**A · relative to `MathlibExt/Dynamics/Ergodic/`.** All five named files exist at head. GitHub truncated the recursive tree, so the positive checks use the files directly. The release label “v2” is unconfirmed.

| File and line | Declaration and qualification |
|---|---|
| Birkhoff.lean 543 | `birkhoff_pointwise_ergodic` gives the integral limit for real integrable observables on an ergodic probability space. See also `KingmanSigned/BirkhoffPointwise.lean` 776, `tendsto_birkhoffAverage_condExp_ae`, for the invariant conditional expectation. |
| Kingman.lean 1139 | `kingman_subadditive` assumes probability preservation, measurable integrable terms, a.e. nonnegativity, zero initial term a.e. and a.e. subadditivity. The a.e. limit is integrable and invariant a.e. |
| KingmanSigned.lean 355 | `kingman_ae_general` assumes finite measure, the cocycle of `KingmanSigned/Basic.lean` 71 and a lower bound on normalized expectations. It gives a.e. convergence to a real limit. No limit integral identity in this conclusion. |
| KrylovBogolyubov.lean 101 | `krylov_bogolyubov` produces an invariant Borel probability for a continuous self-map of a nonempty compact metric space. Prefer M here. |
| MultipleRecurrence.lean 219 | `furstenberg_multipleRecurrence` gives positive measure for a finite arithmetic progression of returns. This exceeds ordinary recurrence. |

**R · relative to `ForMathlib/Dynamics/`.** All five paths resolve at the same revision.

| File and line | Evidence and boundary |
|---|---|
| KolmogorovSinai.lean 532, 557, 567 | `kolmogorovSinai` takes an extended nonnegative supremum over finite observations. Factor inequality and measurable-equivalence invariance are present. |
| TopologicalPressure.lean 232, 330, 454 | `partitionPressure` reduces at zero to partition topological entropy. `entropyRate_add_integral_le_partitionPressure` bounds a fixed finite measurable observation's rate plus an integrable, bounded-above potential's integral under an invariant probability. Global metric pressure and the reverse bound still require work. |
| EntropySemicontinuity.lean 260 | `upperSemicontinuous_entropyRate` assumes continuous dynamics and clopen fibers. Taking a supremum over partitions need not preserve upper semicontinuity. |
| Bernoulli.lean 42, 51 | `IsBernoulli` uses a measure-preserving measurable equivalence to a one-sided iid shift with exact intertwining. It implies strong mixing. Check two-sided automorphisms separately. |
| StronglyMixing.lean 56, 62, 88, 233 | `IsStronglyMixing`, ergodicity under probability, transport and the infinite product shift. |

**B · screen claim contradicted.** [6 November activity](https://github.com/mseri/bet/commit/c9f2b11e80732268751a41180cd06f27e3b57b9c) checks out. Despite the header, `BET/Birkhoff.lean` has active `sorry` at 431, 452, 454, 456 and 469. The final conditional expectation and ergodic steps are comments. The root README points elsewhere for another proof. Assign no completed pointwise theorem here.

**E · relative to `ErgodicTheory/`.** `MultiplicativeErgodic.lean` 59, `oseledets_filtration`, takes an ergodic probability base, measurable pointwise invertible real matrices and log-norm integrability in both directions. Its measurable filtration concerns §10.2 outside scope. The screen's 62.7k line figure is stale under a physical line count. Summing newline counts over `ErgodicTheory/**/*.lean` in the pinned GitHub archive gives 110,751 including comments and blanks. Much more relevant are `Ergodic/Birkhoff.lean` 751, 776, `Entropy/GeneratorTheorem.lean` 224, `Entropy/GeneratorTheoremTwoSided.lean` 610 and `Krieger/SMB/BreimanTelescoping.lean` 306, 359. These change the Chapter 4 assessment substantially.
