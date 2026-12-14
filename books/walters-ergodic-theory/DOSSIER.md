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

**M · upstream.** [PR 34031](https://github.com/leanprover-community/mathlib4/pull/34031) closed 5 November at 10:45:20 UTC with a Bors merge title and null GitHub `merged_at`. The [landed commit](https://github.com/leanprover-community/mathlib4/commit/994fb8edc8fe317229965ae18d488144e3fab7e3) at 10:35:38 and current [`Mathlib/Dynamics/BirkhoffSum/Maximal.lean`](https://github.com/leanprover-community/mathlib4/blob/611130ad06ebe04d7560638626983a5a8a1f5511/Mathlib/Dynamics/BirkhoffSum/Maximal.lean#L228) settle inclusion. Lines 228, 236 and 258 give the positive-supremum integral and maximal bounds. A maximal inequality alone gives no identification of the pointwise limit. A second upstream win is [`Mathlib/Dynamics/Ergodic/EmpiricalMeasure.lean`](https://github.com/leanprover-community/mathlib4/blob/611130ad06ebe04d7560638626983a5a8a1f5511/Mathlib/Dynamics/Ergodic/EmpiricalMeasure.lean#L111) lines 111 and 144, invariant probability existence including a compact forward-invariant set variant.

**A · relative to `MathlibExt/Dynamics/Ergodic/`.** All five named files exist at head. GitHub truncated the recursive tree, so the positive checks use the files directly. The release label “v2” is unconfirmed.

| File and line | Declaration and qualification |
|---|---|
| [Birkhoff.lean 543](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/Birkhoff.lean#L543) | `birkhoff_pointwise_ergodic` gives the integral limit for real integrable observables on an ergodic probability space. See also [`KingmanSigned/BirkhoffPointwise.lean`](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/KingmanSigned/BirkhoffPointwise.lean#L776) 776, `tendsto_birkhoffAverage_condExp_ae`, for the invariant conditional expectation. |
| [Kingman.lean 1139](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/Kingman.lean#L1139) | `kingman_subadditive` assumes probability preservation, measurable integrable terms, a.e. nonnegativity, zero initial term a.e. and a.e. subadditivity. The a.e. limit is integrable and invariant a.e. |
| [KingmanSigned.lean 355](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/KingmanSigned.lean#L355) | `kingman_ae_general` assumes finite measure, the cocycle of [`KingmanSigned/Basic.lean`](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/KingmanSigned/Basic.lean#L71) 71 and a lower bound on normalized expectations. It gives a.e. convergence to a real limit. No limit integral identity in this conclusion. |
| [KrylovBogolyubov.lean 101](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/KrylovBogolyubov.lean#L101) | `krylov_bogolyubov` produces an invariant Borel probability for a continuous self-map of a nonempty compact metric space. Prefer M here. |
| [MultipleRecurrence.lean 219](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/MultipleRecurrence.lean#L219) | `furstenberg_multipleRecurrence` gives positive measure for a finite arithmetic progression of returns. This exceeds ordinary recurrence. |

**R · relative to `ForMathlib/Dynamics/`.** All five paths resolve at the same revision.

| File and line | Evidence and boundary |
|---|---|
| [KolmogorovSinai.lean 532](https://github.com/rwst/lean-code/blob/a58c1a4348607997c806bb619a392954c693a358/ForMathlib/Dynamics/KolmogorovSinai.lean#L532), 557, 567 | `kolmogorovSinai` takes an extended nonnegative supremum over finite observations. Factor inequality and measurable-equivalence invariance are present. |
| [TopologicalPressure.lean 232](https://github.com/rwst/lean-code/blob/a58c1a4348607997c806bb619a392954c693a358/ForMathlib/Dynamics/TopologicalPressure.lean#L232), 330, 454 | `partitionPressure` reduces at zero to partition topological entropy. `entropyRate_add_integral_le_partitionPressure` bounds a fixed finite measurable observation's rate plus an integrable, bounded-above potential's integral under an invariant probability. Global metric pressure and the reverse bound still require work. |
| [EntropySemicontinuity.lean 260](https://github.com/rwst/lean-code/blob/a58c1a4348607997c806bb619a392954c693a358/ForMathlib/Dynamics/EntropySemicontinuity.lean#L260) | `upperSemicontinuous_entropyRate` assumes continuous dynamics and clopen fibers. Taking a supremum over partitions need not preserve upper semicontinuity. |
| [Bernoulli.lean 42](https://github.com/rwst/lean-code/blob/a58c1a4348607997c806bb619a392954c693a358/ForMathlib/Dynamics/Bernoulli.lean#L42), 51 | `IsBernoulli` uses a measure-preserving measurable equivalence to a one-sided iid shift with exact intertwining. It implies strong mixing. Check two-sided automorphisms separately. |
| [StronglyMixing.lean 56](https://github.com/rwst/lean-code/blob/a58c1a4348607997c806bb619a392954c693a358/ForMathlib/Dynamics/StronglyMixing.lean#L56), 62, 88, 233 | `IsStronglyMixing`, ergodicity under probability, transport and the infinite product shift. |

**B · screen claim contradicted.** [6 November activity](https://github.com/mseri/bet/commit/c9f2b11e80732268751a41180cd06f27e3b57b9c) checks out. Despite the header, [`BET/Birkhoff.lean`](https://github.com/mseri/bet/blob/fb9abd4d030302299314f40b5816c87ccc1e737d/BET/Birkhoff.lean#L431) has active `sorry` at 431, 452, 454, 456 and 469. The final conditional expectation and ergodic steps are comments. The root README points elsewhere for another proof. Assign no completed pointwise theorem here.

**E · relative to `ErgodicTheory/`.** [`MultiplicativeErgodic.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/MultiplicativeErgodic.lean#L59) 59, `oseledets_filtration`, takes an ergodic probability base, measurable pointwise invertible real matrices and log-norm integrability in both directions. Its measurable filtration concerns §10.2 outside scope. The screen's 62.7k line figure is stale under a physical line count. Summing newline counts over `ErgodicTheory/**/*.lean` in the pinned GitHub archive gives 110,751 including comments and blanks. Much more relevant are [`Ergodic/Birkhoff.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Ergodic/Birkhoff.lean#L751) 751, 776, [`Entropy/GeneratorTheorem.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/GeneratorTheorem.lean#L224) 224, [`Entropy/GeneratorTheoremTwoSided.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/GeneratorTheoremTwoSided.lean#L610) 610 and [`Krieger/SMB/BreimanTelescoping.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Krieger/SMB/BreimanTelescoping.lean#L306) 306, 359. These change the Chapter 4 assessment substantially.

**F · confirmed individual Walters reference.** The `MANIFEST.json` default environment is 0df444a (Lean 4.33.1). Its `envs/0df444a/index-000.jsonl` lists [Birkhoff1931.tendsto_birkhoffAverage_condExp](https://prove2.me/theorems/9af0260a-d09d-49f8-acd2-527b7042a0cc) as proved and explicitly cites Walters 1.14 alongside other sources. [Accepted solution of 31 October, line 326](https://github.com/prove2me/formalpedia/blob/4734b79fd81f40118e7bcbbe64c9451668554304/envs/0df444a/Solutions/hex_9a/hex_f0/Sol_Birkhoff1931_tendsto_birkhoffAverage_condExp.lean#L326) gives a.e. convergence to conditional expectation for a probability-preserving map and real integrable function. Omitting the six export header lines reproduces the index SHA-256 `5184280ded82401fe51220ee6d9b6983b43b34021a01d8ca5087e18114642733`. This is a positive lookup, not a census.

## Statement inventory by section

**Source and counting.** The [German National Library contents scan](https://d-nb.info/820372315/04), PDF sheets 2–4, SHA-256 `fb3a4de8628f247520ff741757fcb355a4963da953cc8917d3d8ba5b2de48293`, supplies the numbering, start pages and topic boundaries below. Of 71 sections, 10 in the preliminaries and 6 in Chapter 10 are outside scope. The 55 remaining rows are paraphrased groups of prospective statements and checks. The contents do not enumerate theorems or exercises. Mathematical targets are inferred from the headings, #68 and the declarations above. In particular the placement of SMB and decomposition is provisional. No full text was downloaded. The screen's 275–290 nodes and its per-gap estimates remain unverified. Before numbering nodes, collate a licensed copy for hypotheses, proofs versus mentions, examples, dependencies and exercises. Keep each exercise and each independent conclusion separately traceable.

| Section | Start | Candidate obligations |
|---|---:|---|
| 1.1 | 19 | Characterize preservation by preimages and pushforward. Verify iterates, rotations and shifts. |
| 1.2 | 23 | Separate classification, orbit and statistical questions. Flag problems versus asserted results. |
| 1.3 | 24 | Pullback preserves L² norms. Identify the adjoint or inverse in the automorphism case. |
| 1.4 | 26 | Show almost every point of a measurable set returns infinitely often. |
| 1.5 | 26 | Compare invariant sets, invariant functions and ergodicity. Test circle rotations. |
| 1.6 | 34 | Pass from maximal estimates to a.e. convergence and invariant integrals. Identify the ergodic limit. |
| 1.7 | 39 | Compare mixing, weak mixing, product ergodicity and ergodicity of powers. Find separating examples. |
| 2.1 | 53 | Descend point maps to Boolean maps on sets modulo null sets. Specify realization hypotheses. |
| 2.2 | 57 | Construct inverses and composites of intertwining maps on conull sets. |
| 2.3 | 59 | Transport dynamics to measure algebras and compare conjugacy with spatial isomorphism. |
| 2.4 | 62 | Identify effective obstructions to isomorphism and which converses are questions. |
| 2.5 | 63 | Induce a unitary intertwiner on L² and distinguish it from a spatial map. |
| 2.6 | 66 | Transport eigenvalues, multiplicities and invariant subspaces through intertwiners. |
| 3.1 | 68 | Normalize eigenfunctions, multiply and conjugate them, prove simplicity in the ergodic case. |
| 3.2 | 69 | Use dense eigenfunction span to classify discrete-spectrum systems by eigenvalue data. |
| 3.3 | 72 | Realize the data by a compact group rotation and check Haar ergodicity and character completeness. |
| 4.1 | 75 | Form joins, refinements and generated σ-algebras modulo null sets. |
| 4.2 | 77 | Prove nonnegativity, the log-cardinality bound and equality cases for partition entropy. |
| 4.3 | 80 | Establish conditional chain rules, monotonicity under conditioning and convergence along refinements. |
| 4.4 | 86 | Prove block subadditivity and the rate limit. Take the system supremum. |
| 4.5 | 89 | Compare factors, powers and conjugates. Track partition dependence separately. |
| 4.6 | 94 | Reduce to generating partitions or refining families. Check information convergence against SMB. |
| 4.7 | 100 | Compute independent symbol rates and contrast zero entropy examples. |
| 4.8 | 103 | Use entropy to separate systems and examine the limits of classification by one number. |
| 4.9 | 105 | Relate independent generators, Bernoulli automorphisms, K systems and mixing implications. |
| 4.10 | 113 | Construct the maximal invariant zero-entropy σ-algebra and check its factor property. |
| 4.11 | 114 | Sample names at selected times and compare sequence entropy with the ordinary rate. |
| 4.12 | 115 | Recheck generator and extension arguments for endomorphisms without inverse iterates. |
| 4.13 | 116 | Separate historical comments and references from proof obligations. |
| 5.1 | 118 | Build compact dynamical examples and check continuity, invertibility and orbit structure. |
| 5.2 | 120 | Compare dense orbits with absence of proper nonempty closed invariant subsets. |
| 5.3 | 123 | Prove closedness and invariance properties of the nonwandering locus. |
| 5.4 | 127 | Compare open-set hitting and dense orbit criteria with countability and Baire hypotheses. |
| 5.5 | 133 | Transport continuous eigenfunctions under conjugacy and test separation of points. |
| 5.6 | 137 | Find expansive constants and compare finite orbit windows for homeomorphisms. |
| 6.1 | 146 | Establish regularity, weak convergence and compactness of probabilities on compact metric spaces. |
| 6.2 | 150 | Obtain invariant measures by orbit averages. Show compactness and convexity of the invariant set. |
| 6.3 | 154 | Characterize extreme points, express mixing by correlations and check the scope of decomposition. |
| 6.4 | 156 | Locate invariant supports, build periodic orbit measures and relate full support to transitivity under ergodicity. |
| 6.5 | 158 | Compare unique invariance with uniform convergence of continuous time averages. |
| 6.6 | 162 | Test uniqueness and multiplicity on rotations and periodic systems. |
| 7.1 | 164 | Join iterated open covers, minimize cardinality, prove the rate exists and is conjugacy invariant. |
| 7.2 | 168 | Compare separated and spanning sets in orbit metrics with cover growth on compact spaces. |
| 7.3 | 176 | Compute model rates and track entropy under powers, products and factors. |
| 8.1 | 182 | Prove affinity or concavity at the correct level and isolate conditions for upper semicontinuity. |
| 8.2 | 187 | Bound each invariant rate by topological entropy and construct measures approaching the opposite bound. |
| 8.3 | 191 | Give sufficient conditions for attainment. Separate existence and uniqueness. |
| 8.4 | 196 | Compare Haar and topological rates for affine systems under the stated group hypotheses. |
| 8.5 | 203 | Relate periodic point growth and weak limits of periodic measures to entropy under additional hypotheses. |
| 8.6 | 205 | Compare measure-covering counts in orbit metrics with partition rates, checking ergodicity. |
| 9.1 | 207 | Weight orbit names by exponential potential sums and compare pressure definitions. |
| 9.2 | 214 | Check monotonicity, constant shifts, coboundary invariance and convexity. |
| 9.3 | 217 | Identify pressure with the supremum of entropy plus potential integral. Recover §8.2 at zero. |
| 9.4 | 221 | Recover invariant probabilities from pressure inequalities. Check finite topological entropy assumptions. |
| 9.5 | 223 | Characterize maximizing measures and check when equilibrium states exist or are unique. |

## Mathlib readiness

Search boundary as of 14 December. I inspected M's untruncated path list and searched the `Mathlib/Dynamics/` sources for pointwise ergodic, mixing, Halmos–von Neumann, decomposition, KS, SMB, pressure and variational principle terminology. Paths in column two are relative to that directory unless prefixed with `Mathlib/`. Gaps mean no matching end result located in this audit. They are not claims of nonexistence.

| Ch. | Available in M | Remaining work and external evidence |
|---|---|---|
| 1 | `Ergodic/MeasurePreserving.lean`, `Conservative.lean` 159 and `Function.lean` 107 in that same folder. `BirkhoffSum/Maximal.lean` and [`Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean`](https://github.com/leanprover-community/mathlib4/blob/611130ad06ebe04d7560638626983a5a8a1f5511/Mathlib/Analysis/InnerProductSpace/MeanErgodic.lean#L92) 92. | Hilbert norm convergence differs from a.e. convergence. A, E and F cover the latter. R and A's [`Mixing.lean`](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/Mixing.lean#L76) 76–111 cover strong mixing consequences. Still compare weak mixing, product criteria and strict implications. |
| 2 | `Ergodic/MeasurePreserving.lean` 64–89 handles a.e. congruence, inverses and restrictions. | Need coherent transport between point, measure-algebra and unitary notions. A's [`KolmogorovSinaiEntropy.lean`](https://github.com/facebookresearch/atlas-lean/blob/687b1d3b45dba9b2285840a00f2c387ebf94c2e0/MathlibExt/Dynamics/Ergodic/KolmogorovSinaiEntropy.lean#L293) 293 has mod-zero isomorphism invariance for entropy. E's [`Ergodic/EigenvalueMixing.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Ergodic/EigenvalueMixing.lean#L142) 142 assumes a pointwise eigenrelation. |
| 3 | `Ergodic/AddCircleAdd.lean` 32–35 tests rotations. See also `Mathlib/MeasureTheory/Measure/Haar/Basic.lean` and `Mathlib/Topology/Algebra/PontryaginDual.lean`. | Need a multiplicative eigenbasis and spatial realization. A's `MathlibExt/Analysis/InnerProductSpace/DiscreteSpectrum.lean` defines a diverging nonnegative sequence, unrelated to Koopman pure point spectrum. |
| 4 | `Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean` and `Mathlib/Analysis/SpecialFunctions/BinaryEntropy.lean` supply ingredients. | No upstream partition-to-system development located. E supplies finite generators and SMB. Reconcile E, A and R before porting. Pinsker, K, sequence and countable variants need separate checks. |
| 5 | `Minimal.lean` 52, `Transitive.lean` 54–76, `PeriodicPts/Lemmas.lean`, `SymbolicDynamics/Basic.lean`. | Specialize action APIs to forward maps versus homeomorphisms. Develop nonwandering, expansivity and continuous eigenfunction arguments. |
| 6 | `Ergodic/EmpiricalMeasure.lean` 111 and `Ergodic/Extreme.lean` 114. Also `Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean`. | Extreme iff ergodic does not construct a measurable family of ergodic components. Need concentration, barycenter and uniqueness with precise space assumptions. [PR 45904](https://github.com/leanprover-community/mathlib4/pull/45904) on uniform averages was open at lookup. |
| 7 | Under `TopologicalEntropy/`, `CoverEntropy.lean` 440, `NetEntropy.lean` 355 and `Semiconj.lean` 200 give uniform-space entropy, separated growth and factor control. | Compare entourages to Bowen metrics and the open-cover definition via compactness and Lebesgue numbers. Prove each example at the same normalization. |
| 8 | Combine Chapters 6 and 7. No upstream system KS interface located. | R gives clopen fixed-observation semicontinuity. The entropy map, null-boundary partitions, both variational bounds and attainment under additional hypotheses remain distinct tasks. |
| 9 | `BirkhoffSum/Basic.lean` and Chapter 7 support weighted sums. | R's fixed-partition bound and `ForMathlib/Dynamics/PressureTransfer.lean` 201 are partial. Need weighted separated growth, comparison, variational equality and equilibrium theory. |

**Live upstream watch.** [PR 40178](https://github.com/leanprover-community/mathlib4/pull/40178) closed. [PR 42078](https://github.com/leanprover-community/mathlib4/pull/42078) was open on 14 December with head `7faca438446905e14ec3df858423c2f920cbb1a2`. Its proposed [Pointwise.lean 323](https://github.com/lua-vr/mathlib4/blob/7faca438446905e14ec3df858423c2f920cbb1a2/Mathlib/Dynamics/BirkhoffSum/Pointwise.lean#L323) has `ae_tendsTo_birkhoffAverage_condExp`. The file is absent from M. Refresh before budgeting a port.

**Novelty boundary.** GitHub repository queries `ergodic theory language:Lean` and `"Walters" "ergodic" language:Lean`, the named projects and a web search for Walters, formalization, entropy and pressure yielded no matching chapter-by-chapter development. [Gouëzel's Isabelle AFP entry](https://isa-afp.org/entries/Ergodic_Theory.html) overlaps recurrence and ergodic theorems. The [Cambridge variational principle chapter](https://www.cambridge.org/core/books/abs/foundations-of-ergodic-theory/variational-principle/B529A8C14D263DC4FAD5654783DCF8C6) provides mathematical context for pressure specialization. Neither this search nor a missing filename can substantiate “never formalized in any assistant.” F shows direct textbook overlap even for a project organized by individual results.

## Five candidate pins

These are proposed theorem contracts. The page anchors above are for collation. Record exact edition, local result number, hypotheses, proof dependencies, imported revision, license, axiom closure and independent fidelity verdict per pin before freezing. No dependency changes here.

**Compatibility.** Root `lean-toolchain` and `lake-manifest.json` at the listed heads give the following comparison. A and E share a starting point for a future compatibility check. Their pinned Mathlib differs from M. A direct joint import has not been tested.

| Source | Lean | Mathlib revision |
|---|---|---|
| M | 4.37.0-rc2 | M itself |
| A and E | 4.36.0 | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| R | 4.35.0-rc3 | `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22` |
| B | 4.37.0-rc2 | `c61cf71fac680970b165e18363185f4153f8ee0b` |

**P1 · Birkhoff pointwise, §1.6.** For a probability-preserving measurable self-map T and real integrable f, the averages over 0 ≤ k < n tend a.e. to E(f ∣ invariant σ-algebra). Derive a.e. invariance and equality of integrals on invariant sets, then the constant integral limit for ergodic T. No inverse assumption. Check F's attribution to 1.14 against print. Prefer the upstream proposal if landed, else compare E's `tendsto_birkhoffAverage_ae` (finite measure) and A's conditional version. Control representative changes by intersecting the countably many conull pullbacks. Test identity with nonconstant f to catch an erroneously constant limit. Track L¹ convergence separately.

**P2 · Halmos–von Neumann, §§2.3–3.3.** Start with an ergodic probability automorphism on a standard probability space with separable complex L² and dense span of Koopman eigenvectors. Target a mod-zero isomorphism to a Haar rotation by a dense cyclic generator on a compact metrizable abelian group. Separate eigenvalue classification, realization and the converse. Compare the [Oberwolfach formulation, Theorem 3](https://publications.mfo.de/bitstream/handle/mfo/3321/OWR_2012_50.pdf?isAllowed=y&sequence=1#page=8) for a distinct Markov-isomorphism formulation. Check whether Walters requires only measure-algebra conjugacy or allows endomorphisms. Normalize representatives simultaneously on a conull set for the countable eigenvalue group, enforce multiplication, push evaluation to the dual and prove Haar law by characters. Use density to recover the full σ-algebra and justify spatial realization separately. An arbitrary unitary need not preserve products. Test a finite cyclic rotation and an irrational circle rotation.

**P3 · Kolmogorov–Sinai generator, §§4.4–4.6, 4.12.** On a standard Borel probability space take finite P with forward pullbacks generating modulo null sets. For preserving T require hμ(T) = hμ(T,P). For an automorphism use all integer translates instead. E's `Entropy/GeneratorTheorem.lean` 224 and [`Krieger/GeneratorEntropy.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Krieger/GeneratorEntropy.lean#L63) 63 are the mod-zero endpoints. The latter improves on the literal two-sided generation condition at `Entropy/GeneratorTheoremTwoSided.lean` 610. Compare any Q by conditioning on growing P windows, then let conditional entropy vanish. Test the two-sided shift's coordinate partition, which misses the past with forward observations alone. Do not extend the finite pin to countable finite-entropy partitions without a truncation proof.

**P4 · Shannon–McMillan–Breiman, Chapter 4 companion.** For ergodic probability-preserving T on a standard Borel space and finite measurable P, let Pₙ(x) be the cell of the length-n name. Require −log μ(Pₙ(x))/n → hμ(T,P) a.e. and separately in L¹. E's `Krieger/SMB/BreimanTelescoping.lean` 306 and 359 prove the corresponding information-function statements. Line 205 of [`Krieger/SMB/InfoFunction.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Krieger/SMB/InfoFunction.lean#L205) takes the negative real log of the atom mass. Check the cell convention, exclude null names simultaneously and use the conditional information chain, tail estimate and P1. No generator needed until replacing the rate by system entropy. Test a biased iid shift and a trivial partition. Confirm whether the book states, cites or omits this result before counting it.

**P5 · variational principle, §§8.2 and 9.3.** For continuous T on a nonempty compact metric space and continuous real φ, use natural logs and extended real values. Define pressure from the small-scale limit of limsup normalized log suprema of sums of exp(Sₙφ) over finite separated sets in the n-step max metric. Require

P(T,φ) = sup over invariant Borel probabilities μ of (hμ(T) + ∫φ dμ).

* For the measure-to-pressure bound, approximate partition cells by disjoint compact cores. Control the conditional entropy loss and potential oscillation when comparing names to separated sets. R 454 alone leaves the geometric comparison open.
* For the opposite bound, normalize near-optimal orbit weights, average their pushforwards and extract an invariant weak limit at fixed scale. Choose a smaller-diameter partition with limit-null boundaries. Bound long names by averaged fixed-length blocks plus edge errors, pass to the weak limit for each block length, then take the infimum and finally shrink scale. No global upper semicontinuity assumption.
* Check zero potential against M's cover entropy and constant shifts against additive translation. A one-point system with negative constant potential catches a wrong nonnegative codomain. Preserve infinite entropy and avoid claiming the supremum is attained.

## Recommended order and decision

1. **Chapters 1 and 5 foundations.** Set the conventions for measure preservation, a.e. equality, iterates and orbit metrics. Recheck P1 upstream. Use rotations and shifts as common examples.
2. **Chapter 2 and the algebra of Chapter 4.** Define mod-zero transport once. Use E's [`Entropy/Partition/Basic.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/Partition/Basic.lean#L69) 69 as the candidate finite representation. Its cells cover exactly but overlap on null sets. Break ties measurably, then compare all iterated name masses with R's finite maps. Identify E's limit ([`Entropy/KolmogorovSinai/Basic.lean`](https://github.com/marcmorningstar/lean4-ergodic-theory/blob/ae16fa3851e3ff46b64d05e3a2639662ece39863/ErgodicTheory/Entropy/KolmogorovSinai/Basic.lean#L226) 226) with R's infimum (440 in `KolmogorovSinai.lean`) by subadditivity. Prove nonnegativity before comparing EReal and ENNReal suprema.
3. **Chapters 6 and 7.** Establish invariant probabilities, weak-limit lemmas and equivalence of entropy definitions. Isolate ergodic decomposition as a separate milestone. P5 over all invariant probabilities can proceed without that decomposition.
4. **Finish Chapter 4 and the mixing hierarchy.** Verify P3 and P4 on the common partition API. Keep the two-sided, countable and nonergodic variants separate.
5. **Chapters 8 and 9.** Check the unweighted inequalities first, then share their block and compactness arguments with pressure. Deduce the zero-potential specialization without circular dependencies.
6. **Finish Chapter 3 and spectral applications in 5.** P2 can proceed after step 2 independently of entropy. Its spatial realization risk warrants a separate estimate before committing to the book.

**Do not pick Walters next on current evidence.** Retain it as a candidate. The strongest case for it is an integrated Lean treatment of Chapters 7–9, with substantial external assistance available for Chapter 4. The highest risks are the global pressure comparison, spatial realization and measurable decomposition. A failed partition translation would also invalidate much of the anticipated reuse. Reconsider after the coordinator checks the four existing Gate 4 prerequisites, a licensed statement census resolves the variants, and a single-revision feasibility assessment covers both the entropy translation and these three risks. The historical slot number is a screen rank. No ordinal selection, pin freeze or proof lane follows from this report.

DOSSIER COMPLETE.
