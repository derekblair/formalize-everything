# J. W. Milnor · Topology from the Differentiable Viewpoint

[FE #70](https://github.com/derekblair/formalize-everything/issues/70) · Research refresh · 14 December 2026 UTC

**Hold Milnor.** The signed degree calculation has become a particularly strong reuse candidate. The missing comparison is at the next level. Given a homotopy of sphere maps, can we construct a compact embedded cobordism with the *specified differential frames* at both ends, and conversely? A continuous collapse map alone answers neither question.

## Source audit

Default heads sampled 14 December. All dates without a year refer to 2026. Each key below fixes the repository, commit, UTC committer date and base directory. File stems in the audit and ledger take the suffix `.lean`. Versions come from the root `lean-toolchain`.

| Key | GitHub source | UTC | Lean | Base |
|---|---|---|---|---|
| M | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/611130ad06ebe04d7560638626983a5a8a1f5511) | Dec 14 14:13:14 | 4.37.0-rc2 | Mathlib/Geometry/Manifold |
| A | [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/tree/5d2bbea27beea4c52237341f01ad734ae807f723) | Dec 14 16:37:31 | 4.36.0 | MathlibExt/Geometry/Manifold |
| T | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/12b68760e4bb6a1b77c50bfda4370eb41e9e4dc6) | Dec 14 14:53:56 | 4.37.0-rc2 | TauCeti/Geometry/Manifold |
| B | [vltanh/lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point/tree/5f650f00b1db63837a452696331a98ca886b94a8) | Nov 8 15:45:08 | 4.36.0-rc2 | FixedPoint/Brouwer |

Root LICENSE files carry Apache 2.0 text. A also includes a prefatory ML-use notice. Check that text separately before adoption. These are source comparisons, with no builds or transitive axiom certification. None of these heads uses the programme's 4.34.1. Both A and T recursive GitHub trees reported truncation. The positive checks below use file contents at the indicated revisions. “Open” throughout means no full match established in the material examined.

### A · What the nine filenames buy

| File and line | Declaration | Actual scope and limit |
|---|---|---|
| Sard 1426, 1452 | sard_euclidean_open, sard_theorem | Smooth maps on finite-dimensional real open sets, Haar-null critical image. Manifold version has Euclidean target. |
| ParametricSard 389 | parametricSard | Smooth Euclidean product family with a fixed regular value for the total map. Exceptional parameters are null. |
| OneDimensional 3353, 5419 | connected_boundaryless_one_manifold_classification, compact_connected_one_manifold_with_boundary_classification | Smooth circle or line without boundary, circle or closed interval in compact half-space model. Connected, Hausdorff, second countable. Missing the noncompact case with nonempty boundary. |
| CollarNeighborhood 2769 | topological_collar_neighborhood_of_smooth_manifold_with_boundary | Open embedding of boundary times [0,1) fixed at zero, no smooth collar conclusion. |
| TubularNeighborhood 595 | tubular_smoothRetraction | Closed smooth Euclidean embedding of boundaryless manifold gives neighborhood retraction. Nearest-point uniqueness and a chosen framed product require more. |
| ThomTransversality 105, 144 | thom_transversality_uniform_approx_regular_value_zero and compact-source variant | Perturbs an already smooth Euclidean-valued map uniformly to make zero regular. No continuous-input smoothing. |
| HairyBall 1243 | hairyBall_even_sphere_ambient | Continuous ambient field orthogonal to each radius in dimension 2k+1 vanishes somewhere on the unit sphere. |
| MorseLemma 1466 | morse_lemma | Smooth Euclidean function critical at zero with nondegenerate Hessian, local diffeomorphic quadratic form. |
| MorseTheory 26–57 | morseQuadratic, contDiff_morseQuadratic, morseQuadratic_zero_index, morseQuadratic_of_le | Quadratic model calculations. No Euler index formula here. |

**CORRECTION.** The screen's “v2” label is not used as a reproducible revision. The Appendix, smooth collar, approximation and Morse conclusions must be assessed separately.

### T · Degree, frames and integration

* **Degree/Basic** 112 defines `degreeAtRegularValue` by a signed finite-support sum. **Degree/Global** 156, 276 proves `degreeAtRegularValue_eq_of_isRegularValue` for proper smooth maps and `degree_eq_of_homotopy` for compact source with a smooth cylinder homotopy. The setting is equal-dimensional oriented boundaryless Hausdorff smooth manifolds, connected σ-compact target. Its `degree_eq_degreeAtRegularValue` joins those two conclusions. The proof uses integration. **Degree/Cobordism** gives `degreeAtRegularValue_boundaryOrientation_comp_subtypeVal_eq_zero`.
* **CORRECTION** to any inference from Basic alone. In `TauCeti/AlgebraicTopology/Singular/LocalHomology/Degree` the homological theory has its own `degree_eq_of_homotopy` and `degree_comp`. **Degree/Homological** 384 includes `degree_toHomologicalOrientation_eq_degree` and `singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul`. **Degree/ModTwo** 109 gives `IsRegularValue.natCast_ncard_preimage_eq` with fundamental classes supplied in the ring ZMod 2 (more generally a Dedekind-finite ring with trivial unit group). Keep those inputs visible.
* **Boundary/SignedCount** 82,119 gives `finsum_signBasis_orientationAt_boundaryOrientation_eq_zero` and equal cardinalities of the two signs. **TauCeti/Geometry/Diffeomorphism/Diffeotopy/Homogeneity** 135 gives `exists_diffeotopy_final_apply_eq` with compact support on a preconnected manifold, regularity m ≥ 1 and m+1 ≤ n. The directory is outside Manifold.
* **PontryaginThom/Basic** proves `continuous_pontryaginThomCollapse` for a supplied tube with compact core and Hausdorff ambient space. Its `pontryaginThomSphereMap` uses the one-point compactification model. **Existence** in that directory gives `exists_isFramedTube_isLocalDiffeomorph` and `exists_pontryaginThomCollapse`. **NormalFraming** 419 strengthens the tube result via `exists_isFramedTube_tubeNormalMap_eq` with a global smooth linear normal trivialization and smooth inverse. **Independence** proves `IsFramedTube.pontryaginThomSphereMap_homotopicRel` under transition data. This is substantial control over choices for a fixed embedding. It does not identify the quotient by arbitrary embedded framed bordisms.
* **VectorField/PoincareHopf** 81, `finsum_zeroSign_eq_eulerChar`, handles C¹ fields on compact boundaryless manifolds, even disconnected or nonorientable, with all zeros nondegenerate. Dropping nondegeneracy and allowing outward boundary conditions are separate obligations.
* **CORRECTION.** GitHub contents at T returned HTTP 404 for `TauCetiRoadmap/DifferentialGeometry`. The root listing has no TauCetiRoadmap. Actual proofs include **DifferentialForm/Integration/Stokes** 42 `integralTopForm_mextDeriv` (compactly supported C¹ form, oriented smooth Hausdorff σ-compact manifold with outward-first boundary), **SmoothSingular/DeRham/Theorem** 111,139 (degree zero and contraction) and **SmoothSingular/DeRham/Equiv** 168 `bijective_deRhamHom` (all degrees on finite-dimensional Hausdorff σ-compact smooth manifolds, corners allowed).

### M and B · Scope controls

M's complete recursive tree yielded exactly 80 Lean files below the stated base. Reading those files and searching declaration names for Sard, regular value, degree and classification did not locate the four target developments there. The tree elsewhere has Pontryagin duality, a different subject. Useful starting points include IsManifold/Basic 777,1034 (`IsManifold`, `TangentSpace`), ContMDiff/Defs 216 (`ContMDiff`), MFDeriv/Defs 352 (`mfderiv`), LocalDiffeomorph 180 (`localInverse`) and Instances/Sphere 252 (`stereographic`). The ambient-extension convention in §1 still needs a comparison with charts.

B's Ball 118,135 gives `exists_fixedPoint_closedBall_zero_one` and `exists_fixedPoint_closedBall`. SmoothFixedPoint 101 uses the ray construction, SmoothRetraction 120 proves `no_contDiffAt_retraction`, and Ball 65 supplies approximation. As the [v4 correction](https://github.com/derekblair/formalize-everything/issues/70#issuecomment-6796443486) explains, this is the later Jacobian-integral and convolution route, distinct from the 1965 parity argument.

### Additional checks and corrections

* [TauCetiProject/TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/c5d46a6023095209cb19981ffd34a97aecf26c0a/TauCetiRoadmap/DifferentialGeometry/Suggested.lean) (Dec 14 16:57:28) is a **separate repository**. See lines 98–114 and 738–862. In particular `bijective_integral_compactlySupportedDeRhamCohomology` and `bijective_poincarePairing` there end in sorry. The roadmap's discussion of pending degree invariance is superseded by T Global. Homogeneity 72 explicitly assumes boundarylessness. Extending the isotopy to a manifold with boundary needs support control inside the interior.
* [urkud/SardMoreira](https://github.com/urkud/SardMoreira/blob/2786449df1be8e744079aec91b2fdc7e9715264b/SardMoreira/MainTheorem.lean#L607) (Nov 17 21:47:22) proves `dimH_image_le_sardMoreiraBound_of_finrank_le` for a derivative-rank bound and pointwise Hölder differentiability. A dimension bound at equality alone need not imply measure zero. [fpvandoorn/sard](https://github.com/fpvandoorn/sard/blob/77da83ff581fc9bf8af67e18ba8949cf555cc41c/README.md) (2024-10-07 13:51:21) describes a project toward Sard–Smale. Neither project status determines T's theorem.
* [KitaKen1](https://github.com/KitaKen1/lean-eval-pi-succ-sphere-n-mulequiv-zmod-two/blob/de4d09ac3e86a17d4544c1c86839336ec03a4734/Submission.lean#L7) (Aug 9 12:31:22) states and proves `pi_succ_sphere_n_mulEquiv_zmod_two` for n ≥ 3. Its README explicitly describes a framed-cobordism proof. **CORRECTION** to any broad absence claim for this method. This computes πₙ₊₁(Sⁿ), a special family, without giving the classification for general M.
* [Formalpedia](https://github.com/prove2me/formalpedia/blob/acf1cadf94817574ae8d3e7431e847c0685314b6/envs/0df444a/Solutions/Sol_HryniewiczCriterion_isLinkingNumber_of_gaussLinkingIntegral_eq.lean#L1026) at Nov 10 06:05 proves a Gauss integral criterion for disjoint periodic C² curves on the unit sphere in ℝ⁴. The same path returned 404 at head `4734b79fd81f40118e7bcbbe64c9451668554304` (Dec 14 14:03:34). Neither historical proof nor missing path settles arbitrary-dimensional Problem 13. The [older LeanPool path failures](https://github.com/derekblair/formalize-everything/issues/70#issuecomment-6773925537) remain historical only. A Lean-language repository search for LeanPool returned two Erdős projects and did not establish a current source for those paths.
* Local text scan of the downloaded A manifold files, T degree, regular-value, Sard, boundary, PontryaginThom, Morse and tubular sources, Homogeneity, the additional Stokes, de Rham, PoincareHopf, orientation and smoothing files and B Brouwer files for standalone `sorry`, `admit`, `axiom`, `native_decide` found only English uses of “admit” in comments. This checks direct sources only. No claim of repository-wide freedom from placeholders follows.

**[Palomar](https://palomar-registry.org/)** via [the site's JSON endpoint](https://data.palomar-registry.org/api/v1/results?q=Milnor), revision 2703, release `e8406ef670eecf96c60e9e9bdc7f76f33c10f53f732e1ad277972232d70c3891`, 2,748 results in 2,043 projects. Each query had null next cursor. Counts overlap.

| q | Hits | Interpretation of returned metadata |
|---|---:|---|
| Milnor | 3 | B, genus-two quotients and Tate domains |
| Sard | 2 | López CMC and Maxwell, PALOMAR-2026-12-07-000023 and 2026-11-29-000135 |
| Brouwer | 8 | Includes **PALOMAR-2026-11-10-000001**, source commit exactly B, compact convex fixed point, balls and no retraction, analytic method |
| Hopf | 8 | Includes Hopf algebras (2026-09-30-000037), no advertised §7 classification |
| Pontryagin | 2 | Rationality and optimal control (2026-12-12-000026, 2026-11-21-000015) |
| transversality | 2 | Maxwell and optimal control as above |

**Other assistants.** [AFP mirror](https://github.com/isabelle-prover/mirror-afp-devel/tree/b839bf451c63c6d7645c9f2d514b2ad88934a2fd/thys/Smooth_Manifolds) (Dec 10 22:36:50), Tangent_Space.thy 1368 `dim_tangent_space` gives model dimension on the carrier for smooth manifolds, Sphere.thy 260 `c_manifold_atlas_sphere` supplies the smooth atlas, Partition_Of_Unity.thy 861 gives `extension_lemmaE`. Compare the [session index](https://www.isa-afp.org/entries/Smooth_Manifolds.html). **CORRECTION.** [Brouwer_Fixpoint.thy](https://github.com/isabelle-prover/mirror-isabelle/blob/bf809124b347c6493d207eddca6f82829ac9383b/src/HOL/Analysis/Brouwer_Fixpoint.thy#L1851) (Dec 10 22:02:20) belongs to HOL-Analysis. The Kuhn counting lemmas precede `brouwer_cube`, `brouwer_ball` and `brouwer` (continuous self-map of nonempty compact convex Euclidean set). No regular-value degree or framed classification identified in those developments.

**Discovery limits.** On Dec 14, GitHub CLI repository searches restricted to Lean returned zero for “Differentiable Viewpoint” and seven for “Milnor”. The latter were [Milnor K-theory](https://github.com/adamtopaz/lean_milnor/blob/0b049f074f571317f09396d3053ad1815590e90f/LeanMilnor/ToMathlib/MilnorK/Basic.lean) (2025-05-16 03:08:45, size 3 but defines a ring quotient), [Švarc–Milnor](https://github.com/GregorSamsa42/svarc-milnor/blob/c80c9a2af9dd3b72def4c2a99dc3a1e4781fb8e0/src/svarcmilnor.lean) (2024-08-18 12:48:26), [Milnor–Witt](https://github.com/robin-carlier/KMilnorWitt/blob/b06348b508e46df7d67de7fd1a616a09bc9c19c3/KMilnorWitt/Basic.lean) (Jun 13 16:57:54), adamtopaz/MilnorAlgDep-lean, lzq49775-lgtm/milnor-heat-lean, daviddhilbert/diamond-integral and Guilhermefds/gieseking-lean. Last four screened by name or description only. Code search for Milnor reached the 1,000-result cap. After a 403 rate limit, the phrase retry returned 17 paths, 13 T, one roadmap, two competemath/tengoku Sard files and kim-em/exotic-s4's curve rounding. Web searches combined the exact title with Lean 4/GitHub and Coq/Isabelle/Mizar/Agda, then Pontryagin, framed cobordism, Lean and Hopf. No unified project identified. This supports the [partial novelty ruling](https://github.com/derekblair/formalize-everything/issues/70#issuecomment-6988528153) within the search scope. It cannot prove a universal negative.

## Inventory and readiness

**Book source.** J. W. Milnor, *Topology from the Differentiable Viewpoint*, notes by D. W. Weaver, University Press of Virginia (1965), revised Princeton Landmarks edition (1997), ISBN 9780691048338. [Publisher](https://press.princeton.edu/books/paperback/9780691048338/topology-from-the-differentiable-viewpoint), [bibliographic preview](https://books.google.com/books?id=BaQYYJp84cYC), [library contents](https://www.gbv.de/dms/goettingen/233916806.pdf). Page references below are printed pages. For theorem labels and subparts I also consulted publicly indexed text snippets under Eastern Illinois University's course listing (search key `site:ux1.eiu.edu MilnorTopDiffVpt`, contents ix, section names, lemma and problem numbers). No book scan was downloaded. This is a reconstruction for planning. Complete typographic collation of both editions and incidental unlabelled remarks remains **unverified**.

Each numbered row is one obligation. D denotes a definition, R a remark or proof step, P a theorem posed as a problem. Other labels name results. Numbers before the status are local identifiers, never claims about printed numbering. Scope defaults to smooth embedded real manifolds, without boundary unless specified, and smooth maps. Closed means compact without boundary. M, A, T, B mean a corresponding definition or statement found at that key, allowing direct specialization and the intrinsic chart presentation. A private proof step counts as prior art but cannot be imported by name. **O** covers both gaps and partial matches, including cases where additional hypotheses need a substantial proof. Names in the audit above supply the paths for repeated citations. Each section heading scopes the book citation to every row beneath it.

### §1 · Smooth manifolds and smooth maps · pp. 1–9

| ID | Match | Obligation and evidence |
|---|---|---|
| 1.01 | O | D Smooth on arbitrary Euclidean subsets by local smooth ambient extensions, including at boundary points. |
| 1.02 | M | D Diffeomorphism, bijective and smooth in both directions on manifolds. Diffeomorph 85. |
| 1.03 | O | D Embedded m-manifold via local diffeomorphisms from open Euclidean sets, parametrizations and inverse coordinates. Compare IsManifold/Basic. |
| 1.04 | M | R Unit sphere in ℝⁿ⁺¹ has smooth dimension n. Instances/Sphere, EuclideanSpace.instIsManifoldSphere. |
| 1.05 | O | D Tangent plane as image of the parametrization derivative in ambient space. |
| 1.06 | O | This image has dimension m and is independent of parametrization. |
| 1.07 | O | D Differential by restricting any extension derivative to the tangent plane. |
| 1.08 | O | Independence of extension and image in the target tangent plane. |
| 1.09 | M | Identity differential is identity. MFDeriv/SpecificFunctions 151. |
| 1.10 | M | Chain rule at a point. MFDeriv/Basic 1247. |
| 1.11 | M | Diffeomorphisms induce tangent isomorphisms, hence preserve dimension. LocalDiffeomorph 453, Diffeomorph.mfderivToContinuousLinearEquiv. |
| 1.12 | T | Inverse function theorem, invertible differential between equal dimensions gives local diffeomorphism. RegularValue/Covering 55 and RegularValue 266. |
| 1.13 | T | D Regular point has onto derivative, critical otherwise. RegularValue 131. |
| 1.14 | T | D Regular value has only regular preimages, including empty fibre, versus critical value. RegularValue 134–161. |
| 1.15 | T | Equal dimensions imply discrete regular fibre, finite for compact source. RegularValue/Fibre 60,73. |
| 1.16 | T | For compact source, nearby fibres at a regular value consist of the same finite number of sheets. RegularValue/Open 68 and Covering 78,91, covering including empty fibres and smooth trivialization at attained values. |
| 1.17 | O | R Nonconstant polynomial extends smoothly over infinity on the Gauss sphere, with finitely many critical values. |
| 1.18 | M | Fundamental theorem of algebra, positive degree complex polynomial has a root. Mathlib/Analysis/Complex/Polynomial/Basic 41, Complex.exists_root. Milnor's sphere argument remains separate. |

### §2 · Sard and Brown · pp. 10–15 · uses §1, §3 and Appendix

| ID | Match | Obligation and evidence |
|---|---|---|
| 2.01 | O | D Measure zero by countable box covers of arbitrarily small total volume. |
| 2.02 | A | Sard, critical image null for smooth maps on open Euclidean domains. Sard 1426. |
| 2.03 | T | Brown corollary, regular values dense for manifold maps. Sard/Basic 237, ContMDiff.dense_isRegularValue. For a source with boundary see Sard/HalfSpace, ContMDiff.dense_isRegularValue_halfSpace. |
| 2.04 | T | Lemma 1, m ≥ n and regular y imply embedded fibre of dimension m−n. RegularValue/ManifoldLevel 257, exists_regularFiber_smoothEmbedding. |
| 2.05 | T | Lemma 2, tangent of this fibre equals derivative kernel. Same theorem, last conjunct. |
| 2.06 | O | R Orthogonal complement in the source tangent maps isomorphically to the target tangent. |
| 2.07 | M | D Closed model half-space and its hyperplane face. Instances/Real 65, EuclideanHalfSpace, up to coordinate permutation. |
| 2.08 | M | D Manifold with boundary and boundary locus. IsManifold/Basic 777 and IsManifold/InteriorBoundary 118. |
| 2.09 | T | Boundary is smooth of dimension m−1 for m positive. Boundary/Charts 311, isManifold_boundary. |
| 2.10 | T | Lemma 3, regular zero of a scalar function gives manifold {g ≥ 0} with boundary {g = 0}. RegularValue/Scalar/Sublevel/Basic 668,726 on −g. |
| 2.11 | O | Lemma 4, y regular for Xᵐ → Nⁿ and its boundary restriction gives smooth fibre with boundary exactly its intersection with ∂X. |
| 2.12 | T | R Compact 1-manifold has evenly many endpoints. Boundary/OneDimensional 785, even_ncard_boundary_euclideanHalfSpace_one. |
| 2.13 | O | Lemma 5, compact X with nonempty boundary has no smooth retraction onto that boundary. B only treats balls. |
| 2.14 | B | Lemma 6, smooth self-map of the closed unit ball has a fixed point. SmoothFixedPoint 101, using an ambient representative C¹ at each point of the ball. Passing from local extensions to one representative belongs to the §1 comparison. |
| 2.15 | B | Brouwer fixed point theorem, continuous self-map of that ball. Ball 118. |
| 2.16 | O | R Polynomial approximation with rescaling to stay in the ball. B's smoothing method differs. |

### §3 · Proof of Sard · pp. 16–19 · uses §1 and the Euclidean definitions of §2

For f on an open subset of ℝᵈ with values in ℝᵖ, p positive, write C for its critical set. Count the conclusion at 2.02 only.

| ID | Match | Obligation and evidence |
|---|---|---|
| 3.01 | A | D Cᵢ requires derivatives of orders 1 through i to vanish. Sard 109, flatPtsOn. |
| 3.02 | A | Step 1, image of C minus C₁ null by lower-dimensional induction. Sard 972, sard_step_one_aux. |
| 3.03 | A | Step 2, image of Cᵢ minus Cᵢ₊₁ null for i ≥ 1 by lower-dimensional induction. Sard 1152, sard_step_two_aux. |
| 3.04 | A | Step 3, image of Cₖ null when (k+1)p > d. Sard 954, sard_step_flat_very_flat_null. |
| 3.05 | A | R Assemble the strata by dimension induction. Sard 1308, sard_euclidean_aux. |
| 3.06 | T | R Finite regularity suffices, r ≥ max(1,d−p+1). Sard/Basic 228, ContMDiff.isNullSet_image_criticalPoints. |
| 3.07 | O | R Whitney obstruction to lowering regularity, C¹ real function on the plane with non-null critical image. A positive Sard theorem is insufficient. |

### §4 · Degree modulo two · pp. 20–25 · uses §§1–3 and Appendix

For the degree, M is closed, N connected without boundary, of the same dimension. For the Homotopy Lemma connectivity of N is unnecessary.

| ID | Match | Obligation and evidence |
|---|---|---|
| 4.01 | O | D Smooth homotopy is a smooth cylinder map with prescribed ends. T Degree/Global 276 uses the data explicitly. |
| 4.02 | O | D Smooth isotopy between diffeomorphisms requires diffeomorphic slices at every time. T SmoothIsotopy/Basic 57 only asks for embeddings. |
| 4.03 | O | Both relations are equivalences, with smooth concatenation by flattening the parameter near the join. |
| 4.04 | O | Homotopy Lemma, common regular fibres of smoothly homotopic maps have equal parity. T Degree/ModTwo 88 offers a homological route with extra inputs. |
| 4.05 | O | R When y also regular for the homotopy, its compact 1-fibre pairs endpoints. Otherwise perturb y using 1.16. |
| 4.06 | O | Homogeneity Lemma, a diffeomorphism isotopic to identity moves any interior point of a connected manifold to any other. T Homogeneity 135 covers the boundaryless case. |
| 4.07 | O | Theorem, all regular fibres have equal parity. T Degree/ModTwo 109 requires supplied fundamental classes and compactness restrictions. |
| 4.08 | O | D Mod-two degree as this common residue, with existence of a regular value. |
| 4.09 | O | Mod-two degree is smooth-homotopy invariant. Homological comparison for noncompact targets remains to be supplied. |
| 4.10 | O | R Identity on a connected closed positive-dimensional manifold has parity one, constants zero, hence no contraction. |

### §5 · Oriented manifolds and Brouwer degree · pp. 26–31 · uses §§1–4

Use §4 degree hypotheses with orientations on both manifolds. For the boundary argument X is compact oriented, M = ∂X with induced orientation.

| ID | Match | Obligation and evidence |
|---|---|---|
| 5.01 | T | D Orientation as a consistent choice of tangent orientations. Orientation/Basic 41, Orientation. |
| 5.02 | O | D Zero-dimensional orientation as a sign at each point, including the negative choice. Check the empty-basis convention separately. |
| 5.03 | T | D Boundary orientation, outward normal first. Boundary/InducedOrientation, boundaryOrientation and boundaryOrientation_spec. |
| 5.04 | O | D Product orientation by concatenating positive bases in factor order. |
| 5.05 | T | D Local sign at a regular preimage and signed sum deg(f,y). Degree/Basic 112–129. |
| 5.06 | T | Signed sum reduces to counting modulo two. Degree/Basic 336, degreeAtRegularValue_modEq_ncard. |
| 5.07 | T | Local constancy near a regular value. Degree/LocallyConstant 71, eventually_isRegularValue_and_degreeAtRegularValue_eq. |
| 5.08 | O | R Orient a regular 1-fibre of X → N by putting its tangent first, followed by lifts of a positive target basis. Relate endpoints to the local signs. |
| 5.09 | T | Signed boundary count of a compact oriented 1-manifold vanishes. Boundary/SignedCount 82. |
| 5.10 | T | Lemma 1, smooth extension over X forces signed count zero at each regular value of the boundary map. Degree/Cobordism 108. |
| 5.11 | T | Lemma 2, smoothly homotopic maps give equal counts at any common regular value. Degree/Global 173,276 together. |
| 5.12 | T | Theorem A, independence of regular value. Degree/Global 156. |
| 5.13 | T | D Brouwer degree as the resulting integer. Degree/Basic 362 and Global 173. |
| 5.14 | T | Theorem B, smooth homotopy invariance. Degree/Global 276. |
| 5.15 | T | Identity has degree one and constant maps have degree zero in positive dimension. Degree/Basic 394,404. |
| 5.16 | T | Circle powers have degree k, including negative powers. Degree/Circle 265, degree_zpow_id_circle. |
| 5.17 | T | Antipodal degree on Sⁿ, n ≥ 1, is (−1)ⁿ⁺¹. Orientation/Sphere 398,408, degree_neg_sphere. |
| 5.18 | T | Identity and antipodal map on even spheres are not homotopic. Degree/HairyBall 100, not_homotopic_id_neg_sphere. |
| 5.19 | T | Nowhere-zero smooth tangent field exists on Sⁿ iff n odd. Degree/HairyBall 158, exists_continuousOn_inner_eq_zero_and_ne_zero_iff_odd. A HairyBall gives the even obstruction. The odd witness in T is linear, hence smooth. |
| 5.20 | T | R On odd spheres identity is homotopic to the antipodal map. Apply TauCeti/Topology/Homotopy/Antipodal 49, homotopic_neg_of_ne_zero_of_inner_eq_zero, to the field in 5.19. |
| 5.21 | O | R A single coordinate reflection of the sphere reverses orientation, giving the antipodal sign by composition. |

The announcement of Hopf's converse has no separate row. Count it only at 7.16. In 5.17 the ambient dimension is n+1. The circle check gives +1. Do not apply a connected-target degree formula to S⁰.

### §6 · Vector fields and the Euler number · pp. 32–41 · uses §§1–5 and the tube of P11–12

| ID | Match | Obligation and evidence |
|---|---|---|
| 6.01 | O | D Smooth tangent field v(x) ∈ TₓM and isolated zero z. Compare T VectorField/PoincareHopf 81 for a section formulation. |
| 6.02 | O | D Local index in Euclidean coordinates as degree of v/‖v‖ on a small positively oriented sphere around z. Include the signed endpoint interpretation in dimension one. |
| 6.03 | O | R Independence of sufficiently small radius by annular homotopy. |
| 6.04 | O | R Plane power and conjugate-power examples give k and −k for positive k. T Degree/Circle gives the power calculation only. |
| 6.05 | O | Lemma 1, fields corresponding by a diffeomorphism of open sets have identical indices at corresponding isolated zeros, including orientation reversal. |
| 6.06 | O | Lemma 2, every orientation-preserving diffeomorphism of ℝᵐ is smoothly isotopic to identity. T SmoothIsotopy/Euclidean 61, exists_smoothIsotopy_of_det_pos, gives embedding slices with a common centre, without asserting surjectivity. |
| 6.07 | O | D Index on an arbitrary manifold via a local parametrization and inverse differential. |
| 6.08 | O | D Outward field along the boundary and Gauss map by the outward unit normal of a compact smooth domain. |
| 6.09 | O | Lemma 3 (Hopf), for such a domain in ℝᵐ an outward field with isolated zeros has index sum equal to boundary Gauss degree. |
| 6.10 | O | D Nondegenerate zero, derivative at zero invertible on tangent space. |
| 6.11a | O | Lemma 4, for a Euclidean field at such a zero the sphere index is the determinant sign. Using a sign as the definition leaves this comparison unpaid. |
| 6.11b | O | Lemma 5, at a zero of an embedded tangent field its derivative maps the tangent plane into itself. Nonzero determinant implies isolation and index equal to its sign. |
| 6.12 | O | Theorem 1, closed embedded M ⊂ ℝᵏ, nondegenerate zeros, index sum equals Gauss degree on boundary of a sufficiently small tube in ℝᵏ. |
| 6.13 | O | R Extend v to tube by adding normal displacement to v at nearest point. Zeros and signs agree, boundary field points out. |
| 6.14 | O | D Euler number as alternating cell count, compare alternating Betti sum. |
| 6.15 | O | Poincaré–Hopf, compact M, isolated zeros and outward on boundary, index sum equals Euler number. T VectorField/PoincareHopf 81 covers closed nondegenerate sign sums. |
| 6.16 | T | Step 1 ingredient, sign sum for a Morse gradient on a closed manifold equals Euler characteristic. Morse/PoincareHopf, IsMorse.finsum_sign_det_vectorFieldChartDerivative_mgradient. |
| 6.17 | O | Step 2, replace degenerate zeros locally by nondegenerate ones conserving total index. |
| 6.18 | O | Step 3, extend over a thickening in the boundary case without adding zeros, preserving Euler number. |
| 6.19 | O | R Hopf converse for connected closed M of vanishing index sum, a nowhere-zero field exists. |

### §7 · Framed cobordism and Pontryagin construction · pp. 42–51 · uses §§1–5 and tubular geometry

Unless stated otherwise M is closed of dimension m. N is closed embedded of codimension p. Use a regular value y of f into Sᵖ and a positive ordered basis b at y. The normal space here lies inside TM.

| ID | Match | Obligation and evidence |
|---|---|---|
| 7.01 | O | D Embedded cobordism in M × [0,1], compact with prescribed products near the ends and no other boundary. |
| 7.02 | O | D Framing as a smooth ordered basis of each normal complement. T PontryaginThom/NormalFraming uses a quotient bundle. |
| 7.03 | O | D Framed cobordism with product frames on both end collars. |
| 7.04 | O | R Reflexivity, reversal and gluing make this an equivalence relation. |
| 7.05 | O | D Pontryagin manifold, fibre with frame obtained by inverting df on its normal space on b. |
| 7.06 | O | Lemma 1, changing b through positive bases preserves framed class. |
| 7.07 | O | Lemma 2, sufficiently near a regular value, nearby fibres are framed cobordant. |
| 7.08 | O | Lemma 3, common regular fibres of smoothly homotopic maps are framed cobordant, even when the homotopy has critical points over y. |
| 7.09 | O | Theorem A, class independent of regular value and positive basis. |
| 7.10 | O | Product Neighborhood Theorem, N × ℝᵖ gives an open tube fixed on N with prescribed normal derivatives. T NormalFraming 419 controls the normal quotient. Verify actual vectors before credit. |
| 7.11 | T | R Continuous collapse, tubular coordinates sent to their fibre coordinate in the one-point compactification, exterior to infinity. PontryaginThom/Basic, continuous_pontryaginThomCollapse. |
| 7.12 | O | Theorem C, every compact framed N occurs exactly as a Pontryagin manifold of a smooth sphere map, including the frame. |
| 7.13 | O | Lemma 4, equal framed fibres over y with the same b imply smooth homotopy. |
| 7.14 | O | Theorem B, smooth homotopy iff framed cobordism of the Pontryagin manifolds. Requires a relative construction on the cylinder. |
| 7.15 | O | R For M with boundary, maps and homotopies fixed at a basepoint on ∂M correspond to framed classes in its interior. |
| 7.16 | O | Theorem of Hopf, connected oriented closed Mᵐ, m positive, maps to Sᵐ are smoothly homotopic iff degrees agree. T Degree/Circle 537, homotopic_circle_iff_continuousDegree_eq, handles continuous circle self-maps. |
| 7.17 | O | R In the oriented case pair off opposite signs by disjoint framed arcs in the cylinder and move equal signs. |
| 7.18 | O | Theorem, connected nonorientable closed Mᵐ, homotopy classes into Sᵐ distinguished exactly by degree mod two. |
| 7.19 | O | R Orientation-reversing transport lets one cancel a pair without a global sign. |

### §8 · Exercises · pp. 52–54 · all are theorem obligations

Use the degree hypotheses of §§4–5 where applicable. Subletters outside printed P14 are editorial splits. The independent constructions in P8–12 should move earlier in execution.

| ID | Match | Obligation and evidence |
|---|---|---|
| 8.01 | T | P1 Degree multiplies under composition. Degree/Global 254, degree_comp for proper smooth maps. |
| 8.02 | O | P2 Degree-n complex polynomial induces smooth sphere map of degree n, including the chart at infinity. |
| 8.03 | O | P3 Pointwise distance strictly below two between sphere maps implies homotopy, smooth if both smooth. |
| 8.04a | O | P4 Uniform smooth approximation of continuous sphere maps on compact X. T SmoothApprox/Basic 309 gives a homotopic representative, which alone gives no prescribed error. |
| 8.04b | T | P4 Continuously homotopic smooth maps from compact X to a sphere are smoothly homotopic. SmoothApprox/Basic 345, Homotopic.exists_contMDiff_homotopy_Icc. |
| 8.05 | O | P5 Every map Mᵐ → Sᵖ with m < p is nullhomotopic. T Sard/Basic 109 gives the null-image ingredient for differentiable maps. |
| 8.06 | O | P6 Sphere endomap of degree different from (−1)ⁿ⁺¹ has a fixed point. |
| 8.07 | O | P7 Odd-degree sphere endomap takes some antipodal pair to an antipodal pair. |
| 8.08 | O | P8 Tangent plane of an embedded product is the product of tangent planes. |
| 8.09 | O | P9 Smooth graph is a manifold with tangent graph of df. |
| 8.10a | O | P10 Embedded total tangent space is smooth and df induces a smooth bundle map. |
| 8.10b | M | P10 Tangent map preserves identities and composition. MFDeriv/SpecificFunctions 160, tangentMap_id, and MFDeriv/Basic 1292, tangentMap_comp. |
| 8.11a | O | P11 Orthogonal normal bundle is a smooth embedded manifold. |
| 8.11b | O | P11 For compact boundaryless M, normal addition on the open ε-disc bundle is diffeomorphic onto the metric ε-neighborhood for small ε. |
| 8.12a | O | P12 Footpoint strictly closer than every other point of M. A TubularNeighborhood 595 only gives a retraction. |
| 8.12b | O | P12 Replace sphere in P4 by manifold using this retraction. T SmoothApprox/Basic 345 covers the homotopy part for boundaryless targets. |
| 8.13a | O | P13 D For disjoint closed oriented Mᵐ,Nⁿ in ℝᵐ⁺ⁿ⁺¹, linking is the degree of normalized x−y on M × N. |
| 8.13b | O | P13 Swapping factors multiplies linking by (−1)^((m+1)(n+1)). |
| 8.13c | O | P13 Vanishes when M bounds an oriented compact manifold disjoint from N. |
| 8.13d | O | P13 Define linking in Sᵐ⁺ⁿ⁺¹ independently of projection choices. |
| 8.14a | O | P14 For f from S²ᵖ⁻¹ to Sᵖ, link oriented fibres at distinct regular y,z. Prove local constancy in y. |
| 8.14b | O | P14 For common regular y,z and pointwise distance between f,g below distance y,z, replacing first fibre and then second preserves the linking number. |
| 8.14c | O | P14 Independence of the pair and of homotopy representative defines H(f). |
| 8.15a | O | P15 H vanishes for odd p. Check the low-dimensional linking convention before including p = 1. |
| 8.15b | O | P15 Postcomposition by g multiplies H by deg(g)². |
| 8.15c | O | P15 Hopf projection S³ → S² given by complex coordinate ratio followed by inverse stereographic projection has H = +1. |
| 8.16a | O | P16 D Tangent spaces spanning the ambient tangent space at every common point define transversality. Slightly deform framed N transverse to given N′. |
| 8.16b | O | P16 Smooth intersection in dimension n+n′−m, empty when negative. |
| 8.17a | O | P17 D Πᵖ(M) consists of codimension-p framed classes. Transverse intersection gives well-defined pairing to Πᵖ⁺ᑫ(M). |
| 8.17b | O | P17 Disjoint union gives abelian group when 2p ≥ m+2. Compare relative cohomotopy on p. 50. |

### Appendix · Classifying 1-manifolds · pp. 55–58 · uses §1 and boundary definitions

| ID | Match | Obligation and evidence |
|---|---|---|
| A.01 | O | D Arc-length parametrization is a unit-speed diffeomorphism from a nontrivial interval onto an open part of M. |
| A.02 | O | R Integrate speed for local existence, changes of parameter are translations or reflections on connected overlaps. |
| A.03 | O | Lemma, two such arcs overlap in at most two components. One allows extension over the union and two force a circle. |
| A.04 | A | Theorem, connected boundaryless case gives circle or open interval. OneDimensional 3353, using ℝ. |
| A.05 | A | Theorem, compact connected case gives circle or closed interval. OneDimensional 5419. |
| A.06 | O | Theorem, connected noncompact with nonempty boundary gives half-open interval. Need maximal extension with one endpoint. |
| A.07 | O | R Compact case without connectivity is a finite disjoint union of circles and closed intervals. Parity alone at 2.12 does not give the decomposition. |

## Reconciliation and readiness by chapter

A reproducible count takes exactly the rows with a dotted identifier in the first column and a one-letter match in the second. Strip trailing subletters and collapse repeated problem numbers only when counting surface problems. For a conservative surface estimate omit the 24 R rows, then count the 30 exercise rows as 17 problems. That gives **111** surface obligations and **148** expanded rows. These are editorial units, not a prediction of the number of Lean declarations. The old screen's 95 and 160–185 are not recovered by either rule. In particular, unpacking the proof of relative collapse could add many more declarations.

| Section | Rows | Running | M | T | A | B | Open or partial | Hardest missing result |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | 18 | 18 | 6 | 5 | 0 | 0 | 7 | Ambient-extension independence |
| 2 | 16 | 34 | 2 | 6 | 1 | 2 | 5 | Boundary fibre theorem |
| 3 | 7 | 41 | 0 | 1 | 5 | 0 | 1 | Whitney example, an ancillary remark |
| 4 | 10 | 51 | 0 | 0 | 0 | 0 | 10 | Geometric homotopy lemma including noncompact target |
| 5 | 21 | 72 | 0 | 17 | 0 | 0 | 4 | Match endpoint sign with induced orientation |
| 6 | 20 | 92 | 0 | 1 | 0 | 0 | 19 | Degenerate isolated zeros with outward boundary |
| 7 | 19 | 111 | 0 | 1 | 0 | 0 | 18 | Relative framed realization |
| 8 | 30 | 141 | 1 | 2 | 0 | 0 | 27 | Well-defined intersection and stable group law |
| Appendix | 7 | 148 | 0 | 0 | 2 | 0 | 5 | Noncompact boundary classification |
| Total | 148 | | 9 | 33 | 8 | 2 | 96 | |

The evidenced statement share is **52/148 = 35.14%**. M alone receives 9/148 (6.08%), M with T receives 42/148 (28.38%), adding A yields 50/148 (33.78%) and adding B yields 52. These cumulative counts use one assigned witness per row, without searching for substitutes when excluding a repo. They measure neither importability nor percentage of effort saved. Zero full credits in §4 coexists with useful partial results in Degree/ModTwo. A closed target and supplied mod-two fundamental classes would materially change that evaluation.

**CORRECTION to the decision baseline.** The [Nov 11 crossed review](https://github.com/derekblair/formalize-everything/issues/70#issuecomment-6797318099) passed the v4 desk dossier (SHA-256 `3b0e5db1e645ef8df0c9bd317dd3ee706b75fb3cc055be7062732f205288d38b`), reporting 59/125, 51/125 and 22/125 in its three regimes. That denominator and its IDs are historical. This ledger independently splits e.g. P13–17 into fourteen rows, treats the Appendix by cases and requires explicit bridges for ambient and framed statements. Do not infer a decrease in prior art from the different ratios. The review did not award slot eight and does not certify this refresh.

## Five candidates for future pins

These are the strongest **relevant forms verified here** along the indicated axis. There is no single order comparing stronger regularity, broader spaces and more explicit geometric conclusions. Short verbatim excerpts identify the comparison statements. The Milnor targets below are mathematical paraphrases. Keep the extra hypotheses and conclusions separate when drafting any later manifest.

### 1. Sard · §§2–3, pp. 10–11, 16–19

Milnor takes smooth f on open U ⊂ ℝᵈ into ℝᵖ. The p-dimensional measure of the image of points where rank df < p is zero. Brown gives density on manifolds. The difficulty is the loss of derivatives on successive critical strata.

Arthur Sard, [“The measure of the critical values of differentiable maps”](https://webusers.imj-prg.fr/~vincent.humiliere/4M022-2017/Cours-Viterbo-Geodiff-2013.pdf#page=28), *Bull. Amer. Math. Soc.* 48 (1942), 883–890, p. 883, gives “without further hypothesis on q” for d ≤ p under the paper's positive differentiability convention, and requires q ≥ d−p+1 for d > p. For d < p note the paper's stronger d-dimensional conclusion. Pin smooth p-nullity, including empty critical set for p = 0. Keep the sharper finite-order claim as a separate specialization check against T Sard/Basic 228. A's proof follows the three strata, unlike a citation to the final nullity statement alone.

### 2. Brouwer degree · §5 Theorems A and B, pp. 27–29

For smooth f from closed oriented Mᵐ to connected oriented boundaryless Nᵐ, the integer sum of +1 for orientation-preserving and −1 for reversing differentials over a regular y is independent of y and unchanged under smooth homotopy. Allow empty fibres, disconnected source and noncompact target. The hard comparison is between this signed sum and a global invariant.

Victor Guillemin, [MIT 18.952, *Forms on Manifolds*](https://math.mit.edu/classes/18.952/2016SP/docs/chapter4.pdf#page=65), spring 2016 course notes, Theorem 4.7.9, p. 206, “the degrees of these maps are the same.” The theorem allows noncompact source with proper maps and proper smooth homotopy. Compact M makes the cylinder compact. T Global 156 and 173 handle proper maps, 276 imposes compact source. T Degree/Continuous 152,187 additionally handles continuous homotopy. Require agreement at every regular value, including sign reversal and the empty sum, before accepting any integral or homological definition.

### 3. Poincaré–Hopf · §6, pp. 35–41

Milnor takes a compact smooth manifold, a smooth tangent field with isolated zeros, strictly outward along the boundary if present. The local sphere degrees sum to the Euler number. This includes degenerate zeros. The closed nondegenerate tube argument is proved separately, and the remaining steps are sketched. The burden is to preserve local degree under perturbation and extension.

Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Topology*](https://people.math.ethz.ch/~salamon/PREPRINTS/difftop.pdf#page=83), 30 July 2025 version, Theorem 2.3.1, p. 73, “Assume that X has only isolated zeros.” Same boundary scope with explicit alternating de Rham dimensions. T's C¹ closed result weakens differentiability but strengthens the zero hypothesis. Demand separate comparisons of Euler conventions and of local degree with sign. A zero-free outward field must force Euler number zero.

### 4. Pontryagin–Thom · §7 Theorems A–C, pp. 42–50

For closed Mᵐ and smooth maps to Sᵖ, a regular fibre framed by the inverse normal derivative on a positive basis determines a class independent of value and basis. Two maps are smoothly homotopic exactly when these fibres are framed cobordant within M. Every compact framed codimension-p submanifold occurs as such a fibre. Milnor also describes the boundary-relative extension on p. 50. The difficult direction needs a construction relative to both ends.

Daniel S. Freed, [*Bordism: Old and New*](https://abel.math.harvard.edu/~dafr/bordism.pdf), University of Texas at Austin lectures, Fall 2012, Theorem 3.9 and (3.10), p. 27, “The forward map is the inverse image of a regular value”. The correspondence identifies [M,Sᑫ] with normally framed bordism classes in M, n = m−q. The set-level inverse does not by itself specify equality of the chosen frame at a particular fibre. Retain 7.12 literally at the representative level. Require smoothness across the collapsed exterior, the empty representative, fixed end collars, and transport from normal quotients to orthogonal complements. Do not substitute the stable sphere theorem.

### 5. Hopf · §7, pp. 50–51

For connected closed oriented Mᵐ, m positive, smooth maps to Sᵐ are smoothly homotopic iff they have equal integer degree. For connected closed nonorientable M the criterion is equality of degree modulo two. Sufficiency requires cancelling points with compatible frames, including orientation-changing transport in the second case.

Ralph L. Cohen, [*Bundles, Manifolds, and Homotopy*](https://math.stanford.edu/~ralph/bookR4.pdf#page=114), Chapter 4, Theorem 4.24 and following remark, p. 102, “Let X be any n-dimensional CW complex.” Hopf–Whitney classifies maps to an (n−1)-connected Y by Hⁿ(X,πₙY) via pullback, taking n ≥ 2 here. This broadens both source and target. It leaves identification with smooth signed counts as a comparison problem. Joshua Bosshardt, [*The Hopf Degree Theorem*](https://math.uchicago.edu/~may/VIGRE/VIGRE2011/REUPapers/Bosshardt.pdf#page=19), Chicago VIGRE 2011, Theorem 4.16, p. 19, gives the oriented smooth criterion and concludes “Hence the degree map is bijective.” Pin the two equivalences separately, test the circle via T Degree/Circle 537 and preserve the smooth endpoint requirement.

## Execution decision

The ranking below is an execution proposal conditional on selection. Difficulty is an engineering judgment on a 1–5 scale, with 5 indicating a substantial new theory or comparison. Separate §2 definitions from the applications that consume §3 and the Appendix.

| Rank | Work | Difficulty | First acceptance check |
|---:|---|---:|---|
| 1 | §1 and §2 definitions | 4 | Identify ambient derivatives with chart derivatives, including the face model. |
| 2 | §3 | 2 | Check null-set conventions and expose the three private proof steps if route fidelity is required. |
| 3 | Appendix | 3 | Establish endpoint parity early, then finish maximal arcs including the ray. |
| 4 | §2 results | 4 | Prove 2.11 with exact boundary equality and use it for no retraction. |
| 5 | §4 | 4 | Pair fibres along a cylinder, then move values inside a supported chart. |
| 6 | §5 | 3 | Compare induced signs and recover antipodal degree on S¹ and S². |
| 7 | §8 P1–12 | 4 | Obtain a uniform metric tube and relative smoothing. Pull P8–11 forward as needed in §1. |
| 8 | §7 | 5 | Attempt 7.10–12 on one explicit framed tube first, then the relative cylinder and Hopf. |
| 9 | §6 | 5 | Bridge sphere index and determinant, extend through the tube, then treat degenerate zeros and boundary. |
| 10 | §8 P13–17 | 5 | Fix linking signs with H(π) = 1 before proving the stable group law. |

**Three execution risks**

1. **Toolchain drift.** Four source heads, three Lean versions, none the programme pin. Freeze a compatible dependency selection and check transitive trust before budgeting direct imports.
2. **Changing models.** Abstract tangent spaces, actual subspaces, quotient normals and induced orientations must commute with restriction and products. A sign error first visible in P15 can originate in §5.
3. **Relative constructions.** Smooth gluing and exact differential control are stronger than continuous homotopy. Require the cylinder version before relying on a collapse result for cancellation.

**Three reasons to defer selection**

1. The chapter with the most direct mathematical reuse, §5, already has 17 of 21 identified matches. A largely expository integration effort offers limited new theorem coverage there.
2. The novelty is concentrated in the highest-risk chapters. §§6–8 account for 64 of the 96 open or partial rows. Count-based scheduling would underprice the book.
3. The [prior review](https://github.com/derekblair/formalize-everything/issues/70#issuecomment-6797318099) leaves dependency regime and cross-candidate choice to the coordinator. The December baseline is [FE main at c6886675](https://github.com/derekblair/formalize-everything/tree/c688667514126925015b289000f7725ceaeb5a64), including the [Walters hold](../walters-ergodic-theory/DOSSIER.md). A hold elsewhere does not settle this comparison.

**Recommendation.** Do not select Milnor next. Reconsider when the coordinator can cost a 4.34.1-compatible dependency set and compare the relative framed construction against other candidates. The best reason to take this book would be a deliberate investment in embedded framed cobordism, smooth degree comparisons and local index theory. The present evidence supports neither an inexpensive assembly project nor an ordinal slot. This research authorizes no proof work. A separate frozen manifest and coordinator-appointed crossed review remain necessary.

DOSSIER COMPLETE
