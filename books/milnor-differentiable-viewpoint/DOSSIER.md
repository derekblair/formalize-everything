# J. W. Milnor · Topology from the Differentiable Viewpoint

[FE #70](https://github.com/derekblair/formalize-everything/issues/70) · Research refresh · 14 December 2026 UTC

**Hold Milnor.** The signed degree calculation has become a particularly strong reuse candidate. The missing comparison is at the next level. Given a homotopy of sphere maps, can we construct a compact embedded cobordism with the *specified differential frames* at both ends, and conversely? A continuous collapse map alone answers neither question.

## Source audit

Default heads sampled 14 December. Each key below fixes the repository, commit, UTC committer date and base directory. File stems in the audit and ledger take the suffix `.lean`. Versions come from the root `lean-toolchain`.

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

* **Degree/Basic** defines `degreeAtRegularValue` by a signed finite-support sum. **Degree/Global** 156, 276 proves `degreeAtRegularValue_eq_of_isRegularValue` for proper smooth maps and `degree_eq_of_homotopy` for compact source with a smooth cylinder homotopy. The setting is equal-dimensional oriented boundaryless Hausdorff smooth manifolds, connected σ-compact target. Its `degree_eq_degreeAtRegularValue` joins those two conclusions. The proof uses integration. **Degree/Cobordism** gives `degreeAtRegularValue_boundaryOrientation_comp_subtypeVal_eq_zero`.
* **CORRECTION** to any inference from Basic alone. In `TauCeti/AlgebraicTopology/Singular/LocalHomology/Degree` the homological theory has its own `degree_eq_of_homotopy` and `degree_comp`. **Degree/Homological** now includes `degree_toHomologicalOrientation_eq_degree` and `singularHomologyMap_intFundamentalClass_eq_degreeAtRegularValue_smul`. **Degree/ModTwo** 109 gives `IsRegularValue.natCast_ncard_preimage_eq` with fundamental classes supplied in characteristic two. Keep those inputs visible.
* **Boundary/SignedCount** 82,119 gives `finsum_signBasis_orientationAt_boundaryOrientation_eq_zero` and equal cardinalities of the two signs. **TauCeti/Geometry/Diffeomorphism/Diffeotopy/Homogeneity** 135 gives `exists_diffeotopy_final_apply_eq` with compact support on a preconnected manifold, regularity m ≥ 1 and m+1 ≤ n. The directory is outside Manifold.
* **PontryaginThom/Basic** proves `continuous_pontryaginThomCollapse` for a supplied tube with compact core and Hausdorff ambient space. Its `pontryaginThomSphereMap` uses the one-point compactification model. **Existence** in that directory gives `exists_isFramedTube_isLocalDiffeomorph` and `exists_pontryaginThomCollapse`. **NormalFraming** 419 strengthens the tube result via `exists_isFramedTube_tubeNormalMap_eq` with a global smooth linear normal trivialization and smooth inverse. **Independence** proves `IsFramedTube.pontryaginThomSphereMap_homotopicRel` under transition data. This is substantial control over choices for a fixed embedding. It does not identify the quotient by arbitrary embedded framed bordisms.
* **VectorField/PoincareHopf** 81, `finsum_zeroSign_eq_eulerChar`, handles C¹ fields on compact boundaryless manifolds, even disconnected or nonorientable, with all zeros nondegenerate. Dropping nondegeneracy and allowing outward boundary conditions are separate obligations.
* **CORRECTION.** GitHub contents at T returned HTTP 404 for `TauCetiRoadmap/DifferentialGeometry`. The root listing has no TauCetiRoadmap. Actual proofs include **DifferentialForm/Integration/Stokes** 42 `integralTopForm_mextDeriv` (boundary integral), **SmoothSingular/DeRham/Theorem** 111,139 (degree zero and contraction) and **SmoothSingular/DeRham/Equiv** 168 `bijective_deRhamHom` (all degrees).

### M and B · Scope controls

M's complete recursive tree yielded exactly 80 Lean files below the stated base. Reading those files and searching declaration names for Sard, regular value, degree and classification did not locate the four target developments there. The tree elsewhere has Pontryagin duality, a different subject. Useful starting points include IsManifold/Basic 777,1034 (`IsManifold`, `TangentSpace`), ContMDiff/Defs 216 (`ContMDiff`), MFDeriv/Defs 352 (`mfderiv`), LocalDiffeomorph 180 (`localInverse`) and Instances/Sphere 252 (`stereographic`). The ambient-extension convention in §1 still needs a comparison with charts.

B's Ball 118,135 gives `exists_fixedPoint_closedBall_zero_one` and `exists_fixedPoint_closedBall`. SmoothFixedPoint 101 uses the ray construction, SmoothRetraction 120 proves `no_contDiffAt_retraction`, and Ball 65 supplies approximation. As the [v4 correction](https://github.com/derekblair/formalize-everything/issues/70#issuecomment-6796443486) explains, this is the later Jacobian-integral and convolution route, distinct from the 1965 parity argument.
