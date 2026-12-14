# Elliott H. Lieb and Michael Loss · Analysis

[FE #71 and review history](https://github.com/derekblair/formalize-everything/issues/71) · 2nd edition, AMS GSM 14 (2001) · Research refresh, 14 December 2026 UTC

**Hold the whole book.** The best reason to revisit it is the link between three-function rearrangement and sharp HLS. Several proposed first proofs would duplicate existing Lean results. In particular TauCeti already has radial rearrangement, general nonsharp HLS, power splitting for every positive exponent, and a sharp gradient inequality with attainment. The screen rank is a research priority only.

## Source audit

Default heads sampled 14 December. Each key fixes a GitHub tree. Dates are UTC in 2026. Paths are relative to the indicated base, with suffix `.lean` unless specified. This is a comparison of statements and source proofs. No builds, dependency closure or transitive axiom checks were performed.

| Key | Source and commit | Date | Base | Lean |
|---|---|---|---|---|
| M | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4/tree/d13cbaa0e93b11069dfc3646e04aa9e004ab2e54) | 12-14 | Mathlib | 4.37.0-rc2 |
| T | [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti/tree/12b68760e4bb6a1b77c50bfda4370eb41e9e4dc6) | 12-14 | TauCeti | 4.37.0-rc2 |
| A | [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean/tree/5d2bbea27beea4c52237341f01ad734ae807f723) | 12-14 | MathlibExt | 4.36.0 |
| F | [prove2me/formalpedia](https://github.com/prove2me/formalpedia/tree/eee3e402d49b55c0598ee76165c35d003f093b42) | 12-14 | envs/0df444a | per environment |
| I | [isabelle-prover/mirror-afp-devel](https://github.com/isabelle-prover/mirror-afp-devel/tree/b839bf451c63c6d7645c9f2d514b2ad88934a2fd) | 12-10 | thys | Isabelle |
| L | [scottnarmstrong/LiebThirring](https://github.com/scottnarmstrong/LiebThirring/tree/8bf4656f07f5aaa227b0b850d77b16976915bbd4) | 10-07 | LiebThirring | 4.35.0-rc2 |
| C | [fpvandoorn/carleson](https://github.com/fpvandoorn/carleson/tree/3778cdb71233370b1f651dbb138ce27e058be476) | 12-09 | Carleson/ToMathlib | 4.36.0-rc1 |

### Upstream Mathlib and the September baseline

Rechecked [M₀, September 24](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) separately from M.

* **GNS was present.** The last change up to M₀ was [September 11](https://github.com/leanprover-community/mathlib4/commit/8319c83af32e262ad477c8a896a0859cdd061b16). In `Analysis/FunctionalSpaces/SobolevInequality`, the family `eLpNorm_le_eLpNorm_fderiv` with suffixes `_one`, `_of_eq_inner`, `_of_eq`, `_of_le`, and empty suffix occurs at M₀ 439/466/601/660/714 and M 450/477/612/669/723. For compactly supported C¹ maps with finite-dimensional target, the equality-of-exponents case gives control at 1/q = 1/p − 1/n by a constructed constant times the derivative norm. The last theorem takes bounded support and 1 ≤ p < n and bounds the same exponent p. Neither certifies optimality.
* **Timing confirmed.** M₀'s complete tree lacks `Analysis/Distribution/SchwartzSpace/CompactSupport`. [October 28 addition](https://github.com/leanprover-community/mathlib4/commit/b2115b96757894e56b53fd0f94bd63acd64d8025), [December 14 generalization](https://github.com/leanprover-community/mathlib4/commit/de120c126ebd0647846dcfe25411de2f34e61216). M 130 `dense_hasCompactSupport` gives density in Schwartz space for finite-dimensional domain. Passing to an arbitrary open-set weak Sobolev norm is a separate step.
* **Hanner moved.** M₀ `Analysis/Convex/Uniform` 27 (SHA256 `aa7c5bdf067bb1134df713f1e3a97e0b579f8bcb5bf27ce42239b3d6f5cd6b20`) lists the inequality as future work. At M that module is deprecated and the TODO is in `Analysis/Convex/Uniform/Space` 27. In both GitHub source archives the sole hit in Mathlib Lean text for case-insensitive standalone Lieb, BrezisLieb, Hanner, Riesz followed by rearrang on a line, schwarzRearrang, symmetric decreasing, Meyers.Serrin, Rellich.Kond or Hardy.Littlewood.Sobolev was this TODO. This supports a naming gap only. M `Algebra/Order/Rearrangement` 74 `MonovaryOn.sum_smul_comp_perm_le_sum_smul` compares finite sums under permutation.
* **The foundations are substantial.** M `MeasureTheory/Integral/Bochner/Basic` 238,968 gives additivity for integrable functions and `MemLp.eLpNorm_eq_integral_rpow_norm` for finite nonzero exponent. `MeasureTheory/Function/LpSeminorm/Basic` 1212 detects a.e. zero at nonzero exponent. `MeasureTheory/Integral/Layercake` 447,520 gives weak and strict superlevel formulas. `Analysis/Fourier/LpSpace` 52,91,101 gives the complex L² isometry, norm equality and Schwartz compatibility. `Analysis/Distribution/AEEqOfIntegralContDiff` 199 recovers a.e. equality by smooth testing. `Analysis/Distribution/Sobolev` 159,223,320,343 treats Bessel potentials of tempered distributions, including an L² Fourier characterization and losses of one and two orders for derivative and Laplacian. Identifying these with local weak derivatives and homogeneous energy spaces requires comparison theorems.

### TauCeti changes the screen

| T file and line | Checked statement | Consequence |
|---|---|---|
| MeasureTheory/Function/SchwarzRearrangement 154,163,603,648,788 | Antitone radial profile, `schwarzRearrangement`, preservation of eLpNorm, `lintegral_mul_le_lintegral_schwarzRearrangement_mul` and contraction in eLpNorm of pointwise edist | Genuine f* and two-factor comparison. A kernel evaluated at x−y introduces a third function. |
| MeasureTheory/Integral/RieszPotential/Basic 897 | `exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le` on finite-dimensional real normed space with additive Haar measure, α > 0, p > 1, 1/q = 1/p − α/n, q′ conjugate to q. For a.e. measurable nonnegative extended inputs a,b the double integral of a(x)‖x−y‖^(α−n)b(y) is bounded by C‖a‖q′‖b‖p with C in ℝ≥0 | Finite general HLS bound. C is existential. |
| MeasureTheory/Integral/BrezisLieb 114,164 | `tendsto_integral_abs_norm_rpow_sub_sub` and `tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow` for normed additive commutative groups, p > 0, uniform finite eLpNorm bound and a.e. convergence | Even the absolute defect tends to zero in integral. Lines 120–124 derive measurability via MemLp. |
| Analysis/Sobolev/Wkp/MeyersSerrin 303,317 | `exists_contDiffOn_approximation`, `dense_contDiffOn_representatives` in Wᵏᵖ for finite p | Smooth on the open set, without a zero boundary condition. |
| Analysis/Sobolev/LipschitzDomain/RellichKondrachov 236 | `W1p.exists_isCompactOperator_of_isLipschitzDomain` on bounded Lipschitz U, finite q ≥ 1, 1/p < 1/q + 1/n, into Lq with a.e. value identification | Strong compact embedding. In sibling `LipschitzDomain/Wkp/RellichKondrachov` 87,105, lower order projection is compact for j < k at fixed p and a bounded sequence has a converging lower-order subsequence. |
| Analysis/PDE/Yamabe/SharpSobolev 274,290,330 | `sphereYamabeConstant_mul_rpow_sobolevEmbeddingL_le_conformalCoefficient_mul_integral`, `isLeast_image_conformalCoefficient_mul_norm_sq_div`, `isGLB_image_conformalCoefficient_mul_integral_div` | n > 2, real homogeneous D¹˒² completion, bubble attains the sharp quotient, smooth compact tests have the same infimum. These statements do not classify every minimizer. |
| Analysis/BoundedVariation/Sobolev/Sharp 355 | `eLpNorm_eq_inv_mul_totalVariationOn_iff_exists_ae_eq_smul_indicator` | Separate BV endpoint equality result. No fractional §8.4 credit. |
| Analysis/PDE/Harnack/Basic 110 | `IsCompact.harnack_inequality` compares any two values on a compact subset of a connected open set by one constant for all nonnegative harmonic functions | Direct §9.5 candidate. |
