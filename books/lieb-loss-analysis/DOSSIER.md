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
| MeasureTheory/Function/SchwarzRearrangement 154,163,373,603,648,788 | Antitone radial profile, `schwarzRearrangement`, equal superlevel measures, preservation of eLpNorm, `lintegral_mul_le_lintegral_schwarzRearrangement_mul` and contraction in eLpNorm of pointwise edist | Genuine f* and two-factor comparison. A kernel evaluated at x−y introduces a third function. |
| MeasureTheory/Integral/RieszPotential/Basic 897 | `exists_lintegral_lintegral_mul_enorm_sub_rpow_mul_le` on finite-dimensional real normed space with additive Haar measure, α > 0, p > 1, 1/q = 1/p − α/n, q′ conjugate to q. For a.e. measurable nonnegative extended inputs a,b the double integral of a(x)‖x−y‖^(α−n)b(y) is bounded by C‖a‖q′‖b‖p with C in ℝ≥0 | Finite general HLS bound. C is existential. |
| MeasureTheory/Integral/BrezisLieb 114,164 | `tendsto_integral_abs_norm_rpow_sub_sub` and `tendsto_integral_norm_rpow_sub_integral_norm_sub_rpow` for normed additive commutative groups, p > 0, uniform finite eLpNorm bound and a.e. convergence | Even the absolute defect tends to zero in integral. Lines 120–124 derive measurability via MemLp. |
| Analysis/Sobolev/Wkp/MeyersSerrin 303,317 | `exists_contDiffOn_approximation`, `dense_contDiffOn_representatives` in Wᵏᵖ for finite p | Smooth on the open set, without a zero boundary condition. |
| Analysis/Sobolev/LipschitzDomain/RellichKondrachov 236 | `W1p.exists_isCompactOperator_of_isLipschitzDomain` on bounded Lipschitz U, finite q ≥ 1, 1/p < 1/q + 1/n, into Lq with a.e. value identification | Strong compact embedding. In sibling `LipschitzDomain/Wkp/RellichKondrachov` 87,105, lower order projection is compact for j < k at fixed p and a bounded sequence has a converging lower-order subsequence. |
| Analysis/PDE/Yamabe/SharpSobolev 274,290,330 | `sphereYamabeConstant_mul_rpow_sobolevEmbeddingL_le_conformalCoefficient_mul_integral`, `isLeast_image_conformalCoefficient_mul_norm_sq_div`, `isGLB_image_conformalCoefficient_mul_integral_div` | n > 2, real homogeneous D¹˒² completion, bubble attains the sharp quotient, smooth compact tests have the same infimum. These statements do not classify every minimizer. |
| Analysis/BoundedVariation/Sobolev/Sharp 355 | `eLpNorm_eq_inv_mul_totalVariationOn_iff_exists_ae_eq_smul_indicator` | Separate BV endpoint equality result. No fractional §8.4 credit. |
| Analysis/PDE/Harnack/Basic 110 | `IsCompact.harnack_inequality` compares any two values on a compact subset of a connected open set by one constant for all nonnegative harmonic functions | Direct §9.5 candidate. |

Three more T results explicitly cite the book. They illustrate why an attribution still requires a domain check.

* §1.14, `MeasureTheory/Integral/Lebesgue/Basic` 190,227. `setLIntegral_le_of_measure_le` compares a finite threshold set I with any s of at least its mass when f ≤ c inside I and f ≥ c outside a.e. Equality is treated separately. A fractional occupation on a level set still requires work.
* §7.17, `MeasureTheory/Function/SchwarzRearrangement/PolyaSzego` 516. `integral_norm_fderiv_toReal_schwarzRearrangement_norm_rpow_le` controls gradient p-energy after rearranging the absolute value of a real Lipschitz function with integrable gradient power, p ≥ 1. `Analysis/Sobolev/W1p/PolyaSzego` 558 gives a weak-gradient bound at p = 1. Neither statement concerns the massive relativistic multiplier.
* §9.7, `Analysis/PDE/FundamentalSolution/Euclidean/BallPotential` 206. `setIntegral_ball_newtonianKernel_sub_of_le_norm_sub` gives the potential of a uniform ball at distance ≥ radius as ball volume times the central kernel. Extension to general radial charges requires another argument.

### Other libraries and registries

* **A** `Analysis/FunctionalAnalysis/RieszThorin` 1168–1188 interpolates bounds between finite counting spaces. `Analysis/Normed/Lp/RellichKondrachov` 272,278 proves compactness and subsequence extraction for a weighted ball in sequence ℓ². `Analysis/Convex/HannerPolytope` 99 proves the cube is a Hanner polytope. None supplies the three-function integral, the general domain embedding or the Lp norm inequality.
* **F** [Solutions/hex_90/hex_bf/Sol_RellichKondrachov_Analysis_FunctionalSpaces_Sobolev_Euclidean_isCompactOperator_h1OnToL2.lean](https://github.com/prove2me/formalpedia/blob/eee3e402d49b55c0598ee76165c35d003f093b42/envs/0df444a/Solutions/hex_90/hex_bf/Sol_RellichKondrachov_Analysis_FunctionalSpaces_Sobolev_Euclidean_isCompactOperator_h1OnToL2.lean#L40) 40. Accepted solution for compact measurable K in finite-dimensional real inner product space, compactness of h1OnToL2 via extension by zero. Imported theorem dependencies need validation. This does not assert arbitrary intrinsic W¹ᵖ compactness.
* **C** `Rearrangement` 30,138,725,1097. The distribution inverse on the extended half-line preserves the distribution and positive moments. `lintegral_rearrangement_add_rearrangement_le_add_lintegral` proves subadditivity after integration up to t under σ-finiteness. The eight textual sorry occurrences fall inside block comments at 714–723, 749–770, 1071–1094, 1133–1152 and 1155–1159, checked with nesting. In contrast `RealInterpolation/LorentzInterpolation` 23,28,44 has active holes. The half-line and Euclidean radial constructions have different domains.
* **I** [Lp/Lp.thy](https://github.com/isabelle-prover/mirror-afp-devel/blob/b839bf451c63c6d7645c9f2d514b2ad88934a2fd/thys/Lp/Lp.thy#L1850) 160,276,1497,1850. Hölder controls integrability and product integral for finite conjugate exponents, Minkowski gives the triangle bound, Lp_complete gives completeness. Lp_Lq_duality recovers the real function norm by a supremum of integral pairings over the q-unit ball, 1/p + 1/q = 1, with σ-finiteness if p = ∞. Surjectivity onto the Banach dual would be an additional assertion.
* **L** `Variational/RellichLocal` 55 gives strong convergence after finite-measure restriction for bounded weakly convergent form-graph sequences. `ThomasFermi/RelaxedMinimizer` 21 `exists_unique_tfRelaxedMinimizer` gives a unique density under a mass **upper bound** ν for finite nuclei and positive kinetic parameter. The head has 18 Lean files under ThomasFermi. Distinguish unconstrained and exact-mass problems. `Theorems/KineticLiebThirring` 28 `kinetic_lieb_thirring` bounds the kinetic energy of a normalized antisymmetric three-dimensional N-particle state below by the Rumin constant times q^(−2/3) ∫ρ^(5/3), q ≥ 1 spin states. Strong §12.5 overlap, no automatic large-N asymptotic.
* **LeanPool provenance.** The [issue record](https://github.com/derekblair/formalize-everything/issues/71) excludes Thomas–Fermi from the historical import. GitHub repository search for LeanPool and commit search for 52652ae4b1 did not recover that tree. No present import credit. Independently checked [scottnarmstrong/CaffarelliKohnNirenberg](https://github.com/scottnarmstrong/CaffarelliKohnNirenberg/tree/c26903f8e38b7b5a4594c80892e51b0599e8fd82) (head Sep 29), `CKN/Foundation/Euclidean/HLS` 244 `rieszPotentialOne_hls_of_zero_or_good`. Measurable real data with finite 5/2 moment give a 5/2 → 15 order-one bound. `Parabolic/Basic` 33 under the same Foundation defines Vec3 as Fin 3 → ℝ (sup metric), `Euclidean/Hedberg` 46–49 uses dist⁻². HLS 32 defines an extended constant. Line 244 alone does not certify its finiteness.
* **[Palomar API](https://data.palomar-registry.org/api/v1/results?q=Lieb)** revision 2705, release `e0ebf5583009134352fd061f352a8799fc414dcd4597ad441546aa079739dc5d`, 2,750 results in 2,044 projects. All next cursors null. Hanner, Meyers, Hardy-Littlewood-Sobolev, Riesz potential and Schwarz symmetrization returned zero each. Rearrangement 7, Sobolev 12, Rellich 1, Brezis 1, Lieb 5, Lieb Loss 1, overlapping. Checked returned descriptions. The Brezis hit is a torus remainder constant. The two-name hit is a four-row permanent bound (entries/PALOMAR-2026-10-08-000007-v1.json). The adjacent 000006 stability record leads to L at exactly the commit above. Registry metadata cannot certify proofs.

**Search limits.** Recursive GitHub root trees for T, A and F truncated. To go beyond them I scanned the pinned T, A and I archives (69,922, 56,287 and 10,651 Lean or thy files respectively) line by line for Hanner, Brézis/Brezis–Lieb, Riesz within 25 characters of rearrang in either order, Hardy–Littlewood–Sobolev, schwarzRearrangement, symmetric decreasing, sharp Sobolev, Aubin–Talenti, Lieb near Loss, Meyers–Serrin, Rellich–Kond and bathtub principle, ignoring case and allowing separator variants. The AFP scan returned no matches. For F I enumerated all 256 nontruncated Solutions subtrees in the named environment (1,366,754 Lean paths). No solution name matched Hanner, BrezisLieb, HardyLittlewoodSobolev, SchwarzRearrangement, Riesz with rearrang, sharpSobolev, symmetricDecreasing or AubinTalenti with optional separators. F is a name screen plus the body check above. Unnamed equivalents remain possible.

Web searches combining Lieb and Loss, Analysis, textbook, Lean, Coq and Isabelle, plus rearrangement/HLS/Sobolev with Lean and GitHub, and GitHub repository searches for Lieb Loss Analysis and Hardy Littlewood Sobolev in Lean did not identify a whole-book development. This is bounded negative evidence. The earlier Heilmann–Lieb matching-polynomial lead in #71 is outside the inventory. **Partial** is defensible. The universal chapter negatives and the zero-external-work claim fail on T and L alone. No full three-function Riesz or sharp symmetric HLS with rigidity was identified. The evidence gives no direction of correction to the screen's 50% Mathlib estimate.


## Inventory and Mathlib readiness

The [university library front matter](https://unina2.on-line.it/sebina/repository/catalogazione/documenti/Lieb%2C%20Loss%20-%20Analysis.%202.%20ed..pdf) gives the edition, ISBN 0-8218-2783-9 and contents ix–xv. Nine-page catalogue extract, SHA256 `a6b7ae12e9bdd73561a98e36457335e79a44355fbe2a9e5e63cab39dab50757b`. I matched the numbered headings in order, including the spaced digits in the PDF text. The [authors’ November 2016 errata](https://loss.math.gatech.edu/other/2ndedition/errata161118.pdf) supersede affected printings. Both accessed December 14. No full textbook or exercise corpus used.

**Counting rule.** Each numbered section gets one planning node except the nine introductions and §4.7, which proves the sharp part already counted in §4.3. Include definition packages. Split distinct outputs shown with a spaced slash below, including the unnumbered heat kernel topic grouped with §7.9. Do not count proof steps, examples or exercises. The section numbers are sourced. The proposed statements, granularity and readiness judgments are my reconstruction from those headings and the sources above. Only a copy of the specified printing can settle exact quantifiers and additional internal lemmas.

| Chapter | Sections | After exclusions | Split nodes | Upstream readiness and remaining work |
|---|---:|---:|---:|---|
| 1 | 19 | 18 | 24 | Strong. M Bochner and Layercake give the integral interface. Compare the occupation version of 1.14 with T's set theorem. |
| 2 | 21 | 21 | 26 | Strong for norms via M LpSeminorm. Separate the dual representation and Hanner from norm estimates. |
| 3 | 9 | 8 | 10 | Partial. M layer cake supplies superlevels. Use T 373 for equimeasurability, 648 and 788 for 3.4–5. The three-input comparison remains the boundary. |
| 4 | 8 | 6 | 10 | Limited. M integration handles positive kernels. T 897 supplies boundedness. A finite matrix interpolation theorem cannot supply the best constant. |
| 5 | 10 | 10 | 10 | Strong for L². M Analysis/Fourier/Convolution 176 proves fourier_convolution for Schwartz inputs. The singular kernel and sharp Lp constant need separate analysis. |
| 6 | 24 | 23 | 27 | Partial. M smooth testing addresses 6.5. Analysis/Calculus/ContDiff/Convolution 423 transfers smoothness from a compactly supported factor against locally integrable data. Compare local density with T's global Wᵏᵖ norm result. |
| 7 | 22 | 21 | 24 | Partial. M Fourier and Bessel APIs cover whole-space spectral operations. Weak, homogeneous and magnetic domains must be related before transporting energy inequalities. |
| 8 | 18 | 17 | 22 | Partial. M GNS supplies an estimate. T gives sharp p = 2, smooth density and compactness in specified domains. Check the boundary class and the fractional constant. |
| 9 | 11 | 10 | 13 | Partial. M Analysis/Complex/Harmonic/MeanValue 70 gives HarmonicOnNhd.circleAverage_eq in the plane. T gives Harnack and ball potentials. Coulomb positivity requires a separate kernel argument. |
| 10 | 3 | 2 | 3 | Limited. The M convolution theorem above assumes a smooth compact factor. Localize around the singularity and estimate the differentiated kernel before applying it away from the pole. |
| 11 | 17 | 16 | 17 | Limited. M Analysis/InnerProductSpace/Rayleigh 300 gives an eigenvector from a nonzero constrained minimizer of a self-adjoint continuous operator. Attainment and unbounded forms are extra. Compare L's relaxed problem. |
| 12 | 12 | 12 | 13 | Limited. M Rayleigh 330,349 identifies extremal eigenvalues in finite dimension. L supplies a many-body estimate. Coherent states and the corrected large-N limit remain separate. |
| **1–8** | **131** | **124** | **153** | Subtotal |
| **1–12** | **174** | **164** | **199** | Total |

Thus 35 extra outputs account for the move from 164 to 199. The screen would need another 47 nodes through Chapter 8 and 14 thereafter to reach 200 and 260 respectively. Those splits are possible but unverified. No denominator here measures declaration coverage. For example, a single equality classification could outweigh every routine norm identity in a chapter.

### Section ledger

Numbers are local to the chapter. Separate outputs on a line share its source section. The proof in §4.7 and introductions have zero weight.

#### 1 · Measure and integration

- 1.1 Introduction
- 1.2 Measure axioms / measurable sets
- 1.3 Monotone classes generate the σ-algebra
- 1.4 Uniqueness from generating data
- 1.5 Measurability / nonnegative integration / signed integration
- 1.6 Monotone convergence
- 1.7 Fatou lower bound
- 1.8 Dominated convergence
- 1.9 Identify the missing Fatou term under boundedness
- 1.10 Product measure construction
- 1.11 Swap factors / reassociate products
- 1.12 Exchange iterated integrals
- 1.13 Recover integral from level measures
- 1.14 Threshold occupation minimizes cost / uniqueness under extra conditions
- 1.15 Restrict outer measure to measurable sets
- 1.16 Uniform convergence off a small set
- 1.17 Simple functions / restricted simple class
- 1.18 Approximate by the restricted class
- 1.19 Smooth approximation

#### 2 · Lp spaces

- 2.1 Lp classes / norm
- 2.2 Jensen bound
- 2.3 Hölder product bound
- 2.4 Minkowski triangle inequality
- 2.5 Hanner lower range / upper range
- 2.6 Differentiate the norm
- 2.7 Completeness
- 2.8 Nearest point in a convex set
- 2.9 Bounded functionals / weak convergence
- 2.10 Separation by linear functionals
- 2.11 Weak lower semicontinuity of norm
- 2.12 Pointwise bounded family has bounded norms
- 2.13 Strong approximation by convex combinations
- 2.14 Represent dual elements / identify dual norm
- 2.15 Define convolution
- 2.16 Smooth approximation in norm
- 2.17 Separability on Euclidean space
- 2.18 Extract weak subsequences in reflexive range
- 2.19 Compactly supported smooth approximation
- 2.20 Continuity of dual-exponent convolution
- 2.21 Hilbert structure / representation by inner products

#### 3 · Rearrangement

- 3.1 Introduction
- 3.2 Finite positive superlevels
- 3.3 Centered sets / radial functions / preserve distribution
- 3.4 Two-factor product bound
- 3.5 Contraction under rearrangement
- 3.6 Three-factor comparison on the line
- 3.7 Three-factor comparison in Euclidean space
- 3.8 General rearrangement comparison
- 3.9 Rigidity in the strict case

#### 4 · Integral inequalities

- 4.1 Introduction
- 4.2 Young convolution bound / optimal constant
- 4.3 HLS boundedness / sharp diagonal constant / equality family
- 4.4 Stereographic map / change of variables
- 4.5 HLS invariance
- 4.6 Competing symmetries argument
- 4.7 Proof of the sharp case in §4.3
- 4.8 Conformal action on optimizers

#### 5 · Fourier analysis

- 5.1 L¹ transform
- 5.2 Transform a Gaussian
- 5.3 Plancherel identity
- 5.4 L² extension
- 5.5 Invert the transform
- 5.6 Lp transform in the interpolation range
- 5.7 Sharp Hausdorff–Young bound
- 5.8 Convolution becomes multiplication
- 5.9 Transform the power kernel
- 5.10 Extend the kernel identity to Lp data

#### 6 · Distributions

- 6.1 Introduction
- 6.2 Test functions
- 6.3 Distribution space / convergence
- 6.4 Locally integrable functions as distributions
- 6.5 Testing determines a function a.e.
- 6.6 Distributional derivative
- 6.7 Local weak Sobolev class / global class
- 6.8 Exchange distribution action and convolution
- 6.9 Distributional fundamental theorem
- 6.10 Identify classical derivatives
- 6.11 Zero gradient forces constancy on components
- 6.12 Smooth multiplication / regularization by convolution
- 6.13 Smooth approximation of distributions
- 6.14 Criterion for linear dependence
- 6.15 Smooth density in local Sobolev topology
- 6.16 Weak chain rule
- 6.17 Gradient of absolute value
- 6.18 Closure under min / closure under max
- 6.19 Gradient vanishes over null target sets
- 6.20 Green kernel yields a point source
- 6.21 Construct a Poisson solution
- 6.22 Represent positive distributions by measures
- 6.23 Yukawa kernel
- 6.24 Describe the first-order Sobolev dual

#### 7 · First and half derivatives

- 7.1 Introduction
- 7.2 H¹ on an open set
- 7.3 Completeness
- 7.4 Smooth multiplier rule
- 7.5 Compare with W¹˒²
- 7.6 Smooth density
- 7.7 Integration by parts on the whole space
- 7.8 Gradient energy convexity
- 7.9 Fourier characterization / heat kernel
- 7.10 Identify heat generator
- 7.11 H½ via Fourier weights
- 7.12 Massless integral representation / massive representation
- 7.13 Relativistic energy convexity
- 7.14 Test-function density in H½
- 7.15 Distributional action of kinetic multipliers
- 7.16 H½ multiplier rule
- 7.17 Rearrangement lowers gradient energy / fractional energy
- 7.18 Weak limit properties
- 7.19 Magnetic Sobolev framework
- 7.20 Magnetic H¹ definition
- 7.21 Diamagnetic bound
- 7.22 Test-function density with magnetic field

#### 8 · Sobolev inequalities

- 8.1 Introduction
- 8.2 Homogeneous first-order space / half-order space
- 8.3 Gradient bound / best constant / equality cases
- 8.4 Fractional momentum bound
- 8.5 Low-dimensional substitutes in dimension one / dimension two
- 8.6 Weak to strong locally
- 8.7 Extract a.e. converging subsequence
- 8.8 Higher-order domain embeddings
- 8.9 Compact subcritical embedding
- 8.10 Recover a nonzero weak limit by translations
- 8.11 Poincaré control
- 8.12 Poincaré–Sobolev control
- 8.13 Nash interpolation
- 8.14 Logarithmic Sobolev bound
- 8.15 Contraction semigroup framework
- 8.16 Nash implies smoothing / converse
- 8.17 Heat evolution estimates
- 8.18 Recover heat kernel via log Sobolev

#### 9 · Potential theory

- 9.1 Introduction
- 9.2 Harmonic / subharmonic / superharmonic classes
- 9.3 Mean and comparison properties
- 9.4 Strong maximum principle
- 9.5 Harnack comparison
- 9.6 Represent subharmonic functions by potentials
- 9.7 Radial charge formula / exterior comparison
- 9.8 Coulomb energy positivity
- 9.9 Modified mean value bound
- 9.10 Schrödinger wave function lower estimate
- 9.11 Yukawa uniqueness

#### 10 · Poisson regularity

- 10.1 Introduction
- 10.2 Continuity of potential / first derivative
- 10.3 Higher derivative regularity

#### 11 · Variational problems

- 11.1 Introduction
- 11.2 Schrödinger energy setup
- 11.3 Control potential by kinetic energy
- 11.4 Weak continuity of potential term
- 11.5 Attain ground energy
- 11.6 Higher eigenvalues / associated functions
- 11.7 Regularity of solutions
- 11.8 Ground state uniqueness up to normalization and phase
- 11.9 Uniqueness for positive solutions
- 11.10 Hydrogen specialization
- 11.11 Thomas–Fermi functional
- 11.12 Unconstrained minimizer exists
- 11.13 Euler equation for the density
- 11.14 Characterize minimizing density
- 11.15 Capacitor variational problem
- 11.16 Solve capacity minimization
- 11.17 Balls minimize capacity at fixed volume

#### 12 · Spectral estimates

- 12.1 Min–max characterizations
- 12.2 Generalized min–max
- 12.3 Domain eigenvalue sum bound
- 12.4 Schrödinger sum bound
- 12.5 Fermionic kinetic lower bound
- 12.6 Semiclassical approximation
- 12.7 Coherent states
- 12.8 Resolve identity
- 12.9 Represent nonrelativistic kinetic energy
- 12.10 Relativistic kinetic bounds
- 12.11 Domain large-N asymptotic
- 12.12 Schrödinger sum asymptotic / corrected upper bound

### Printing controls

Apply the [second-edition corrections](https://loss.math.gatech.edu/other/2ndedition/errata161118.pdf) against the actual printing before transcribing. The authors distinguish the first two printings from August 2014. The following changes affect the target or the proof route.

| Pages | Required check |
|---|---|
| 11, 26–28, 58 | Include ∅ and Ω in the generating class. Record σ-finiteness for the book's layer cake and bathtub proofs, finite infimum for uniqueness and σ-finiteness in the p = ∞ uniform boundedness argument. |
| 81, 112 | For composition in §3.3(v), impose lower semicontinuity, continuity at zero and Φ(0) = 0. The conformal classification remark needs n ≥ 3 and sufficient regularity. |
| 189–191 | Use §7.12(4) for the fractional form in §7.17 with decay. Adding L² would narrow the target. Recheck the separate strictness argument. |
| 202–205, 210, 218, 220 | Use radial distance in the bubble and check the corrected gamma factor on p. 205. Restrict one-dimensional uniform convergence to bounded sets. At p = 1 use the replacement compactness argument. Nash's factor is (1+n/2)^(1+2/n). |
| 250–251, 259, 281 | Restore the Newton normalization 1/((n−2) area(Sⁿ⁻¹)), restrict §9.7(2) to n ≥ 3, localize the regularity comparison to the indicated ball, and use §7.8's positivity convention in uniqueness. |
| 301, 306, 319, 326 | Normalize the min–max test vector, use n ≥ 3 in p. 306 (4), square the transform modulus in §12.9. Replace §12.12(4) and its proof using truncation of the negative potential and coherent states. Do not freeze the original upper bound. |
