# Progress — Humphreys, *Introduction to Lie Algebras and Representation Theory* (GTM 9, 1972)

- **Source text:** J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in Mathematics, vol. 9, Springer-Verlag, New York–Heidelberg–Berlin, 1972 (Third printing, revised, 1980; ISBN `0-387-90052-7`).
- **Ticket:** `derekblair/formalize-everything#69`.
- **Toolchain & dependency pins:**
  - `lean-toolchain`: `leanprover/lean4:v4.36.0-rc2` (book-local pin; `formalize-everything`'s `v4.34.1` default does not apply to `books/humphreys-lie-algebras/`).
  - `TauCetiProject/TauCeti`: `83769e442d55cda9d85b3927a93b286831c595ff`.
  - `leanprover-community/mathlib4`: `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` (exact `lake-manifest.json` lock of `TauCeti` @ `83769e44…`).

## Chapter-by-Chapter Status

| Chapter | Sections | Main-Text Headed Results (`done` / `held` / `open` / total) | Exercises (`done` / `held` / `open` / total) | Combined Blocks (`done` / `held` / `open` / total) | Modules | Status |
|---|---|---|---|---|---|---|
| Ch. I — Basic Concepts (pp. 1–14) | §§1–3 | 8 / 0 / 0 / 8 (14 / 14 lettered parts) | 29 / 5 / 0 / 34 | 37 / 5 / 0 / 42 (43 / 5 / 0 / 48 lettered items) | `Humphreys/Ch1/Definitions1.lean`, `Humphreys/Ch1/Exercises1.lean`, `Humphreys/Ch1/IdealsAndHomomorphisms2.lean`, `Humphreys/Ch1/SolvableNilpotent3.lean` | Formalized in `humphreys-ch1-neon` (PR #165); 5 fidelity holds in `QUEUE.md` |

## Chapter I — Basic Concepts (§§1–3, pp. 1–14)

- **Standing conventions in Chapter I:** Printed p. 1 declares *"In this chapter $\mathsf{F}$ denotes an arbitrary (commutative) field"* and *"In this book we shall be concerned almost exclusively with Lie algebras $L$ whose underlying vector space is finite dimensional over $\mathsf{F}$. This will always be assumed, unless otherwise stated."* Results that hold without finite-dimensionality are formalized without `[FiniteDimensional F L]`; results invoking finite-dimensionality (`Rad L`, Engel's Theorem 3.2, Theorem 3.3, Corollary 3.3, Exercises 3.6, 3.8, 3.9, 3.10) carry `[FiniteDimensional F L]` per p. 1.
- **Node counts (enumerated against `humphreys-uci.pdf`, 3rd printing revised 1980, PDF pp. 13–26 = printed pp. 1–14):**
  - **Main-text headed results:** **8 / 8 blocks** (**14 / 14 lettered parts**: `Prop. 2.2(a)–(c)`, `Prop. 3.1(a)–(c)`, `Prop. 3.2(a)–(c)`, `Thm. 3.2 (Engel)`, `Lem. 3.2`, `Thm. 3.3`, `Cor. 3.3`, `Lem. 3.3`) — all `done`, `0` held, `0` open.
  - **Exercises:** **34 total** (`12` in §1, `12` in §2, `10` in §3) — **29 `done`** literally, **5 `held`** as source-fidelity holds in `QUEUE.md` (`Ex. 1.8`, `Ex. 1.9`, `Ex. 1.10`, `Ex. 3.8`, `Ex. 3.9`, each backed by kernel-proved counterexample(s) and repaired theorem(s)), `0` open.
  - **Combined:** **37 `done` / 5 `held` / 0 `open`** out of **42** blocks (**43 `done` / 5 `held` / 0 `open`** out of **48** lettered items).

### §1 Definitions and First Examples (pp. 1–6)

#### §1 Main-Text Definitions, Constructions, and Prose Claims (`Humphreys/Ch1/Definitions1.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `D1.1a` Lie algebra `(L1)–(L3)`, `(L2) ↔ (L2')` | §1.1, p. 1 | `LieRing`, `LieAlgebra`, `HumphreysCh1.lie_skew_of_lie_self`, `HumphreysCh1.lie_self_of_lie_skew`, `HumphreysCh1.lie_skew_not_imp_lie_self_charTwo` | `done` | Reuses Mathlib `LieRing`/`LieAlgebra`; proves `(L1)+(L2) ⟹ (L2')`, converse under `(2 : F) ≠ 0`, and `char F = 2` counterexample. |
| `D1.1b` Isomorphism, subalgebra, `F · x` | §1.1, p. 1 | `LieEquiv`, `LieSubalgebra`, `HumphreysCh1.oneDimLieSubalgebra`, `HumphreysCh1.isLieAbelian_oneDimLieSubalgebra`, `HumphreysCh1.finrank_oneDimLieSubalgebra` | `done` | Reuses Mathlib `LieEquiv`/`LieSubalgebra`; proves `F · x` is a 1-dim abelian subalgebra for `x ≠ 0`. |
| `D1.2a` `gl(V)`, `gl(n, F)`, matrix unit bracket `(*)` | §1.2, p. 2 | `HumphreysCh1.finrank_gl`, `HumphreysCh1.matrix_unit_bracket` | `done` | Reuses `Module.End F V` / `Matrix (Fin n) (Fin n) F` via `HumphreysCh1.AssocLie` scoped instances (avoiding `Prod` diamond). |
| `D1.2b` Classical families `A_ℓ, C_ℓ, B_ℓ, D_ℓ` | §1.2, pp. 2–3 | `HumphreysCh1.slStdBasis`, `HumphreysCh1.finrank_sl_succ`, `HumphreysCh1.mem_sp_fromBlocks_iff`, `HumphreysCh1.spStdBasis`, `HumphreysCh1.finrank_sp`, `HumphreysCh1.humphreysSB`, `HumphreysCh1.humphreysTypeB`, `HumphreysCh1.mem_humphreysTypeB_fromBlocks_iff`, `HumphreysCh1.humphreysTypeBEquivMathlibTypeB`, `HumphreysCh1.finrank_humphreysTypeB`, `HumphreysCh1.finrank_humphreysTypeB_of_charTwo`, `HumphreysCh1.mem_typeD_fromBlocks_iff`, `HumphreysCh1.typeDStdBasis`, `HumphreysCh1.finrank_typeD`, `HumphreysCh1.typeD_eq_sp_of_charTwo`, `HumphreysCh1.finrank_typeD_of_charTwo` | `done` | **Named deltas:** (1) `B_ℓ` uses Humphreys's literal form `s_B = diag(1, J_D)` (`humphreysTypeB`) with explicit isomorphism `humphreysTypeBEquivMathlibTypeB` to Mathlib `typeB` (`JB`) for `(2 : F) ≠ 0`; (2) §1.2 prose claims `dim B_ℓ = 2ℓ² + ℓ` and `dim D_ℓ = 2ℓ² - ℓ` over an arbitrary field `F`, which fail in `char F = 2` (exact jumps `2ℓ² + 3ℓ + 1` and `2ℓ² + ℓ` proved explicitly; see `QUEUE.md`). |
| `D1.2c` `t(n, F)`, `n(n, F)`, `d(n, F)` and `[H K]` | §1.2, p. 3 | `HumphreysCh1.upperTriangularLie`, `HumphreysCh1.strictUpperTriangularLie`, `HumphreysCh1.diagonalLie`, `HumphreysCh1.commutatorSubmodule`, `HumphreysCh1.upperTriangular_directSum_diagonal_strictUpperTriangular`, `HumphreysCh1.commutator_diagonal_strictUpperTriangular`, `HumphreysCh1.commutator_upperTriangular_self` | `done` | Reuses TauCeti `upperTriangular`, `strictUpperTriangular`, `diagonalCartan`; proves `t = d ⊕ n`, `[d, n] = n`, `[t, t] = n`. |
| `D1.3a` `Der A` and `D1.3b` inner/outer derivations, `ad` | §1.3, p. 4 | `HumphreysCh1.derLieAlgebra`, `HumphreysCh1.IsInnerDerivation`, `HumphreysCh1.IsOuterDerivation`, `HumphreysCh1.ad_is_derivation`, `HumphreysCh1.ad_eq_zero_of_finrank_eq_one`, `HumphreysCh1.ad_diagonal_eq_zero_and_ad_gl_ne_zero` | `done` | Reuses `TauCeti.derivationLieAlgebra` and `LieDerivation.ad`. |
| `D1.4a–b` Abelian Lie algebras, structure constants, `dim ≤ 2` classification | §1.4, pp. 4–5 | `HumphreysCh1.AbelianLie`, `HumphreysCh1.structureConstants`, `HumphreysCh1.structureConstants_identities`, `HumphreysCh1.StructureConstantData`, `HumphreysCh1.LieOfStructureConstants`, `HumphreysCh1.structureConstants_lieOfStructureConstants`, `HumphreysCh1.isLieAbelian_of_finrank_eq_one`, `HumphreysCh1.nonempty_lieEquiv_of_finrank_eq_one`, `HumphreysCh1.nonabelianDim2`, `HumphreysCh1.dim_two_classification` | `done` | `nonabelianDim2 F := TauCeti.LieAlgebra.AffineLine F` with explicit generators `[x, y] = x`; proves full classification of `dim ≤ 2` Lie algebras over every field `F`. |

#### §1 Exercises (`Humphreys/Ch1/Exercises1.lean`, pp. 5–6)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 1.1` | §1, p. 5 | `HumphreysCh1.CrossR3`, `HumphreysCh1.crossR3Basis`, `HumphreysCh1.leviCivita`, `HumphreysCh1.exercise_1_1_structureConstants` | `done` | Literal: `ℝ³` with cross product is a Lie algebra with Levi-Civita structure constants. |
| `Ex. 1.2` | §1, p. 5 | `HumphreysCh1.Ex1_2Lie`, `HumphreysCh1.ex1_2X/Y/Z`, `HumphreysCh1.exercise_1_2`, `HumphreysCh1.exercise_1_2_unique` | `done` | Literal: 3-dim Lie algebra with `[x,y]=z`, `[x,z]=y`, `[y,z]=0` and uniqueness up to isomorphism. |
| `Ex. 1.3` | §1, p. 5 | `HumphreysCh1.sl2X/H/Y`, `HumphreysCh1.sl2OrderedBasis`, `HumphreysCh1.exercise_1_3` | `done` | Literal: exact `3 × 3` matrices of `ad x`, `ad h`, `ad y` relative to ordered basis `(x, h, y)` of `sl(2, F)`. |
| `Ex. 1.4` | §1, p. 5 | `HumphreysCh1.linearNonabelianDim2`, `HumphreysCh1.exercise_1_4_equiv`, `HumphreysCh1.exercise_1_4` | `done` | Literal: linear Lie algebra inside `gl(2, F)` isomorphic to `nonabelianDim2 F` (via adjoint representation). |
| `Ex. 1.5` | §1, p. 5 | `HumphreysCh1.diagonalBasis`, `HumphreysCh1.strictUpperTriangularBasis`, `HumphreysCh1.upperTriangularBasis`, `HumphreysCh1.exercise_1_5` | `done` | Literal: §1.2 assertions on `t(n, F)`, `d(n, F)`, `n(n, F)` plus explicit bases and dimensions `n(n+1)/2`, `n`, `n(n-1)/2`. |
| `Ex. 1.6` | §1, p. 5 | `HumphreysCh1.exercise_1_6` | `done` | Literal: if `x ∈ gl(n, F)` has `n` distinct eigenvalues `a_1, …, a_n ∈ F`, `ad x` has eigenbasis `{P e_{ij} P⁻¹}` with eigenvalues `a_i - a_j`. |
| `Ex. 1.7` | §1, p. 5 | `HumphreysCh1.scalarLie`, `HumphreysCh1.exercise_1_7_central`, `HumphreysCh1.exercise_1_7` | `done` | Literal: `gl(n, F) = sl(n, F) ⊕ s(n, F)` when `char F = 0 ∨ ¬ char F ∣ n`, and `[s(n, F), gl(n, F)] = 0`. |
| `Ex. 1.8` | §1, p. 5 | `HumphreysCh1.exercise_1_8_charTwo_counterexample`, `HumphreysCh1.exercise_1_8` | `held` | **Fidelity hold (`QUEUE.md`):** Printed `dim o(2ℓ, F) = 2ℓ² - ℓ` omits `char F ≠ 2`; counterexample over `ZMod 2` gives `2ℓ² + ℓ`, repaired basis & dimension proved for `(2 : F) ≠ 0`. |
| `Ex. 1.9` | §1, p. 5 | `HumphreysCh1.exercise_1_9_typeD1_counterexample`, `HumphreysCh1.exercise_1_9_typeA/B/C/D` | `held` | **Fidelity hold (`QUEUE.md`):** Printed `[L, L] = L` for all `A_ℓ, B_ℓ, C_ℓ, D_ℓ` fails at `D_1 = o(2, F)` (1-dim abelian); repaired for `A_ℓ, B_ℓ, C_ℓ` (`ℓ ≥ 1`) and `D_ℓ` (`ℓ ≥ 2`) under `(2 : F) ≠ 0` (stronger than printed `char F = 0`). |
| `Ex. 1.10` | §1, p. 6 | `HumphreysCh1.exercise_1_10_charTwo_counterexamples`, `HumphreysCh1.exercise_1_10_A1_equiv_C1`, `HumphreysCh1.exercise_1_10_A1_equiv_B1`, `HumphreysCh1.exercise_1_10_D1`, `HumphreysCh1.exercise_1_10_D2_equiv_A1_prod_A1`, `HumphreysCh1.exercise_1_10_A3_equiv_D3`, `HumphreysCh1.exercise_1_10_C2_equiv_B2` | `held` | **Fidelity hold (`QUEUE.md`):** Orthogonal isomorphisms fail in `char F = 2` (counterexamples over `ZMod 2`) and the `D_2` prompt is open-ended; `A_1 ≃ C_1` proved in all chars, remaining isomorphisms & `D_2 ≃ A_1 × A_1` proved for `(2 : F) ≠ 0`. |
| `Ex. 1.11` | §1, p. 6 | `HumphreysCh1.exercise_1_11_commutator`, `HumphreysCh1.exercise_1_11_product_not_derivation` | `done` | Literal: commutator of two derivations is a derivation; composition need not be (witnessed in all characteristics on `M₂(F)` via `ad(e₁₂)` and `ad(e₂₁)`). |
| `Ex. 1.12` | §1, p. 6 | `HumphreysCh1.eigenvectorSpanSubalgebra`, `HumphreysCh1.eigenvectorSpanSubalgebra_eq_iSup_eigenspace`, `HumphreysCh1.exercise_1_12` | `done` | Literal: span of eigenvectors of `ad x` is a Lie subalgebra (in fact proved over arbitrary `F`, specialized to `[IsAlgClosed F]` in `exercise_1_12`). |

### §2 Ideals and Homomorphisms (pp. 6–10)

#### §2 Main-Text Headed Results & Constructions (`Humphreys/Ch1/IdealsAndHomomorphisms2.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| §2.1 Ideals, simplicity, `sl(2, F)`, normalizer, centralizer (`D2.1f`) | §2.1, pp. 6–7 | `HumphreysCh1.simple_center_eq_bot_and_derived_eq_top`, `HumphreysCh1.isSimple_sl2`, `HumphreysCh1.subspaceNormalizer`, `HumphreysCh1.subspaceNormalizer_eq_normalizer`, `HumphreysCh1.centralizer`, `HumphreysCh1.centralizer_univ_eq_center`, `HumphreysCh1.normalizer_eq_top_iff_ideal` | `done` | Reuses Mathlib `LieIdeal`, `LieAlgebra.IsSimple`, `LieSubalgebra.normalizer`; defines arbitrary-subset `centralizer F L X` (`D2.1f`) and proves `sl(2, F)` simple for `(2 : F) ≠ 0`. |
| **Proposition 2.2(a)** | §2.2, p. 7 | `HumphreysCh1.proposition_2_2_a_iso`, `HumphreysCh1.proposition_2_2_a_factor` | `done` | Literal: First Isomorphism Theorem `L ⧸ ker φ ≃ φ.range` and unique factorization through `L ⧸ I` for `I ≤ ker φ`. |
| **Proposition 2.2(b)** | §2.2, p. 7 | `HumphreysCh1.proposition_2_2_b` | `done` | Literal: Third Isomorphism Theorem `(L ⧸ I) ⧸ (J ⧸ I) ≃ L ⧸ J` for ideals `I ≤ J`. |
| **Proposition 2.2(c)** | §2.2, p. 7 | `HumphreysCh1.proposition_2_2_c` | `done` | Literal: Second Isomorphism Theorem `(I + J) ⧸ J ≃ I ⧸ (I ∩ J)`. |
| §2.2 Representations, `ker ad = Z(L)` | §2.2, p. 8 | `HumphreysCh1.ker_ad_eq_center`, `HumphreysCh1.injective_ad_of_isSimple` | `done` | Literal: `ker ad = Z(L)` and faithful adjoint embedding of simple Lie algebras. |
| §2.3 `Aut L`, `exp δ`, `Int L ◁ Aut L`, `sl2Sigma`, identity `(*)` | §2.3, pp. 8–9 | `HumphreysCh1.autGroup`, `HumphreysCh1.matrixConjLieEquiv`, `HumphreysCh1.slConjLieEquiv`, `HumphreysCh1.leibniz_div_factorial`, `HumphreysCh1.expDerivation`, `HumphreysCh1.intLieAlgebra_le_autGroup`, `HumphreysCh1.innerAutSubgroup`, `HumphreysCh1.innerAutSubgroup_normal`, `HumphreysCh1.sl2Sigma`, `HumphreysCh1.sl2Sigma_mem_intLieAlgebra`, `HumphreysCh1.sl2Sigma_involutive`, `HumphreysCh1.sl2Sigma_eq_conj_s`, `HumphreysCh1.exp_conj_eq_expAd` | `done` | Reuses `TauCeti.intLieAlgebra` and `TauCeti.weylAut`; proves `Int L ◁ Aut L`, `σ² = 1`, `σ = conj s`, and `(exp x) y (exp x)⁻¹ = exp(ad x)(y)` under `[CharZero F]` matching §2.3. |

#### §2 Exercises (`Humphreys/Ch1/IdealsAndHomomorphisms2.lean`, pp. 9–10)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 2.1` | §2, p. 9 | `HumphreysCh1.exercise_2_1` | `done` | Literal: inner derivations `ad L` form an ideal of `Der L`. |
| `Ex. 2.2` | §2, p. 9 | `HumphreysCh1.exercise_2_2` | `done` | Literal: `[gl(n, F), gl(n, F)] = sl(n, F)` (via `TauCeti.derivedSeries_one_toLieSubalgebra_eq_sl`). |
| `Ex. 2.3` | §2, p. 10 | `HumphreysCh1.scalarMatrices`, `HumphreysCh1.exercise_2_3_gl`, `HumphreysCh1.exercise_2_3_sl` | `done` | Literal: `Z(gl(n, F)) = s(n, F)`, and `Z(sl(n, F)) = 0` unless `char F ∣ n`, in which case `Z(sl(n, F)) = s(n, F) ≤ sl(n, F)`. |
| `Ex. 2.4` | §2, p. 10 | `HumphreysCh1.exercise_2_4_exists`, `HumphreysCh1.exercise_2_4_unique` | `done` | Literal: existence (`TauCeti.Heisenberg 1 F`) and uniqueness up to isomorphism of 3-dim Lie algebra with 1-dim central derived ideal. |
| `Ex. 2.5` | §2, p. 10 | `HumphreysCh1.exercise_2_5_hom_image`, `HumphreysCh1.exercise_2_5`, `HumphreysCh1.exercise_2_5_sl2_simple` | `done` | Literal: `dim L = 3` and `[L, L] = L` implies `L` is simple; recovers simplicity of `sl(2, F)` for `(2 : F) ≠ 0`. |
| `Ex. 2.6` | §2, p. 10 | `HumphreysCh1.exercise_2_6` | `done` | Literal: `sl(3, F)` is simple iff `char F ≠ 3` (proved across all characteristics, including `char F = 2`). |
| `Ex. 2.7` | §2, p. 10 | `HumphreysCh1.exercise_2_7` | `done` | Literal: `t(n, F)` and `d(n, F)` are self-normalizing in `gl(n, F)`, while `N(n(n, F)) = t(n, F)`. |
| `Ex. 2.8` | §2, p. 10 | `HumphreysCh1.classicalDiagonal`, `HumphreysCh1.exercise_2_8_typeA/B/C/D`, `HumphreysCh1.exercise_2_8` | `done` | Literal: diagonal matrices in each classical algebra `A_ℓ, B_ℓ, C_ℓ, D_ℓ` are self-normalizing (proved for `(2 : F) ≠ 0` and bundled for `[CharZero F]`). |
| `Ex. 2.9` | §2, p. 10 | `HumphreysCh1.exercise_2_9` | `done` | Literal: packages the full proof of Proposition 2.2(a)–(c). |
| `Ex. 2.10` | §2, p. 10 | `HumphreysCh1.exercise_2_10` | `done` | Literal: `σ(x) = -y`, `σ(y) = -x`, `σ(h) = -h` for the §2.3 automorphism `σ = sl2Sigma F` under `[CharZero F]`. |
| `Ex. 2.11` | §2, p. 10 | `HumphreysCh1.exercise_2_11_aut`, `HumphreysCh1.coe_exercise_2_11_aut_apply`, `HumphreysCh1.exercise_2_11_inner` | `done` | Literal: `x ↦ -g xᵀ g⁻¹ ∈ Aut(sl(n, F))` (all chars); at `n = 2, g = 1`, equals `σ ∈ Int(sl(2, F))` under §2.3's `[CharZero F]`. |
| `Ex. 2.12` | §2, p. 10 | `HumphreysCh1.skewAdjointConjLieEquiv`, `HumphreysCh1.exercise_2_12_typeB`, `HumphreysCh1.exercise_2_12_typeD` | `done` | Literal: for `g` invertible with `gᵀ s g = s`, `x ↦ g x g⁻¹` is an automorphism of `B_ℓ` (`humphreysTypeB`) and `D_ℓ` (`typeD`). |

### §3 Solvable and Nilpotent Lie Algebras (pp. 10–14)

#### §3 Main-Text Headed Results & Constructions (`Humphreys/Ch1/SolvableNilpotent3.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| §3.1 Solvability, `t(n, F)` level filtration, `Rad L`, semisimple | §3.1, pp. 10–11 | `HumphreysCh1.isSolvable_of_isLieAbelian`, `HumphreysCh1.not_isSolvable_of_isSimple`, `HumphreysCh1.levelSubmodule`, `HumphreysCh1.derivedSeries_upperTriangular_le_level`, `HumphreysCh1.derivedSeries_upperTriangular_eq_bot_of_le_two_pow`, `HumphreysCh1.isSolvable_upperTriangularLie`, `HumphreysCh1.radical_is_unique_maximal_solvable`, `HumphreysCh1.hasTrivialRadical_of_isSimple`, `HumphreysCh1.hasTrivialRadical_zero`, `HumphreysCh1.hasTrivialRadical_quotient_radical` | `done` | **Named delta:** Semisimple is formalized as `LieAlgebra.HasTrivialRadical F L` (`Rad L = 0`), matching Humphreys's §3.1 definition (including `0` is semisimple via `AbelianLie PUnit`). |
| **Proposition 3.1(a)–(c)** | §3.1, p. 11 | `HumphreysCh1.proposition_3_1_a`, `HumphreysCh1.proposition_3_1_b`, `HumphreysCh1.proposition_3_1_c` | `done` | Literal (all 3 parts; proved without finite-dimensionality). |
| §3.2 Nilpotency, `L^(i) ≤ L^i`, `t(n, F)` vs `n(n, F)`, `I_n` warning | §3.2, pp. 11–12 | `HumphreysCh1.derivedSeries_le_lowerCentralSeries_humphreys`, `HumphreysCh1.isSolvable_of_isNilpotent_humphreys`, `HumphreysCh1.not_isNilpotent_upperTriangular`, `HumphreysCh1.isNilpotent_strictUpperTriangularLie`, `HumphreysCh1.ad_nilpotent_not_imp_nilpotent_counterexample` | `done` | Literal; reuses `TauCeti.isNilpotent_strictUpperTriangular` and proves `t(n, F)` non-nilpotent for `n ≥ 2` and `ad(1) = 0` warning counterexample. |
| **Proposition 3.2(a)–(c)** | §3.2, p. 12 | `HumphreysCh1.proposition_3_2_a`, `HumphreysCh1.proposition_3_2_b`, `HumphreysCh1.proposition_3_2_c` | `done` | Literal (all 3 parts; proved without finite-dimensionality). |
| **Theorem 3.2 (Engel)** | §3.2, p. 12 | `HumphreysCh1.theorem_3_2_engel` | `done` | Literal (reuses Mathlib `LieAlgebra.isNilpotent_iff_forall` under standing `[FiniteDimensional F L]`). |
| **Lemma 3.2** | §3.2, p. 12 | `HumphreysCh1.lemma_3_2` | `done` | Literal (`x ∈ gl(V)` nilpotent ⟹ `ad x` nilpotent; reuses `LieAlgebra.ad_nilpotent_of_nilpotent`). |
| **Theorem 3.3** | §3.3, p. 12 | `HumphreysCh1.theorem_3_3` | `done` | Literal: linear Lie algebra of nilpotent endomorphisms on finite-dimensional `V ≠ 0` has nonzero common kernel vector. |
| **Corollary 3.3** | §3.3, p. 13 | `HumphreysCh1.corollary_3_3_flag`, `HumphreysCh1.corollary_3_3_matrix` | `done` | Literal: proves BOTH the invariant strictly-lowering complete flag `(V_i)` AND existence of a basis placing all matrices of `L` in `n(n, F)`. |
| **Lemma 3.3** | §3.3, p. 13 | `HumphreysCh1.lemma_3_3` | `done` | Literal: `L` nilpotent, `K ◁ L`, `K ≠ 0 ⟹ K ∩ Z(L) ≠ 0` (proved without finite-dimensionality). |

#### §3 Exercises (`Humphreys/Ch1/SolvableNilpotent3.lean`, p. 14)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 3.1` | §3, p. 14 | `HumphreysCh1.idealLowerCentralSeries`, `HumphreysCh1.exercise_3_1` | `done` | Literal: every term of the derived series and descending central series of an ideal `I ◁ L` is an ideal of `L`. |
| `Ex. 3.2` | §3, p. 14 | `HumphreysCh1.exercise_3_2` | `done` | Literal: `L` is solvable iff there is a subnormal chain `L = L_0 ≥ … ≥ L_k = 0` with abelian quotients `L_i ⧸ L_{i+1}`. |
| `Ex. 3.3` | §3, p. 14 | `HumphreysCh1.exercise_3_3` | `done` | Literal: `char F = 2 ⟹ sl(2, F)` is nilpotent. |
| `Ex. 3.4` | §3, p. 14 | `HumphreysCh1.exercise_3_4` | `done` | Literal: `L` is solvable (resp. nilpotent) iff `ad L` is solvable (resp. nilpotent). |
| `Ex. 3.5` | §3, p. 14 | `HumphreysCh1.exercise_3_5` | `done` | Literal: both `nonabelianDim2 F` (§1.4) and `Ex1_2Lie F` (Ex. 1.2) are solvable and not nilpotent (over every field `F`). |
| `Ex. 3.6` | §3, p. 14 | `HumphreysCh1.ex1_2DerivedIdeal`, `HumphreysCh1.exercise_3_6_sum`, `HumphreysCh1.exercise_3_6_unique_max`, `HumphreysCh1.exercise_3_6_examples` | `done` | **Named delta:** Uses `TauCeti.LieAlgebra.nilradical` (unique maximal nilpotent ideal, matching Humphreys; strictly larger than Mathlib's `maxNilpotentIdeal`, witnessed by `nonabelianDim2`). Determines nilradical for both algebras of Ex. 3.5. |
| `Ex. 3.7` | §3, p. 14 | `HumphreysCh1.exercise_3_7` | `done` | Literal: `L` nilpotent, `K < ⊤ ⟹ K < N_L(K)` (proved without finite-dimensionality via `LieIdeal.exists_mem_notMem_lie_mem_of_lt`). |
| `Ex. 3.8` | §3, p. 14 | `HumphreysCh1.exercise_3_8_counterexample`, `HumphreysCh1.exercise_3_8_repaired` | `held` | **Fidelity hold (`QUEUE.md`):** Printed statement omits `L ≠ 0`; counterexample at `L = 0` (`AbelianLie PUnit`), repaired theorem proved under `[Nontrivial L]` (and standing `[FiniteDimensional F L]`). |
| `Ex. 3.9` | §3, p. 14 | `HumphreysCh1.exercise_3_9_counterexample`, `HumphreysCh1.exercise_3_9_repaired` | `held` | **Fidelity hold (`QUEUE.md`):** Printed statement omits `L ≠ 0`; counterexample at `L = 0` (`AbelianLie PUnit`, every derivation is `0 = ad 0`), repaired theorem proved under `[Nontrivial L]` following Humphreys's Jacobson hint. |
| `Ex. 3.10` | §3, p. 14 | `HumphreysCh1.exercise_3_10` | `done` | Literal: `K ◁ L`, `L ⧸ K` nilpotent, `ad x|_K` nilpotent for all `x ∈ L ⟹ L` nilpotent (under standing `[FiniteDimensional F L]`). |

## Formalized Pin Milestones

| Target Contract | Book Location | Module | Pinned Declarations (proved / total) | Axioms | Review Status |
|---|---|---|---|---|---|
| `PIN-CHEVALLEY-14-3` | Ch. IV, §14.3, Proposition & uniqueness (p. 77) | `Humphreys/Ch4/ChevalleyInvolution14_3.lean` | 3 / 3 | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #121 (`35155479`) |
| `PIN-CHEVALLEY-25-2` | Ch. VII, §25.2, Proposition (a)–(b) (pp. 146–147) | `Humphreys/Ch7/ChevalleyBasis25_2.lean` | 3 / 3 | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #122 (`5a9afe6d`) |
| `PIN-KOSTANT-26-4` | Ch. VII, §26.4, Theorem (Kostant) (p. 156) | `Humphreys/Ch7/KostantTheorem26_4.lean` (+ `Kostant/GapA..GapD.lean`) | 11 / 11 (7 defs + 4 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #124 (`5c3001aa`) |
| `PIN-ADMISSIBLE-LATTICE-27-1` | Ch. VII, §27.1, Lemma 27.1 & Theorem 27.1(a)–(b) (pp. 157–159) | `Humphreys/Ch7/AdmissibleLattice27_1.lean` | 15 / 15 (7 defs + 8 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #129 (`a790602f`) |
| `PIN-STABILIZER-27-2` | Ch. VII, §27.2, Lemma 27.2, Ex. 21.5(1) & Prop. 27.2 (pp. 159–160, 116) | `Humphreys/Ch7/StabilizerLattice27_2.lean` | 9 / 9 (4 defs + 5 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #131 (`b9b927dd`) |
| `PIN-LATTICE-VARIATION-27-3` | Ch. VII, §27.3, Proposition 27.3(a)–(b) & Ch. VI, Ex. 21.6 (pp. 161–162, 116) | `Humphreys/Ch7/LatticeVariation27_3.lean` | 8 / 8 (3 defs + 5 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #132 |
| `PIN-SQUARE-IDENTITY-25-2C` | Ch. VII, §25.1(c) & §25.2(c) (pp. 145–148) | `Humphreys/Ch7/SquareIdentity25_2c.lean` | 6 / 6 (6 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #148 (`a138dbbc`) |
| `PIN-CLOSED-SUBSET-BASIS-26-3B` | Ch. VII, §26.3, Lemma B (pp. 154–155) | `Humphreys/Ch7/ClosedSubsetBasis26_3B.lean` | 9 / 9 (5 defs + 4 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #150 (`665faebc`) |
| `PIN-BINOMIAL-BASIS-26-1` | Ch. VII, §26.1, Lemma 26.1 (p. 152) | `Humphreys/Ch7/BinomialBasis26_1.lean` | 7 / 7 (3 defs + 4 theorems) | `[propext, Classical.choice, Quot.sound]` | Merged in FE PR #149 (`086fc61`) |
| `PIN-CHEVALLEY-GROUP-25-5` | Ch. VII, §§25.4–25.5, Prop. 25.5, `D25.5` & Ex. 25.11 (pp. 149–151) | `Humphreys/Ch7/ChevalleyGroup25_5.lean` | 15 / 15 (8 defs + 7 theorems) | `[propext, Classical.choice, Quot.sound]` | Proved, landed (merged in FE PR #151, `a38edfc7`) |

## `PIN-CHEVALLEY-14-3` Declarations (`Humphreys/Ch4/ChevalleyInvolution14_3.lean`)

1. `Humphreys14_3.exists_chevalleyInvolution_of_base` — Split characteristic-zero existence of an involutive Lie algebra automorphism `σ : L ≃ₗ⁅K⁆ L` (of exact order `2` whenever `Nontrivial L`) sending prescribed simple-root standard generators `x i ↦ -y i`, `y i ↦ -x i` (`⁅x i, y i⁆ = coroot i`), and negating `H`.
2. `Humphreys14_3.chevalleyInvolution_unique_of_base` — Uniqueness of `σ : L ≃ₗ⁅K⁆ L` from its action on the simple-root generators `x` and `y` (§14.3, p. 77).
3. `Humphreys14_3.existsUnique_chevalleyInvolution_of_lieBasis` — Bundled `LieAlgebra.Basis ι H` existence-and-uniqueness corollary (`∃! σ : L ≃ₗ⁅K⁆ L`).

## `PIN-CHEVALLEY-25-2` Declarations (`Humphreys/Ch7/ChevalleyBasis25_2.lean`)

1. `Humphreys25_2.exists_rootVectors_chevalley_ab` — Direct structure-constant form: unconditional existence of a coroot-normalized root-vector system `(x, hx : TauCeti.IsSl2System x)` over an arbitrary characteristic-zero field `K` and splitting Cartan subalgebra `H` whose structure constants satisfy `c(-α, -β) = -c(α, β)` on every genuine root sum `γ = α + β`.
2. `Humphreys25_2.exists_isChevalleySystem` — Packaged Chevalley-system form: unconditional existence of `(ω : L ≃ₗ⁅K⁆ L)` and `(x : Weight K H L → L)` satisfying `TauCeti.IsChevalleySystem ω x`.
3. `Humphreys25_2.exists_isChevalleySystem_extending_lieBasis` — Strongest split form: existence of a Chevalley system `(ω, x)` extending a prescribed `B : LieAlgebra.Basis ι H` on simple roots (`x (B.baseSupportEquiv i) = B.e i`, `x (-B.baseSupportEquiv i) = B.f i`).

## `PIN-KOSTANT-26-4` Declarations (`Humphreys/Ch7/KostantTheorem26_4.lean`)

1. `Humphreys26_4.kostantSubring` — Root-divided-power Kostant subring `𝔘(L)_ℤ` generated solely by `x_α^t / t!`.
2. `Humphreys26_4.kostantNegTerm`, `kostantCartanTerm`, `kostantPosTerm`, `kostantMonomial`, `kostantLattice` — Ordered monomials `f_A h_B e_C` and `ℤ`-lattice `𝔅`.
3. `Humphreys26_4.kostantMonomial_basis_over_field` — `K`-linear independence and `K`-spanning of `{f_A h_B e_C}`.
4. `Humphreys26_4.kostantLattice_eq_kostantSubring` — Kostant's Theorem (`𝔅 = 𝔘(L)_ℤ`).
5. `Humphreys26_4.kostantSubringBasis` (with `coe_kostantSubringBasis_apply`) — Bundled free `ℤ`-basis of `𝔘(L)_ℤ`.
6. `Humphreys26_4.kostantSubring_eq_chevalleyKostantForm_rat` — Bridge to `TauCeti.chevalleyKostantForm` over `ℚ`.

## `PIN-ADMISSIBLE-LATTICE-27-1` Declarations (`Humphreys/Ch7/AdmissibleLattice27_1.lean`)

1. `Humphreys27_1.exists_intValued_mvPolynomial_sep` — Lemma 27.1 (p. 158): integer-valued multivariate polynomial separating `d ∈ ℤ^ℓ` from a finite subset `S ⊂ ℤ^ℓ \ {d}` over an arbitrary characteristic-zero field `K`.
2. `Humphreys27_1.kostantNegSubring`, `Humphreys27_1.kostantCartanSubring`, `Humphreys27_1.kostantPosSubring` (`D27.1a`, p. 157) and `Humphreys27_1.kostantTriangularSubrings_eq_span` — Triangular subrings `𝔘_ℤ⁻`, `𝔘_ℤ⁰`, `𝔘_ℤ⁺` of `U_K(L)` and equality with the `ℤ`-spans of `{f_A}`, `{h_B}`, `{e_C}`.
3. `Humphreys27_1.IsFullZLattice` (`D27.1b`, pp. 157–158) and `Humphreys27_1.isFullZLattice_iff_fg_and_span_eq_top_and_finrank_le` — Full `ℤ`-lattice in `W` (`∃ b : Module.Basis (Fin (Module.finrank K W)) K W, M = Submodule.span ℤ (Set.range b)`) and characterization via `M.FG ∧ Submodule.span K M = ⊤ ∧ Module.finrank ℤ M ≤ Module.finrank K W`.
4. `Humphreys27_1.IsKostantInvariant`, `Humphreys27_1.IsAdmissibleLattice`, `Humphreys27_1.minAdmissibleLattice` (`D27.1b`, pp. 158–159, 161).
5. `Humphreys27_1.weightSpace_inter_directSum_of_isKostantInvariant` — Theorem 27.1(a) (p. 158): any additive subgroup `M ≤ V` invariant under `𝔘_ℤ` decomposes as the internal direct sum `⨁_χ (M ∩ V_χ)`.
6. `Humphreys27_1.isAdmissibleLattice_minAdmissibleLattice` & `Humphreys27_1.isAdmissibleLattice_minAdmissibleLattice_irreducibleQuotient` — Theorem 27.1(b) irreducible construction (`M_min = 𝔘_ℤ · v = 𝔘_ℤ⁻ · v`, admissibility, and `M_min ∩ V_lam = ℤ · v`, plus specialization to `V(λ)`).
7. `Humphreys27_1.exists_isAdmissibleLattice` & `Humphreys27_1.exists_chevalleySystem_and_admissibleLattice` — Theorem 27.1(b) existence of an admissible lattice in any finite-dimensional `L`-module `V` over a characteristic-zero field `K` with split `H` (both for given `(ω, x)` and unconditionally via §25.2).


## `PIN-STABILIZER-27-2` Declarations (`Humphreys/Ch7/StabilizerLattice27_2.lean`)

1. `Humphreys27_2.ad_dividedPower_apply_uea` — Lemma 27.2 (p. 159): divided-power identity `(1/n!)(ad (ι x))^n(u) = ∑_{i=0}^n (-1)^i x^{(n-i)} u x^{(i)}` in `𝔘_K(L)` for all `x ∈ L`, `u ∈ 𝔘_K(L)`, `n ∈ ℕ`, in strictly greater generality than the printed text (arbitrary Lie algebra over a characteristic-zero field; no finite-dimensionality, semisimplicity, or algebraic closure on `L` or `K`).
2. `Humphreys27_2.rootLattice` — Root lattice `Λ_r` (H §13.1, §27.2 p. 159): `ℤ`-span of the roots in `H*`.
3. `Humphreys27_2.moduleWeightLattice` — Module weight lattice `Λ(V)` (p. 159): `ℤ`-span of the weights of `V` in `H*`.
4. `Humphreys27_2.rootLattice_le_moduleWeightLattice_le_integralWeightLattice` — Exercise 21.5(1) as invoked in §27.2 (p. 116): `Λ_r ⊆ Λ(V) ⊆ Λ` for any faithful finite-dimensional `L`-module `V` over a split characteristic-zero `(K, L, H)`.
5. `Humphreys27_2.stabilizerLattice` — Stabilizer lattice `L_V` (p. 159): `{y ∈ L | ∀ m ∈ M, ⁅y, m⁆ ∈ M}` as a `ℤ`-submodule of `L`, parameterized directly by `M : Submodule ℤ V` without `Classical.choose`.
6. `Humphreys27_2.cartanWeightDualSubmodule` — Cartan weight-dual submodule (p. 159): `{h ∈ H | ∀ μ ∈ Λ(V), μ(h) ∈ ℤ}`, defined from `Λ(V)` independently of `M`.
7. `Humphreys27_2.cartanStabilizer_eq_weightDual_and_isFullZLattice` — §27.2 (p. 159) setup: `L_V ∩ H = ι_H({h ∈ H | ∀ μ ∈ Λ(V), μ(h) ∈ ℤ})` and that submodule is a full `ℤ`-lattice in `H`.
8. `Humphreys27_2.isAdmissibleLattice_stabilizerLattice_and_decomposition` — Proposition 27.2 (p. 160): `L_V` is an admissible lattice (`IsFullZLattice` + `IsKostantInvariant`), `L_V ∩ L_α = ℤ x_α` for every root `α`, and the internal direct-sum decomposition `L_V = (L_V ∩ H) ⊕ ⨁_{α ∈ Φ} ℤ x_α`.
9. `Humphreys27_2.stabilizerLattice_eq_of_moduleWeightLattice_eq` — Proposition 27.2 invariance clause (p. 160): `Λ(V₁) = Λ(V₂) ⟹ L_{V₁}(M₁) = L_{V₂}(M₂)`, universe-polymorphic across `V₁`, `V₂`.

The module also contains three `private theorem` proof-script helpers (`mem_one_submodule_int_iff`, `mem_cartanWeightDualSubmodule_iff`, `mem_cartanWeightDualSubmodule_iff_forall_weight`), not counted in the 9 pinned declarations.
## `PIN-LATTICE-VARIATION-27-3` Declarations (`Humphreys/Ch7/LatticeVariation27_3.lean`)

1. `Humphreys27_3.nonempty_lieModuleEquiv_dual_irreducibleQuotient` — Exercise 21.6 (p. 116) as invoked in §27.3 (p. 161): `V(λ)* ≃ₗ⁅K,L⁆ V(-w₀ λ)` for `λ ∈ Λ⁺` over an arbitrary characteristic-zero field `K` with splitting Cartan subalgebra `H`.
2. `Humphreys27_3.preDualLattice` (`D27.3`, pp. 161–162) and `Humphreys27_3.isAdmissibleLattice_dualLattice_and_preDual` — Integral pre-dual pullback `{v ∈ V | ∀ φ ∈ N, φ(v) ∈ ℤ}`, admissibility of `M.dualLattice K` in `Module.Dual K V`, and bidual recovery `preDualLattice K (M.dualLattice K) = M`.
3. `Humphreys27_3.dualMinAdmissibleLattice`, `Humphreys27_3.maxAdmissibleLattice` (`D27.3`, pp. 161–162), and `Humphreys27_3.exists_dualHighestWeightGenerator_and_isAdmissibleLattice_maxAdmissibleLattice` — Canonical `𝔘_ℤ`-orbit `(M*)_min`, maximal lattice `M_max = ((M*)_min)*`, existence of a dual highest-weight generator `f⁺` of weight `-w₀ λ` with `(M_min)* ∩ (V*)_{-w₀ λ} = ℤ · f⁺` and `(M*)_min = 𝔘_ℤ · f⁺`, and sharpness (`M_max` is admissible with `M_max ∩ V_λ = ℤ · v`).
4. `Humphreys27_3.minAdmissibleLattice_le_and_le_maxAdmissibleLattice` — Proposition 27.3(a)–(b) (p. 162, general irreducible highest-weight form): `M_min ≤ M ∧ M ≤ M_max` for every admissible lattice `M ⊂ V` satisfying `M ∩ V_λ = ℤ · v`.
5. `Humphreys27_3.minAdmissibleLattice_le_and_le_maxAdmissibleLattice_irreducibleQuotient` — Proposition 27.3(a)–(b) (p. 162, verbatim at `V = V(λ) = TauCeti.irreducibleQuotient b lam` with `v⁺ = TauCeti.irreducibleQuotientGenerator b lam`).

## `PIN-SQUARE-IDENTITY-25-2C` Declarations (`Humphreys/Ch7/SquareIdentity25_2c.lean`)

1. `Humphreys25_2c.rootPairing_length_ratio_25_1c` — Proposition 25.1(c) (p. 145, abstract root-system form): `r + 1 = q * B(γ, γ) / B(β, β)` for linearly independent roots `α, β` with `γ = α + β` in any finite reduced crystallographic `RootPairing` over a characteristic-zero field `K` and any `B : P.InvariantForm`.
2. `Humphreys25_2c.rootString_length_ratio_25_1c` — Proposition 25.1(c) (p. 145, Killing-form `(L, H)` specialization): `r + 1 = q * (γ, γ) / (β, β)` for linearly independent nonzero roots `α, β, γ` with `γ = α + β` and transferred Killing form `TauCeti.invForm`.
3. `Humphreys25_2c.structureConstant_sq_eq_mul_length_ratio` — Proposition 25.2(c) (pp. 146–147, verbatim universal form): for any `hx : TauCeti.IsSl2System x` and linearly independent nonzero roots `α, β, γ` with `γ = α + β` satisfying scalar opposite-root symmetry `c(-α, -β) = -c(α, β)`, `c(α, β)² = q(r + 1) * (γ, γ) / (β, β)` (no ambient Lie endomorphism assumed).
4. `Humphreys25_2c.structureConstant_sq_eq_natCast_sq` — Proposition 25.2(c) + Proposition 25.1(c) reduction (pp. 147–148): under the same hypotheses, `c(α, β)² = (r + 1)²`.
5. `Humphreys25_2c.isChevalleySystem_structureConstant_sq_eq` — `IsChevalleySystem` specialization of Proposition 25.2(c): automatic `K`-linear independence of `α, β` plus both `c(α, β)² = q(r + 1) * (γ, γ) / (β, β)` and `c(α, β)² = (r + 1)²`.
6. `Humphreys25_2c.exists_rootVectors_chevalley_abc` — Complete unconditional Proposition 25.2(a)–(b)–(c) (pp. 146–147), composing landed `Humphreys25_2.exists_rootVectors_chevalley_ab` (`ChevalleyBasis25_2.lean` L75) with Proposition 25.2(c) and Proposition 25.1(c).

## `PIN-CLOSED-SUBSET-BASIS-26-3B` Declarations (`Humphreys/Ch7/ClosedSubsetBasis26_3B.lean`)

1. `Humphreys26_3B.IsClosedRootSubset`, `Humphreys26_3B.IsAsymmetricRootSubset` — Closed root subsets `Ψ ⊆ Φ` (`α, β ∈ Ψ, α + β ∈ Φ ⟹ α + β ∈ Ψ`) and asymmetry `Ψ ∩ -Ψ = ∅` (§26.3, p. 154).
2. `Humphreys26_3B.closedSubsetSubring`, `Humphreys26_3B.closedSubsetMonomial` — Subring `𝔛 ⊂ 𝔘(L)` generated by `{x_α^t / t! | α ∈ Ψ, t ∈ ℕ}` and ordered divided-power monomials `∏_{α ∈ Ψ} x_α^{t_α} / t_α!` relative to an arbitrary ordering `ψOrd : Fin s ≃ ↥Ψ`.
3. `Humphreys26_3B.closedSubsetMonomial_linearIndependent_over_field` — PBW `K`-linear independence of ordered `Ψ`-monomials over any characteristic-zero field `K` (p. 154, Proof line 2).
4. `Humphreys26_3B.closedSubsetSubring_eq_span_and_existsUnique` — Humphreys §26.3, Lemma B (pp. 154–155): equality of `𝔛` with the `ℤ`-span of ordered `Ψ`-monomials and unique `ℤ`-linear expansion for arbitrary closed asymmetric `Ψ` and arbitrary ordering `ψOrd`.
5. `Humphreys26_3B.closedSubsetSubringBasis` & `Humphreys26_3B.coe_closedSubsetSubringBasis_apply` — Bundled free `ℤ`-module basis `Module.Basis (Fin s → ℕ) ℤ (closedSubsetSubring H Ψ x)` (via frozen `private theorem exists_closedSubsetSubringBasis`).
6. `Humphreys26_3B.isClosed_and_isAsymmetric_posRoots_and_twoRootCone` — Humphreys §26.3 canonical examples (p. 154): `Φ⁺` for every base `b` (matching `Humphreys27_1.kostantPosSubring b x`) and the two-root positive cone `{iα + jβ ∈ Φ | i, j ≥ 0}` for linearly independent roots `α, β`.

## `PIN-BINOMIAL-BASIS-26-1` Declarations (`Humphreys/Ch7/BinomialBasis26_1.lean`)

1. `Humphreys26_1.binomialMvPoly` — Product of binomial polynomials `∏ i : Fin ℓ, Ring.choose (X i) (b i)` in `MvPolynomial (Fin ℓ) K` (`b : Fin ℓ → ℕ`, `ℕ = ℤ⁺`, H p. viii, §26.1 p. 152).
2. `Humphreys26_1.intValuedMvSubring` — Subring of integer-valued polynomials `{f ∈ K[T₁, …, T_ℓ] | ∀ n ∈ ℤ^ℓ, f(n₁, …, n_ℓ) ∈ ℤ}` (H §26.1, p. 152).
3. `Humphreys26_1.existsUnique_zsmul_binomialMvPoly_and_degreeOf_le` — Lemma 26.1 (p. 152, verbatim with uniqueness and coordinatewise degree bounds `b i ≤ f.degreeOf i`): `f(ℤ^ℓ) ⊆ ℤ` iff `f` has a unique `ℤ`-linear expansion in `{binomialMvPoly K ℓ b}` supported on `b i ≤ f.degreeOf i`.
4. `Humphreys26_1.intValuedMvSubring_eq_span_and_subringClosure` — Structural characterization of `intValuedMvSubring K ℓ` as both the `ℤ`-span of `{binomialMvPoly K ℓ b}` and the subring generated by `{Ring.choose (X i) k}`.
5. `Humphreys26_1.intValuedBinomialBasis` & `Humphreys26_1.coe_intValuedBinomialBasis_apply` — Bundled free `ℤ`-module basis `Module.Basis (Fin ℓ → ℕ) ℤ (intValuedMvSubring K ℓ)` (using the `sorry`-free `.choose` / `.choose_spec` pattern over the pinned `private theorem exists_intValuedBinomialBasis`).
6. `Humphreys26_1.existsUnique_zsmul_ringChoose_X_and_natDegree_le` — Univariate (`ℓ = 1`) specialization of Lemma 26.1 (p. 152, as invoked in Corollary 26.2 on p. 153): `p(ℤ) ⊆ ℤ` iff `p` has a unique `ℤ`-linear expansion in `{Ring.choose Polynomial.X k}` supported on `k ≤ p.natDegree`.

The module also proves the pinned `private theorem exists_intValuedBinomialBasis` (backing `intValuedBinomialBasis`) and contains 27 `private` proof-script helpers (1 `private noncomputable def` + 26 `private theorem`s), not counted in the 7 public pinned declarations.

## `PIN-CHEVALLEY-GROUP-25-5` Declarations (`Humphreys/Ch7/ChevalleyGroup25_5.lean`)

1. `Humphreys25_5.ChevalleyAlgebra`, `Humphreys25_5.chevalleyAlgebraBasis`, and `Humphreys25_5.finrank_chevalleyAlgebra` — Humphreys §25.4 (p. 149): the Chevalley algebra `L(F) = F ⊗[ℤ] L(ℤ)` over any commutative ring (and field) `F` of arbitrary characteristic, its Chevalley `F`-basis `{1 ⊗ x_α, 1 ⊗ h_i}`, and dimension `finrank F (ChevalleyAlgebra hx F) = finrank K L`.
2. `Humphreys25_5.adDividedPowerEnd` and `Humphreys25_5.adDividedPower_mem_chevalleyLieLattice` — Humphreys Proposition 25.5 (p. 149): integral divided-power endomorphism `(ad x_α)^m / m!` on `L(ℤ)` and invariance `((ad x_α)^m / m!)(y) ∈ L(ℤ)` for every root `α ∈ Φ`, `m ∈ ℕ`, and `y ∈ L(ℤ)` (with authorized coordinator erratum `[B-2]` on `map_smul'`).
3. `Humphreys25_5.expAdRootEnd` and `Humphreys25_5.expAdRootEnd_zero_add_neg_and_map_lie` — Humphreys §25.5 (pp. 150–151): root exponential `exp ad(t x_α) = ∑ t^m ((ad x_α)^m / m!)` on `L(F)` over any `[CommRing F]`, satisfying the one-parameter group law (`0 ↦ 1`, `s + t ↦ *`, two-sided inverse `-t`) and Lie-bracket preservation.
4. `Humphreys25_5.expAdRootPolyMatrix` and `Humphreys25_5.expAdRootEnd_toMatrix_eq_map_aeval_and_det_eq_one` — Humphreys §25.5 (p. 150): universal polynomial matrix `exp ad(T x_α)` over `ℤ[T]` of determinant `1`, specialization `T ↦ t ∈ F` matching `toMatrix (expAdRootEnd hx α F t)`, and `det = 1` over arbitrary `[CommRing F]`.
5. `Humphreys25_5.chevalleyGroupAdjoint`, `Humphreys25_5.chevalleyGroupAdjoint_generation_and_lieAut`, `Humphreys25_5.chevalleyGroupAdjointLieEquiv`, `Humphreys25_5.chevalleyGroupAdjointToSL`, and `Humphreys25_5.chevalleyGroupAdjointToSL_injective` — Humphreys `D25.5` + Exercise 25.11 (pp. 150–151): adjoint Chevalley group `G(F) ≤ GL_F(L(F))` (with authorized coordinator erratum `[B-3]` adding `noncomputable`), unique root generators and subgroup universal property, `F`-Lie-algebra automorphism action `G(F) → Aut_F(L(F))`, and faithful matrix-group embedding `G(F) ↪ SL(H.root ⊕ b.support, F)` (with authorized coordinator erratum `[B-1]` on `map_mul'` and `[NB-1]` confirming injectivity in the 7-theorem contract).
6. `Humphreys25_5.exists_chevalleyGroupAdjoint` — Unconditional existence of `(ω, x, hx)` and its adjoint Chevalley group `G(F)` for every finite-dimensional split Killing Lie algebra `(L, H)` over a characteristic-zero field `K` and every target field `F` of arbitrary characteristic (composing `Humphreys25_2.exists_isChevalleySystem`).
