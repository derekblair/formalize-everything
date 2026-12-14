# Progress — Humphreys, *Introduction to Lie Algebras and Representation Theory* (GTM 9, 1972)

**Book complete.** Chapters I–VII have 42, 76, 81, 40, 33, 91 and 43 blocks done respectively. **406 done, 0 held, 0 open.**

- **Source text:** J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in Mathematics, vol. 9, Springer-Verlag, New York–Heidelberg–Berlin, 1972 (Third printing, revised, 1980; ISBN `0-387-90052-7`).
- **Ticket:** `derekblair/formalize-everything#69`.
- **Toolchain & dependency pins:**
  - `lean-toolchain`: `leanprover/lean4:v4.36.0-rc2` (book-local pin; `formalize-everything`'s `v4.34.1` default does not apply to `books/humphreys-lie-algebras/`).
  - `TauCetiProject/TauCeti`: `83769e442d55cda9d85b3927a93b286831c595ff`.
  - `leanprover-community/mathlib4`: `1b1ccf4b088b32fa3f23f2de1127433254a81e1e` (exact `lake-manifest.json` lock of `TauCeti` @ `83769e44…`).

## Chapter-by-Chapter Status

| Chapter | Sections | Main-Text Headed Results (`done` / `held` / `open` / total) | Exercises (`done` / `held` / `open` / total) | Combined Blocks (`done` / `held` / `open` / total) | Modules | Status |
|---|---|---|---|---|---|---|
| Ch. I — Basic Concepts (pp. 1–14) | §§1–3 | 8 / 0 / 0 / 8 (14 / 14 lettered parts) | 34 / 0 / 0 / 34 | 42 / 0 / 0 / 42 (48 / 0 / 0 / 48 lettered items) | `Humphreys/Ch1/Definitions1.lean`, `Humphreys/Ch1/Exercises1.lean`, `Humphreys/Ch1/IdealsAndHomomorphisms2.lean`, `Humphreys/Ch1/SolvableNilpotent3.lean` | Merged in PR #165 (`65f4fcdc`); 5 fidelity holds closed by coordinator ruling 2026-12-12 |
| Ch. II — Semisimple Lie Algebras (pp. 15–41) | §§4–8 | 33 / 0 / 0 / 33 (54 / 54 lettered parts) | 43 / 0 / 0 / 43 | 76 / 0 / 0 / 76 (97 / 0 / 0 / 97 lettered items) | `Humphreys/Ch2/LieAndCartan4.lean`, `Humphreys/Ch2/KillingForm5.lean`, `Humphreys/Ch2/CompleteReducibility6.lean`, `Humphreys/Ch2/Sl2Representations7.lean`, `Humphreys/Ch2/RootSpaceDecomposition8.lean`, `Humphreys/Ch2/Exercises8.lean` | Merged in PR #166 (`c01ddd95`); 4 fidelity holds closed by coordinator ruling 2026-12-13 |
| Ch. III — Root Systems (pp. 42–72) | §§9–13 | 30 / 0 / 0 / 30 (34 / 34 lettered parts) | 51 / 0 / 0 / 51 | 81 / 0 / 0 / 81 (85 / 0 / 0 / 85 lettered items) | `Humphreys/Ch3/Axiomatics9.lean`, `Humphreys/Ch3/Exercises9.lean`, `Humphreys/Ch3/SimpleRootsWeyl10.lean`, `Humphreys/Ch3/Exercises10.lean`, `Humphreys/Ch3/Classification11.lean`, `Humphreys/Ch3/Classical12.lean`, `Humphreys/Ch3/Constructions12.lean`, `Humphreys/Ch3/Automorphisms12.lean`, `Humphreys/Ch3/Exercises12.lean`, `Humphreys/Ch3/Weights13.lean`, `Humphreys/Ch3/Exercises13.lean` | Merged in PR #167 (`2c0107f8`); sole fidelity hold (`Ex. 13.5`) closed by coordinator ruling 2026-12-13 |
| Ch. IV — Isomorphism and Conjugacy Theorems (pp. 73–88) | §§14–16 | 19 / 0 / 0 / 19 | 21 / 0 / 0 / 21 | 40 / 0 / 0 / 40 | `Humphreys/Ch4/` (see declarations by section below) | Merged in PR #168. Exercise 15.1 closed by coordinator ruling 2026-12-14 with guard `¬ (ringChar F = 2 ∧ n = 2)`. |
| Ch. V — Existence Theorem (pp. 89–106) | §§17–19 | 17 / 0 / 0 / 17 | 16 / 0 / 0 / 16 | 33 / 0 / 0 / 33 | `Humphreys/Ch5/` | Merged in PR #170. Exercise 19.6 closed by coordinator ruling 2026-12-14. |
| Ch. VI — Representation Theory (pp. 107–144) | §§20–24 | 38 / 0 / 0 / 38 | 53 / 0 / 0 / 53 | 91 / 0 / 0 / 91 | `Humphreys/Ch6/` | Merged in PR #171. Exercise 24.2 closed by coordinator ruling 2026-12-14. |
| Ch. VII — Chevalley Algebras and Groups (pp. 145–164) | §§25–27 | 19 / 0 / 0 / 19 | 24 / 0 / 0 / 24 | 43 / 0 / 0 / 43 | `Humphreys/Ch7/` | Merged in PR #172. Exercise 26.1 closed by coordinator ruling 2026-12-14. |

## Chapter I — Basic Concepts (§§1–3, pp. 1–14)

- **Standing conventions in Chapter I:** Printed p. 1 declares *"In this chapter $\mathsf{F}$ denotes an arbitrary (commutative) field"* and *"In this book we shall be concerned almost exclusively with Lie algebras $L$ whose underlying vector space is finite dimensional over $\mathsf{F}$. This will always be assumed, unless otherwise stated."* Results that hold without finite-dimensionality are formalized without `[FiniteDimensional F L]`; results invoking finite-dimensionality (`Rad L`, Engel's Theorem 3.2, Theorem 3.3, Corollary 3.3, Exercises 3.6, 3.8, 3.9, 3.10) carry `[FiniteDimensional F L]` per p. 1.
- **Node counts (enumerated against `humphreys-uci.pdf`, 3rd printing revised 1980, PDF pp. 13–26 = printed pp. 1–14):**
  - **Main-text headed results:** **8 / 8 blocks** (**14 / 14 lettered parts**: `Prop. 2.2(a)–(c)`, `Prop. 3.1(a)–(c)`, `Prop. 3.2(a)–(c)`, `Thm. 3.2 (Engel)`, `Lem. 3.2`, `Thm. 3.3`, `Cor. 3.3`, `Lem. 3.3`) — all `done`, `0` held, `0` open.
  - **Exercises:** **34 total** (`12` in §1, `12` in §2, `10` in §3) — **34 `done`** (**29** literal + **5** closed by coordinator ruling 2026-12-12 via counterexample + guarded repair: `Ex. 1.8`, `Ex. 1.9`, `Ex. 1.10`, `Ex. 3.8`, `Ex. 3.9`, see `QUEUE.md`), **0 `held`**, **0 `open`**.
  - **Combined:** **42 `done` / 0 `held` / 0 `open`** out of **42** blocks (**48 `done` / 0 `held` / 0 `open`** out of **48** lettered items).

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
| `Ex. 1.8` | §1, p. 5 | `HumphreysCh1.exercise_1_8_charTwo_counterexample`, `HumphreysCh1.exercise_1_8` | `done` | **Closed by coordinator ruling 2026-12-12 (`QUEUE.md`):** Printed `dim o(2ℓ, F) = 2ℓ² - ℓ` omits `char F ≠ 2`; counterexample over `ZMod 2` gives `2ℓ² + ℓ`, repaired basis & dimension proved with explicit guard `(2 : F) ≠ 0`. |
| `Ex. 1.9` | §1, p. 5 | `HumphreysCh1.exercise_1_9_typeD1_counterexample`, `HumphreysCh1.exercise_1_9_typeA/B/C/D` | `done` | **Closed by coordinator ruling 2026-12-12 (`QUEUE.md`):** Printed `[L, L] = L` for all `A_ℓ, B_ℓ, C_ℓ, D_ℓ` fails at `D_1 = o(2, F)` (1-dim abelian); counterexample at `D_1` + repaired theorems with explicit guard `2 ≤ ℓ` for `D_ℓ` (and `1 ≤ ℓ` for `A_ℓ, B_ℓ, C_ℓ`) under `(2 : F) ≠ 0`. |
| `Ex. 1.10` | §1, p. 6 | `HumphreysCh1.exercise_1_10_charTwo_counterexamples`, `HumphreysCh1.exercise_1_10_A1_equiv_C1`, `HumphreysCh1.exercise_1_10_A1_equiv_B1`, `HumphreysCh1.exercise_1_10_D1`, `HumphreysCh1.exercise_1_10_D2_equiv_A1_prod_A1`, `HumphreysCh1.exercise_1_10_A3_equiv_D3`, `HumphreysCh1.exercise_1_10_C2_equiv_B2` | `done` | **Closed by coordinator ruling 2026-12-12 (`QUEUE.md`):** Orthogonal isomorphisms fail in `char F = 2` (counterexamples over `ZMod 2`) and the `D_2` prompt is open-ended; `A_1 ≃ C_1` proved in all chars, remaining isomorphisms & `D_2 ≃ A_1 × A_1` proved with explicit guard `(2 : F) ≠ 0`. |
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
| `Ex. 3.8` | §3, p. 14 | `HumphreysCh1.exercise_3_8_counterexample`, `HumphreysCh1.exercise_3_8_repaired` | `done` | **Closed by coordinator ruling 2026-12-12 (`QUEUE.md`):** Printed statement omits `L ≠ 0`; counterexample at `L = 0` (`AbelianLie PUnit`), repaired theorem proved with explicit guard `[Nontrivial L]` (and standing `[FiniteDimensional F L]`). |
| `Ex. 3.9` | §3, p. 14 | `HumphreysCh1.exercise_3_9_counterexample`, `HumphreysCh1.exercise_3_9_repaired` | `done` | **Closed by coordinator ruling 2026-12-12 (`QUEUE.md`):** Printed statement omits `L ≠ 0`; counterexample at `L = 0` (`AbelianLie PUnit`, every derivation is `0 = ad 0`), repaired theorem proved with explicit guard `[Nontrivial L]` following Humphreys's Jacobson hint. |
| `Ex. 3.10` | §3, p. 14 | `HumphreysCh1.exercise_3_10` | `done` | Literal: `K ◁ L`, `L ⧸ K` nilpotent, `ad x|_K` nilpotent for all `x ∈ L ⟹ L` nilpotent (under standing `[FiniteDimensional F L]`). |

## Chapter II — Semisimple Lie Algebras (§§4–8, pp. 15–41)

- **Standing conventions in Chapter II:** Printed p. 15 declares that $\mathsf{F}$ is an **algebraically closed field of characteristic $0$**, *except where otherwise specified* (§4.2 explicitly permits arbitrary characteristic; `Ex. 4.2`, `4.3`, `4.4`, `5.6`, `7.5` assume prime characteristic $p$). Finite-dimensionality of Lie algebras $L$ carries over from Ch. I p. 1; §6 (p. 25) and §7 (p. 31) assume finite-dimensional modules unless otherwise noted (`Ex. 7.7` constructs infinite-dimensional $Z(\lambda)$); §8 (p. 35) assumes $L$ is a *(nonzero) semisimple* Lie algebra.
- **Node counts (enumerated against `humphreys-uci.pdf`, 3rd printing revised 1980, PDF pp. 27–53 = printed pp. 15–41):**
  - **Main-text headed results:** **33 / 33 blocks `done` / 0 `held` / 0 `open`** (**54 / 54 lettered parts `done`**: `10` / `12` in §4, `5` / `5` in §5, `5` / `5` in §6, `4` / `9` in §7, `9` / `23` in §8).
  - **Exercises:** **43 total** (`8` in §4, `8` in §5, `9` in §6, `7` in §7, `11` in §8) — **43 `done`** (**39** literal + **4** closed by coordinator ruling 2026-12-13 via counterexample + guarded repair: `Ex. 6.5(b)`, `Ex. 7.1`, `Ex. 7.7(b)`, `Ex. 8.11`, see `QUEUE.md`), **0 `held`**, **0 `open`**.
  - **Combined:** **76 `done` / 0 `held` / 0 `open`** out of **76** blocks (**97 `done` / 0 `held` / 0 `open`** out of **97** lettered items).

### §4 Theorems of Lie and Cartan (pp. 15–21)

#### §4 Main-Text Headed Results & Constructions (`Humphreys/Ch2/LieAndCartan4.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Theorem 4.1 (Lie's Theorem)** | §4.1, p. 15 | `HumphreysCh2.theorem_4_1` | `done` | Literal: solvable subalgebra `L ≤ gl(V)`, `V` finite-dim nonzero ⟹ common eigenvector for `L` (reusing `LieModule.exists_nontrivial_weightSpace_of_isSolvable`). |
| **Corollary 4.1A (Lie's Theorem)** | §4.1, p. 16 | `HumphreysCh2.corollary_4_1A_flag`, `HumphreysCh2.corollary_4_1A_matrix` | `done` | Literal: proves BOTH the stabilized complete flag `0 = V_0 ⊂ … ⊂ V_n = V` AND existence of a basis placing all matrices of `L` in `t(n, F)`. |
| **Corollary 4.1B** | §4.1, p. 16 | `HumphreysCh2.corollary_4_1B` | `done` | Literal: solvable `L` has a chain of ideals `0 = L_0 ⊂ … ⊂ L_n = L` with `dim L_i = i`. |
| **Corollary 4.1C** | §4.1, p. 16 | `HumphreysCh2.corollary_4_1C` | `done` | Literal: solvable `L` ⟹ `ad_L x` nilpotent for `x ∈ [LL]`, and `[LL]` is nilpotent (reusing `TauCeti.isNilpotent_derivedSeries_of_isSolvable`). |
| **Proposition 4.2(a)–(c)** | §4.2, p. 17 | `HumphreysCh2.isSemisimple_iff_minpoly_separable`, `HumphreysCh2.isSemisimple_iff_diagonalizable`, `HumphreysCh2.exists_basis_simultaneous_diag_of_commute`, `HumphreysCh2.isSemisimple_restrict_humphreys`, `HumphreysCh2.proposition_4_2_a`, `HumphreysCh2.jordanParts_spec`, `HumphreysCh2.jordanParts_unique`, `HumphreysCh2.proposition_4_2_b`, `HumphreysCh2.proposition_4_2_c` | `done` | Literal (all 3 parts + §4.2 prose preliminaries, valid in arbitrary characteristic over alg. closed `F`; note printed p. 17 cites "(Exercise 2)" for simultaneous diagonalization when it meant Exercise 5 — proved directly as `exists_basis_simultaneous_diag_of_commute`). |
| **Lemma 4.2A** | §4.2, p. 18 | `HumphreysCh2.lemma_4_2A` | `done` | Literal: `ad x = ad x_s + ad x_n` is the Jordan decomposition of `ad x` in `End(End V)` (arbitrary char, alg. closed `F`). |
| **Lemma 4.2B** | §4.2, p. 18 | `HumphreysCh2.formula_4_2_star`, `HumphreysCh2.lemma_4_2B`, `HumphreysCh2.lemma_4_2B_lie` | `done` | Literal: for finite-dim non-associative `F`-algebra `A` (and Lie algebra specialization), `Der A` contains the semisimple and nilpotent parts of its elements (arbitrary char, alg. closed `F`), plus binomial identity `(*)`. |
| **Lemma 4.3** | §4.3, p. 19 | `HumphreysCh2.trace_lie_mul_eq`, `HumphreysCh2.lemma_4_3` | `done` | Literal: trace criterion for nilpotence of `x ∈ M = {z ∈ gl(V) | [z, B] ⊂ A}` when `Tr(xy) = 0` for all `y ∈ M`. |
| **Theorem 4.3 (Cartan's Criterion)** | §4.3, p. 20 | `HumphreysCh2.theorem_4_3_cartan` | `done` | Literal: linear Lie algebra `L ≤ gl(V)` with `Tr(xy) = 0` for all `x ∈ [LL], y ∈ L` is solvable. |
| **Corollary 4.3** | §4.3, p. 20 | `HumphreysCh2.corollary_4_3` | `done` | Literal: Lie algebra `L` with `Tr(ad x ad y) = 0` for all `x ∈ [LL], y ∈ L` is solvable (reusing `LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero`). |

#### §4 Exercises (`Humphreys/Ch2/LieAndCartan4.lean`, pp. 20–21)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 4.1` | §4, p. 20 | `HumphreysCh2.exercise_4_1_slEnd`, `HumphreysCh2.exercise_4_1` | `done` | Literal: `Rad(sl(V)) = Z(sl(V))` via Lie's Theorem and `sl(V)` is semisimple (both for `slEnd F V` and `sl (Fin n) F`). |
| `Ex. 4.2` | §4, p. 20 | `HumphreysCh2.exercise_4_2` | `done` | Literal: Lie's Theorem holds in prime characteristic `p` provided `dim V < p`. |
| `Ex. 4.3` | §4, p. 20 | `HumphreysCh2.ex4_3X`, `HumphreysCh2.ex4_3Y`, `HumphreysCh2.ex4_3_bracket`, `HumphreysCh2.ex4_3Subalgebra`, `HumphreysCh2.exercise_4_3` | `done` | Literal: prime char `p` counterexample to Lie's Theorem via `p × p` shift `x` and `y = diag(0, …, p-1)` spanning 2-dim solvable `L` with no common eigenvector. |
| `Ex. 4.4` | §4, pp. 20–21 | `HumphreysCh2.exercise_4_4_charTwo`, `HumphreysCh2.Ex4_4Lie`, `HumphreysCh2.exercise_4_4` | `done` | Literal: prime char `p` counterexample to Cor. 4.1C (`p = 2` via `sl(2, F)` + `Ex. 3.3`, and general `M = L ⋉ F^p` solvable with `[M, M] = Fx + F^p` non-nilpotent). |
| `Ex. 4.5` | §4, p. 21 | `HumphreysCh2.exercise_4_5_commute`, `HumphreysCh2.exercise_4_5_noncommute_counterexample` | `done` | Literal: commuting `x, y ∈ End V` satisfy `(x + y)_s = x_s + y_s`, `(x + y)_n = x_n + y_n`; explicit `2 × 2` counterexample when noncommuting. |
| `Ex. 4.6` | §4, p. 21 | `HumphreysCh2.exercise_4_6` | `done` | Literal: binomial formula `(*)` for `(δ - (a+b)1)^n(xy)` at the end of §4.2. |
| `Ex. 4.7` | §4, p. 21 | `HumphreysCh2.exercise_4_7` | `done` | Literal: converse of Theorem 4.3 (`L ≤ gl(V)` solvable ⟹ `Tr(xy) = 0` for `x ∈ [LL], y ∈ L`). |
| `Ex. 4.8` | §4, p. 21 | `HumphreysCh2.exercise_4_8_basis_linear`, `HumphreysCh2.exercise_4_8_basis_ad`, `HumphreysCh2.exercise_4_8_ex1_2` | `done` | Literal: basis reduction of Cartan's Criterion (both linear and adjoint forms) and solvability of `Ex. 1.2` verified directly via Cartan's Criterion. |

### §5 Killing Form (pp. 21–24)

#### §5 Main-Text Headed Results & Constructions (`Humphreys/Ch2/KillingForm5.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 5.1** | §5.1, p. 21 | `HumphreysCh2.killingForm_isSymm_and_associative`, `HumphreysCh2.lemma_5_1`, `HumphreysCh2.bilinForm_nondegenerate_iff_det_ne_zero` | `done` | Literal: symmetry & associativity of `κ`, determinant nondegeneracy criterion, and `κ_I = κ|_{I × I}` for any ideal `I ◁ L`. |
| **Theorem 5.1** | §5.1, p. 22 | `HumphreysCh2.slAsIdeal`, `HumphreysCh2.killingForm_sl_apply`, `HumphreysCh2.killingForm_sl2_matrix`, `HumphreysCh2.hasTrivialRadical_iff_no_nonzero_abelian_ideals`, `HumphreysCh2.killingForm_radical_le_radical`, `HumphreysCh2.theorem_5_1` | `done` | Literal: `L` is semisimple (`HasTrivialRadical F L`) iff `κ` is nondegenerate (`killingForm.Nondegenerate`), plus §5.1 `sl(2, F)` Killing matrix, `Rad L = 0 ↔` no nonzero abelian ideals, and `rad(κ) ≤ Rad L`. |
| **Theorem 5.2** | §5.2, p. 23 | `HumphreysCh2.hasTrivialRadical_of_lieIdeal`, `HumphreysCh2.theorem_5_2` | `done` | Literal: every finite-dim semisimple `L` decomposes uniquely (up to permutation) as an internal direct sum of simple ideals `L = L_1 ⊕ … ⊕ L_t`, with `κ_{L_i} = κ|_{L_i × L_i}`. |
| **Corollary 5.2** | §5.2, p. 23 | `HumphreysCh2.corollary_5_2` | `done` | Literal: semisimple `L` satisfies `L = [LL]`; every ideal and homomorphic image of `L` is semisimple; every ideal of `L` is a sum of simple ideals of `L`. |
| **Theorem 5.3** | §5.3–5.4, pp. 23–24 | `HumphreysCh2.derivation_ad_bracket`, `HumphreysCh2.theorem_5_3`, `HumphreysCh2.isSemisimple_iff_iSup_eigenspace_eq_top`, `HumphreysCh2.abstractJordan_existsUnique`, `HumphreysCh2.abstractJordan_sl_eq_usual` | `done` | Literal: semisimple `L` satisfies `ad L = Der L` (every derivation is inner); plus §5.4 existence/uniqueness of abstract Jordan decomposition `x = s + n` and agreement with the usual Jordan decomposition in `sl(V)`. |

#### §5 Exercises (`Humphreys/Ch2/KillingForm5.lean`, p. 24)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 5.1` | §5, p. 24 | `HumphreysCh2.exercise_5_1` | `done` | Literal: nilpotent `L` has identically zero Killing form (over an arbitrary field `F`). |
| `Ex. 5.2` | §5, p. 24 | `HumphreysCh2.exercise_5_2` | `done` | Literal: `L` is solvable iff `[LL] ≤ rad(κ)`. |
| `Ex. 5.3` | §5, p. 24 | `HumphreysCh2.exercise_5_3` | `done` | Literal: the 2-dim nonabelian solvable Lie algebra (§1.4) has `κ(y, y) = 1 ≠ 0` (nontrivial Killing form over every field `F`). |
| `Ex. 5.4` | §5, p. 24 | `HumphreysCh2.exercise_5_4` | `done` | Literal: `rad(κ) = span{y, z}` for the 3-dim solvable algebra of Ex. 1.2 (for `(2 : F) ≠ 0`). |
| `Ex. 5.5` | §5, p. 24 | `HumphreysCh2.sl2KillingDualVec`, `HumphreysCh2.exercise_5_5` | `done` | Literal: explicit Killing-dual basis `(¼ y, ¼ x, ⅛ h)` of `sl(2, F)` relative to the standard basis `(x, y, h)` (for `(2 : F) ≠ 0`). |
| `Ex. 5.6` | §5, p. 24 | `HumphreysCh2.exercise_5_6_nondegenerate_imp_semisimple`, `HumphreysCh2.exercise_5_6_psl_odd_prime`, `HumphreysCh2.exercise_5_6_charThree_psl3`, `HumphreysCh2.exercise_5_6_all_primes` | `done` | Literal: in prime char `p > 0`, nondegenerate `κ ⟹` semisimple; converse fails (proved for `psl(3, F)` in char `3`, `psl(p, F)` for all odd primes `p`, and every prime `p` including `p = 2` via `sl(3, F)`). |
| `Ex. 5.7` | §5, p. 24 | `HumphreysCh2.exercise_5_7` | `done` | Literal: `det(κ) = -2^8 · 3^9 = -5038848` in the standard basis of `sl(3, F)` over every field `F`, with prime divisors exactly `{2, 3}`. |
| `Ex. 5.8` | §5, p. 24 | `HumphreysCh2.exercise_5_8` | `done` | Literal: for semisimple `L = L_1 ⊕ … ⊕ L_t`, the abstract Jordan parts `x_s, x_n` of `x = ∑ x_i` equal `∑ (x_i)_s` and `∑ (x_i)_n`. |

### §6 Complete Reducibility of Representations (pp. 25–31)

#### §6 Main-Text Headed Results & Constructions (`Humphreys/Ch2/CompleteReducibility6.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Schur's Lemma (§6.1)** | §6.1–6.2, pp. 25–28 | `HumphreysCh2.IsCompletelyReducible`, `HumphreysCh2.not_isIrreducible_of_subsingleton`, `HumphreysCh2.schurs_lemma`, `HumphreysCh2.schurs_lemma_bijective`, `HumphreysCh2.dualTensorHomLieEquiv`, `HumphreysCh2.isIrreducible_ad_of_isSimple`, `HumphreysCh2.isCompletelyReducible_ad_of_hasTrivialRadical`, `HumphreysCh2.repTraceForm`, `HumphreysCh2.repTraceForm_nondegenerate`, `HumphreysCh2.casimirOfForm`, `HumphreysCh2.casimirOfForm_basis_independent`, `HumphreysCh2.casimirOfForm_commutes`, `HumphreysCh2.trace_casimirOfRep`, `HumphreysCh2.casimirOfRep_eq_smul_of_isIrreducible`, `HumphreysCh2.casimir_sl2_standard_example` | `done` | Literal: Schur's Lemma (`End_L(V) = F · 1_V` for irreducible finite-dim `V` over alg. closed `F`), plus §6.1 module operations (`V* ⊗ W ≃ Hom(V, W)`) and §6.2 trace form `β`, Casimir element `c_φ`, basis independence, centrality, trace `dim L`, scalar action on irreducibles, and `sl(2, F)` standard example (`c_φ = (3/2) · 1`). |
| **Lemma 6.3** | §6.3, p. 28 | `HumphreysCh2.lemma_6_3` | `done` | Literal: for semisimple `L` and finite-dim rep `φ : L → gl(V)`, `φ(L) ⊂ sl(V)` (`Tr(φ(x)) = 0`), and `L` acts trivially on every 1-dim `L`-module. |
| **Theorem 6.3 (Weyl)** | §6.3, p. 28 | `HumphreysCh2.theorem_6_3_weyl` | `done` | Literal: every finite-dimensional representation of a semisimple Lie algebra (`CharZero F`, `IsAlgClosed F`) is completely reducible (reusing `TauCeti.exists_isInternal_isIrreducible`). |
| **Theorem 6.4** | §6.4, p. 29 | `HumphreysCh2.theorem_6_4` | `done` | Literal: semisimple linear `L ≤ gl(V)` contains the usual Jordan parts `x_s, x_n ∈ gl(V)` for all `x ∈ L`, and abstract and usual Jordan decompositions coincide. |
| **Corollary 6.4** | §6.4, p. 30 | `HumphreysCh2.corollary_6_4` | `done` | Literal: any finite-dim representation `φ : L → gl(V)` of semisimple `L` preserves Jordan decomposition (`φ(x) = φ(x_s) + φ(x_n)` is the usual Jordan decomposition in `gl(V)`). |

#### §6 Exercises (`Humphreys/Ch2/CompleteReducibility6.lean`, pp. 30–31)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 6.1` | §6, p. 30 | `HumphreysCh2.exercise_6_1_sl2_ad`, `HumphreysCh2.sl3TraceDualVec`, `HumphreysCh2.exercise_6_1_sl3_std` | `done` | Literal: Casimir element of `ad` on `sl(2, F)` (`= 1`) and of standard 3-dim rep of `sl(3, F)` with explicit trace-form dual basis (`= (8/3) · 1`). |
| `Ex. 6.2` | §6, p. 30 | `HumphreysCh2.exercise_6_2` | `done` | Literal: finite-dim `L`-module `V` is a direct sum of irreducible submodules iff every `L`-submodule has a complementary `L`-submodule. |
| `Ex. 6.3` | §6, p. 30 | `HumphreysCh2.exercise_6_3` | `done` | Literal: every finite-dim irreducible representation of a solvable Lie algebra `L` is 1-dimensional. |
| `Ex. 6.4` | §6, p. 30 | `HumphreysCh2.exercise_6_4` | `done` | Literal: second proof of `ad L = Der L` for semisimple `L` via Weyl's Theorem on `F + L` (following Humphreys's `M = F δ ⊕ L` hint). |
| `Ex. 6.5` | §6, pp. 30–31 | `HumphreysCh2.IsReductive`, `HumphreysCh2.exercise_6_5_examples`, `HumphreysCh2.exercise_6_5_a`, `HumphreysCh2.exercise_6_5_b_counterexample`, `HumphreysCh2.exercise_6_5_b_repaired`, `HumphreysCh2.exercise_6_5_c`, `HumphreysCh2.exercise_6_5_d` | `done` | **Closed by coordinator ruling 2026-12-13 (`QUEUE.md`):** Parts `(a)`, `(c)`, `(d)` and reductive examples (`abelian`, `semisimple`, `gl(n, F)`) hold literally; part `(b)` fails at `D_1 = o(2, F)` (1-dim abelian, `Rad ≠ 0`, `exercise_6_5_b_counterexample`), repaired (`exercise_6_5_b_repaired`) with explicit rank guard `2 ≤ ℓ` for `D_ℓ` (`1 ≤ ℓ` for `A_ℓ, B_ℓ, C_ℓ`). |
| `Ex. 6.6` | §6, p. 31 | `HumphreysCh2.exercise_6_6` | `done` | Literal: on simple `L`, any two nondegenerate symmetric associative bilinear forms are scalar multiples of each other. |
| `Ex. 6.7` | §6, p. 31 | `HumphreysCh2.exercise_6_7_from_simple` | `done` | Literal: Killing form of `sl(n, F)` (`n ≥ 2`) satisfies `κ(x, y) = 2n Tr(xy)` deduced via Ex. 6.6 and evaluation on `h = diag(1, -1, 0, …)`. |
| `Ex. 6.8` | §6, p. 31 | `HumphreysCh2.exercise_6_8` | `done` | Literal: under the `ad`-action on `(L ⊗ L)*`, a bilinear form `β` is associative iff `L · β = 0`. |
| `Ex. 6.9` | §6, p. 31 | `HumphreysCh2.exercise_6_9` | `done` | Literal: if `L' ≤ L` are both semisimple, the abstract Jordan decomposition in `L'` agrees with that in `L`. |

### §7 Representations of `sl(2, F)` (pp. 31–34)

#### §7 Main-Text Headed Results & Constructions (`Humphreys/Ch2/Sl2Representations7.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 7.1** | §7.1, p. 31 | `HumphreysCh2.Sl2`, `HumphreysCh2.isSl2Triple_sl2`, `HumphreysCh2.sl2WeightSpace`, `HumphreysCh2.IsMaximalVector`, `HumphreysCh2.lemma_7_1`, `HumphreysCh2.sl2_weightSpace_decomp_and_maximal` | `done` | Literal: `v ∈ V_λ ⟹ x · v ∈ V_{λ+2}` and `y · v ∈ V_{λ-2}`, plus §7.1 weight-space decomposition `V = ⨁ V_λ` and existence of a maximal vector for nonzero finite-dim `V`. |
| **Lemma 7.2(a)–(c)** | §7.2, p. 32 | `HumphreysCh2.sl2StringVec`, `HumphreysCh2.lemma_7_2` | `done` | Literal (all 3 parts): for maximal `v_0 ∈ V_λ`, `v_i = (1/i!) y^i · v_0` satisfies `(a)` `h · v_i = (λ - 2i) v_i`, `(b)` `y · v_i = (i + 1) v_{i+1}`, `(c)` `x · v_i = (λ - i + 1) v_{i-1}`. |
| **Theorem 7.2(a)–(c)** | §7.2, p. 33 | `HumphreysCh2.theorem_7_2` | `done` | Literal (all 3 parts): for irreducible finite-dim `V` (`m = dim V - 1`), `(a)` `V = ⨁_{i=0}^m V_{m-2i}` with 1-dim weight spaces, `(b)` unique maximal vector up to scalar of highest weight `m`, `(c)` `sl(2, F)`-action given by Lemma 7.2 formulas and unique isomorphism class per dimension `m + 1`. |
| **Corollary 7.2** | §7.2, pp. 33–34 | `HumphreysCh2.corollary_7_2`, `HumphreysCh2.nilpotentExp`, `HumphreysCh2.weyl_tau_on_irreducible` | `done` | Literal: eigenvalues of `h` on finite-dim `V` are integers symmetric with `dim V_k = dim V_{-k}`, and the number of irreducible summands is `dim V_0 + dim V_1`. **Prose-level sign note (§7.2, pp. 33–34):** printed prose states `τ(v_i) = v_{m-i}` for `τ = exp φ(x) exp φ(-y) exp φ(x)`, omitting the sign `(-1)^(m - i)`; `weyl_tau_on_irreducible` proves the exact identity `τ(v_i) = (-1)^(m - i) • v_{m - i}` (and `τ φ(h) = -φ(h) τ`). |

#### §7 Exercises (`Humphreys/Ch2/Sl2Representations7.lean`, p. 34)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 7.1` | §7, p. 34 | `HumphreysCh2.exercise_7_1_counterexample`, `HumphreysCh2.exercise_7_1_repaired` | `done` | **Closed by coordinator ruling 2026-12-13 (`QUEUE.md`):** Printed statement omits `V ≠ 0`, failing at `V = 0` (`PUnit`, which has no nonzero maximal vector; `exercise_7_1_counterexample`); repaired (`exercise_7_1_repaired`) with explicit guard `[Nontrivial V]`, proved via Lie's Theorem on `B = span{h, x}`. |
| `Ex. 7.2` | §7, p. 34 | `HumphreysCh2.sl2IntoSl3`, `HumphreysCh2.exercise_7_2` | `done` | Literal: embedding `sl(2, F) ↪ sl(3, F)` in the upper-left `2 × 2` block decomposes `sl(3, F)` into irreducible `sl(2, F)`-submodules `V(0) ⊕ V(1) ⊕ V(1) ⊕ V(2)` (`1 + 2 + 2 + 3 = 8`). |
| `Ex. 7.3` | §7, p. 34 | `HumphreysCh2.HumphreysVm`, `HumphreysCh2.HumphreysVm.rep`, `HumphreysCh2.HumphreysVm.isIrreducible_of_natCast_ne_zero`, `HumphreysCh2.exercise_7_3` | `done` | Literal: Lemma 7.2 formulas define an `(m + 1)`-dim irreducible `sl(2, F)`-module `V(m)` for every `m ≥ 0` (under `CharZero F`). |
| `Ex. 7.4` | §7, p. 34 | `HumphreysCh2.polyXOp`, `HumphreysCh2.polyYOp`, `HumphreysCh2.polyHOp`, `HumphreysCh2.poly_ops_leibniz`, `HumphreysCh2.polySl2Rep`, `HumphreysCh2.polyHomogSubmodule`, `HumphreysCh2.exercise_7_4` | `done` | Literal: derivation action `x = X ∂_Y`, `y = Y ∂_X`, `h = X ∂_X - Y ∂_Y` on `F[X, Y]` stabilizes homogeneous degree-`m` polynomials and realizes `V(m)` (irreducible, isomorphic to `HumphreysVm F m`). |
| `Ex. 7.5` | §7, p. 34 | `HumphreysCh2.exercise_7_5` | `done` | Literal: in prime char `p > 0`, both `V(m)` (Ex. 7.3) and degree-`m` polynomials (Ex. 7.4) are irreducible for `0 ≤ m < p` and reducible for `m = p`. |
| `Ex. 7.6` | §7, p. 34 | `HumphreysCh2.exercise_7_6_general`, `HumphreysCh2.exercise_7_6_3_7` | `done` | Literal: general Clebsch–Gordan decomposition `V(m) ⊗ V(n) ≃ ⨁_{k=0}^{min(m, n)} V(m + n - 2k)` and specialization `V(3) ⊗ V(7) ≃ V(4) ⊕ V(6) ⊕ V(8) ⊕ V(10)`. |
| `Ex. 7.7` | §7, p. 34 | `HumphreysCh2.VermaSl2`, `HumphreysCh2.VermaSl2.rep`, `HumphreysCh2.VermaSl2.vermaEmbed`, `HumphreysCh2.exercise_7_7_a`, `HumphreysCh2.exercise_7_7_b_counterexample`, `HumphreysCh2.exercise_7_7_b_repaired`, `HumphreysCh2.exercise_7_7_c` | `done` | **Closed by coordinator ruling 2026-12-13 (`QUEUE.md`):** Parts `(a)` and `(c)` hold literally; part `(b)` fails at `i = 0, λ = -1` (`φ = id`, `Z(-1) / Im φ = 0` not irreducible per §6.1 p. 25; `exercise_7_7_b_counterexample`); repaired (`exercise_7_7_b_repaired`) with explicit guard `0 < i` for irreducibility of `Z(λ) / Im φ` and non-complete-reducibility of `Z(λ)`. |

### §8 Root Space Decomposition (pp. 35–41)

#### §8 Main-Text Headed Results & Constructions (`Humphreys/Ch2/RootSpaceDecomposition8.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 8.1** | §8.1, p. 35 | `HumphreysCh2.IsToral`, `HumphreysCh2.IsMaximalToral`, `HumphreysCh2.centralizerSubalgebra`, `HumphreysCh2.exists_nontrivial_toral`, `HumphreysCh2.lemma_8_1`, `HumphreysCh2.exists_isMaximalToral_ge`, `HumphreysCh2.exists_isMaximalToral`, `HumphreysCh2.isTriangularizable_of_isToral`, `HumphreysCh2.rootSpace_eq_weightSpace_of_isToral`, `HumphreysCh2.rootSpace_zero_eq_centralizer`, `HumphreysCh2.rootSpaceDecomposition_of_isToral` | `done` | Literal: nonzero semisimple `L` has nontrivial toral subalgebras; every toral subalgebra is abelian (`lemma_8_1`); maximal toral subalgebras exist and induce the root space decomposition `L = C_L(H) ⊕ ⨁_{α ∈ Φ} L_α`. |
| **Proposition 8.1** | §8.1, p. 36 | `HumphreysCh2.proposition_8_1` | `done` | Literal: `[L_α, L_β] ⊂ L_{α+β}`; `x ∈ L_α` (`α ≠ 0`) ⟹ `ad x` nilpotent; `α + β ≠ 0 ⟹ L_α ⊥_κ L_β`. |
| **Corollary 8.1** | §8.1, p. 36 | `HumphreysCh2.corollary_8_1` | `done` | Literal: the restriction of the Killing form `κ` to `L_0 = C_L(H)` is nondegenerate. |
| **Lemma 8.2** | §8.2, p. 36 | `HumphreysCh2.lemma_8_2` | `done` | Literal: commuting `x, y ∈ End V` with `y` nilpotent satisfy `xy` nilpotent and `Tr(xy) = 0`. |
| **Proposition 8.2** | §8.2, p. 36 | `HumphreysCh2.proposition_8_2`, `HumphreysCh2.isCartanSubalgebra_of_isMaximalToral` | `done` | Literal: every maximal toral subalgebra `H` of semisimple `L` is self-centralizing (`H = C_L(H)`), hence a Cartan subalgebra (`isCartanSubalgebra_of_isMaximalToral`). |
| **Corollary 8.2** | §8.2, p. 37 | `HumphreysCh2.corollary_8_2` | `done` | Literal: restriction of `κ` to `H` is nondegenerate, giving the linear equivalence `φ ↔ t_φ` between `H*` and `H`. |
| **Proposition 8.3(a)–(g)** | §8.3, p. 37 | `HumphreysCh2.proposition_8_3` | `done` | Literal (all 7 parts `(a)–(g)`): `Φ` spans `H*`; `-Φ = Φ`; `[xy] = κ(x, y) t_α`; `[L_α, L_{-α}] = F t_α`; `α(t_α) = κ(t_α, t_α) ≠ 0`; `sl(2, F)`-triple `(x_α, y_α, h_α)`; `h_α = 2 t_α / κ(t_α, t_α)` and `h_α = -h_{-α}`. |
| **Proposition 8.4(a)–(f)** | §8.4, p. 39 | `HumphreysCh2.proposition_8_4` | `done` | Literal (all 6 parts `(a)–(f)`): `dim L_α = 1`, unique `y_α`, `S_α`; only scalar multiples `±α`; Cartan integers `β(h_α) ∈ ℤ` & reflection `β - β(h_α) α ∈ Φ`; `[L_α, L_β] = L_{α+β}`; `α`-string through `β` & `β(h_α) = r - q`; `L` generated by `{L_α}`. |
| **Theorem 8.5(a)–(d)** | §8.5, p. 40 | `HumphreysCh2.rootRationalSpan`, `HumphreysCh2.rootRealSpace`, `HumphreysCh2.ratInvForm`, `HumphreysCh2.rootToRational`, `HumphreysCh2.ratInvForm_properties`, `HumphreysCh2.exists_rootRationalBasis`, `HumphreysCh2.rootRealCoord`, `HumphreysCh2.realInvForm`, `HumphreysCh2.rootToReal`, `HumphreysCh2.realInvForm_euclidean`, `HumphreysCh2.theorem_8_5` | `done` | Literal (all 4 root-system axioms `(a)–(d)` plus full §8.5 rationality/Euclidean construction): `dim_ℚ E_ℚ = dim_F H*`, positive-definite real Euclidean space `E = ℝ ⊗_ℚ E_ℚ` with `realInvForm`, and `(Φ, E)` satisfies `(a)–(d)`. |

#### §8 Exercises (`Humphreys/Ch2/Exercises8.lean`, pp. 40–41)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 8.1` | §8, p. 40 | `HumphreysCh2.diagSubalgebra`, `HumphreysCh2.isToral_diagSubalgebra`, `HumphreysCh2.diagA`, `HumphreysCh2.diagB`, `HumphreysCh2.diagC`, `HumphreysCh2.diagD`, `HumphreysCh2.diagAEquiv`, `HumphreysCh2.diagBEquiv`, `HumphreysCh2.diagCEquiv`, `HumphreysCh2.diagDEquiv`, `HumphreysCh2.exercise_8_1` | `done` | Literal: diagonal matrices in each classical algebra `A_ℓ, B_ℓ, C_ℓ, D_ℓ` form a maximal toral subalgebra of dimension `ℓ`. |
| `Ex. 8.2` | §8, p. 40 | `HumphreysCh2.epsA`, `HumphreysCh2.epsB`, `HumphreysCh2.epsC`, `HumphreysCh2.epsD`, `HumphreysCh2.TypeBRootIdx`, `HumphreysCh2.TypeCRootIdx`, `HumphreysCh2.TypeDRootIdx`, `HumphreysCh2.rootFunTypeD`, `HumphreysCh2.rootFunTypeB`, `HumphreysCh2.rootFunTypeC`, `HumphreysCh2.exercise_8_2_and_8_3_typeA`, `HumphreysCh2.exercise_8_2_and_8_3_typeB`, `HumphreysCh2.exercise_8_2_and_8_3_typeC`, `HumphreysCh2.exercise_8_2_and_8_3_typeD` | `done` | Literal: explicit roots, 1-dim root spaces, root vectors, and coroots `h_α` in terms of the §1.2 basis of `H` for all four classical families `A_ℓ (ℓ ≥ 1)`, `B_ℓ (ℓ ≥ 1)`, `C_ℓ (ℓ ≥ 1)`, `D_ℓ (ℓ ≥ 2)`. |
| `Ex. 8.3` | §8, p. 40 | `HumphreysCh2.exercise_8_3` (plus `exercise_8_2_and_8_3_typeA/B/C/D`) | `done` | Literal: explicit restriction of `κ` to `H`: `2(ℓ+1) ∑ d₁_i d₂_i` (`A_ℓ`), `2(2ℓ-1) ∑ d₁_i d₂_i` (`B_ℓ`), `4(ℓ+1) ∑ d₁_i d₂_i` (`C_ℓ`), `4(ℓ-1) ∑ d₁_i d₂_i` (`D_ℓ`). |
| `Ex. 8.4` | §8, p. 40 | `HumphreysCh2.exercise_8_4` | `done` | Literal: every maximal toral subalgebra of `sl(2, F)` is 1-dimensional. |
| `Ex. 8.5` | §8, p. 40 | `HumphreysCh2.exercise_8_5` | `done` | Literal: every maximal toral subalgebra `H` of semisimple `L` is self-normalizing (`H.normalizer = H`). |
| `Ex. 8.6` | §8, p. 41 | `HumphreysCh2.slKillingDualVec`, `HumphreysCh2.exercise_8_6` | `done` | Literal: explicit Killing-dual basis of `sl(ℓ + 1, F)` relative to the standard basis (`(1/(2n)) E_{ji}` for off-diagonal, `(1/(2n))` explicit Cartan inverse for `H_i`). |
| `Ex. 8.7` | §8, p. 41 | `HumphreysCh2.centralizerOfElem`, `HumphreysCh2.exercise_8_7` | `done` | Literal: `C_L(h)` is reductive for every `h ∈ H`; existence of regular `h ∈ H` with `C_L(h) = H`; in `sl(ℓ + 1, F)`, `C_L(h) = H` iff `h` has distinct diagonal entries. |
| `Ex. 8.8` | §8, p. 41 | `HumphreysCh2.exercise_8_8` | `done` | Literal: explicit Cartan integers and root strings for `sl(ℓ + 1, F)` (all `∈ {-1, 0, 1}` for `α ≠ ±β`, strings of length `≤ 2`) and explicit length-3 strings / Cartan integer `2` in `B_ℓ, C_ℓ` (`ℓ ≥ 2`). |
| `Ex. 8.9` | §8, p. 41 | `HumphreysCh2.exercise_8_9` | `done` | Literal: every 3-dimensional semisimple Lie algebra has rank 1, 2 roots `±α`, and is isomorphic to `sl(2, F)`. |
| `Ex. 8.10` | §8, p. 41 | `HumphreysCh2.finrank_eq_finrank_cartan_add_card_roots`, `HumphreysCh2.exercise_8_10` | `done` | Literal: no semisimple Lie algebra has dimension `4`, `5`, or `7` (proved via `dim L = dim H + |Φ|`, even `|Φ|`, and `2 dim H ≤ |Φ| ≤ dim H · ...`). |
| `Ex. 8.11` | §8, p. 41 | `HumphreysCh2.exercise_8_11_counterexample`, `HumphreysCh2.exercise_8_11_repaired`, `HumphreysCh2.exercise_8_11_converse_false` | `done` | **Closed by coordinator ruling 2026-12-13 (`QUEUE.md`):** Printed statement omits `α ≠ β`, failing at `α = β` (`(α, α) > 0` yet `α - α = 0 ∉ Φ`; `exercise_8_11_counterexample`); repaired (`exercise_8_11_repaired`) with explicit guard `α ≠ β`, and converse disproved in `B_2` (`exercise_8_11_converse_false`). |

## Chapter III — Root Systems (§§9–13, pp. 42–72)

- **Standing conventions in Chapter III:** Printed p. 42 declares *"Throughout this chapter we are concerned with a fixed euclidean space $\mathsf{E}$, i.e., a finite dimensional vector space over $\mathbf{R}$ endowed with a positive definite symmetric bilinear form $(\alpha, \beta)$."* A root system $\Phi \subset \mathsf{E}$ satisfies `(R1)–(R4)` (§9.2, p. 42), with rank $\ell = \dim \mathsf{E}$ and Weyl group $\mathcal{W} \le GL(\mathsf{E})$. Throughout §§10–13, $\Phi$ denotes a root system in $\mathsf{E}$ with Weyl group $\mathcal{W}$ and (where fixed) a base $\Delta$ inducing the partial order $\beta \prec \alpha$ iff $\alpha - \beta$ is a sum of positive roots or $\beta = \alpha$ (§10.1, p. 47).
- **Node counts (enumerated against `humphreys-uci.pdf`, 3rd printing revised 1980, PDF pp. 54–84 = printed pp. 42–72):**
  - **Main-text headed results:** **30 / 30 blocks** (**34 / 34 lettered parts**: `3` / `3` in §9, `16` / `20` in §10, `3` / `3` in §11, `1` / `1` in §12, `7` / `7` in §13) — all `done`, `0` held, `0` open.
  - **Exercises:** **51 total** (`11` in §9, `14` in §10, `6` in §11, `7` in §12, `13` in §13) — **51 `done`** (**50** literal + **1** closed by coordinator ruling 2026-12-13 via counterexample + guarded repair: `Ex. 13.5` with guard `R.IsIrreducible`, see `QUEUE.md`), **0 `held`**, **0 `open`**.
  - **Combined:** **81 `done` / 0 `held` / 0 `open`** out of **81** blocks (**85 `done` / 0 `held` / 0 `open`** out of **85** lettered items).

### §9 Axiomatics (pp. 42–47)

#### §9 Main-Text Headed Results & Constructions (`Humphreys/Ch3/Axiomatics9.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 9.1** | §9.1, p. 42 | `HumphreysCh3.cartanBracket`, `HumphreysCh3.reflectingHyperplane`, `HumphreysCh3.IsHyperplane`, `HumphreysCh3.reflection`, `HumphreysCh3.reflectionEquiv`, `HumphreysCh3.reflectionLinearIsometryEquiv`, `HumphreysCh3.lemma_9_1` | `done` | Literal: uniqueness of reflection `σ = σ_α` (and hyperplane `P = P_α`) leaving finite spanning `Φ` invariant, fixing hyperplane `P`, and sending nonzero `α ∈ Φ` to `-α`. |
| **Lemma 9.2** | §9.2, p. 43 | `HumphreysCh3.NonReducedRootSystem`, `HumphreysCh3.HumphreysRootSystem`, `HumphreysCh3.HumphreysRootSystem.weylGroup`, `HumphreysCh3.HumphreysRootSystem.lemma_9_2`, `HumphreysCh3.HumphreysRootSystem.autGroup`, `HumphreysCh3.RootSystemIso`, `HumphreysCh3.corootVec`, `HumphreysCh3.HumphreysRootSystem.dual`, `HumphreysCh3.HumphreysRootSystem.toRootPairing`, `HumphreysCh3.HumphreysRootSystem.autGroupEquivMathlib`, `HumphreysCh3.HumphreysRootSystem.weylGroupEquivMathlib`, `HumphreysCh3.HumphreysRootSystem.ofSemisimpleLieAlgebra`, `HumphreysCh3.rootSystemA1`, `HumphreysCh3.rootSystemA1xA1`, `HumphreysCh3.rootSystemA2`, `HumphreysCh3.rootSystemB2`, `HumphreysCh3.rootSystemG2` | `done` | Literal: for `σ ∈ GL(E)` preserving `Φ`, `σ σ_α σ⁻¹ = σ_{σ(α)}` and `⟨σ(β), σ(α)⟩ = ⟨β, α⟩`. Includes `(R1)–(R4)`, Weyl group `W`, `Aut Φ`, `RootSystemIso`, dual `Φ^∨`, canonical Mathlib `RootPairing` and Ch. II Thm. 8.5 bridges, and rank `≤ 2` examples `A₁`, `A₁×A₁`, `A₂`, `B₂`, `G₂`. |
| **Lemma 9.4** | §9.4, p. 45 | `HumphreysCh3.HumphreysRootSystem.cartanBracket_mul_lt_four`, `HumphreysCh3.HumphreysRootSystem.table_9_4`, `HumphreysCh3.HumphreysRootSystem.lemma_9_4`, `HumphreysCh3.HumphreysRootSystem.rootStringIndices`, `HumphreysCh3.HumphreysRootSystem.rootStringR`, `HumphreysCh3.HumphreysRootSystem.rootStringQ`, `HumphreysCh3.HumphreysRootSystem.rootString_unbroken`, `HumphreysCh3.HumphreysRootSystem.rootString_sub_eq_cartanBracket`, `HumphreysCh3.HumphreysRootSystem.rootString_length_le_four` | `done` | Literal: for nonproportional `α, β ∈ Φ`, `(α, β) > 0 ⟹ α - β ∈ Φ` and `(α, β) < 0 ⟹ α + β ∈ Φ`. Includes all 7 rows of Table 1 (angles, Cartan brackets, squared-length ratios), unbroken `α`-string through `β`, `r - q = ⟨β, α⟩`, and string length `≤ 4`. |

#### §9 Exercises (`Humphreys/Ch3/Exercises9.lean`, pp. 45–47)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 9.1` | §9, p. 45 | `HumphreysCh3.exercise_9_1` | `done` | Literal: reflection `σ_α` leaving subspace `E' ≤ E` invariant implies `α ∈ E'` or `E' ≤ P_α`. |
| `Ex. 9.2` | §9, p. 46 | `HumphreysCh3.exercise_9_2` | `done` | Literal: `Φ^∨` is a root system with `W(Φ^∨) ≃* W(Φ)`, `⟨α^∨, β^∨⟩ = ⟨β, α⟩`, and explicit self-duality isomorphisms for `A₁`, `A₂`, `B₂`, `G₂`. |
| `Ex. 9.3` | §9, p. 46 | `HumphreysCh3.exercise_9_3` | `done` | Literal: order of `σ_α σ_β ∈ W` is `2, 3, 4, 6` across Table 1 angles (`⟨α, β⟩⟨β, α⟩ = 0, 1, 2, 3`). |
| `Ex. 9.4` | §9, p. 46 | `HumphreysCh3.det_reflectionEquiv`, `HumphreysCh3.rank_two_weylGroup_dihedral`, `HumphreysCh3.exercise_9_4` | `done` | Literal: Weyl groups of `A₁ × A₁`, `A₂`, `B₂`, `G₂` are dihedral of orders `4, 6, 8, 12` (`DihedralGroup 2, 3, 4, 6`), and every rank-2 root system has one of these four dihedral Weyl groups. |
| `Ex. 9.5` | §9, p. 46 | `HumphreysCh3.exercise_9_5` | `done` | Literal: explicit witnesses in `B₂` (`(α, β) = 0`) and `G₂` (`(α, β) < 0`) with `α - β ∈ Φ`. |
| `Ex. 9.6` | §9, p. 46 | `HumphreysCh3.exercise_9_6` | `done` | Literal: `W ◁ Aut Φ`. |
| `Ex. 9.7` | §9, p. 46 | `HumphreysCh3.mkSubspaceRootSystem`, `HumphreysCh3.exercise_9_7` | `done` | Literal: `E' ∩ Φ` and `Φ ∩ (ℤα + ℤβ)` are root systems in `E' = span{α, β}`, counterexample in `B₂` where they differ, and general closed symmetric nonempty `Φ' ⊆ Φ` is a root system in `span(Φ')`. |
| `Ex. 9.8` | §9, p. 46 | `HumphreysCh3.exercise_9_8` | `done` | Literal: complete root-string computation for all nonproportional pairs in `G₂`, verifying `r - q = ⟨β, α⟩`. |
| `Ex. 9.9` | §9, p. 46 | `HumphreysCh3.nonReducedBC2`, `HumphreysCh3.exercise_9_9` | `done` | Literal: non-reduced `(R1), (R3), (R4)` sets allow only multiples `±(1/2)α, ±α, ±2α`; `{α ∈ Φ | 2α ∉ Φ}` is a reduced root system; Figure 2 (`BC₂`) example. |
| `Ex. 9.10` | §9, p. 47 | `HumphreysCh3.exercise_9_10` | `done` | Literal: string symmetry identity `q(r + 1)/(β, β) = q'(r' + 1)/(α, α)` for all `α, β ∈ Φ`. |
| `Ex. 9.11` | §9, p. 47 | `HumphreysCh3.exercise_9_11` | `done` | Literal: roots of fixed squared length `c > 0` form a root system in their span, plus exact identification of all fixed-length subsystems in Figure 1 (`A₁ × A₁`, `A₂`, `B₂`, `G₂`). |

### §10 Simple Roots and Weyl Group (pp. 47–55)

#### §10 Main-Text Headed Results & Constructions (`Humphreys/Ch3/SimpleRootsWeyl10.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 10.1** | §10.1, p. 47 | `HumphreysCh3.HumphreysRootSystem.IsBase`, `HumphreysCh3.HumphreysRootSystem.toMathlibBase`, `HumphreysCh3.HumphreysRootSystem.posRoots`, `HumphreysCh3.HumphreysRootSystem.negRoots`, `HumphreysCh3.HumphreysRootSystem.rootHeight`, `HumphreysCh3.HumphreysRootSystem.rootOrder`, `HumphreysCh3.HumphreysRootSystem.lemma_10_1` | `done` | Literal: for base `Δ` and distinct `α, β ∈ Δ`, `(α, β) ≤ 0` and `α - β ∉ Φ`. |
| **Theorem 10.1** | §10.1, p. 48 | `HumphreysCh3.HumphreysRootSystem.theorem_10_1` | `done` | Literal: every root system `Φ` has a base. |
| **Theorem' 10.1** | §10.1, p. 48 | `HumphreysCh3.HumphreysRootSystem.IsRegular`, `HumphreysCh3.HumphreysRootSystem.IsSingular`, `HumphreysCh3.HumphreysRootSystem.posRootsOf`, `HumphreysCh3.HumphreysRootSystem.IsIndecomposable`, `HumphreysCh3.HumphreysRootSystem.baseOfRegular`, `HumphreysCh3.HumphreysRootSystem.weylChamber`, `HumphreysCh3.HumphreysRootSystem.weylChamber_eq_connectedComponentIn`, `HumphreysCh3.HumphreysRootSystem.fundamentalWeylChamber`, `HumphreysCh3.HumphreysRootSystem.isBase_baseOfRegular`, `HumphreysCh3.HumphreysRootSystem.theorem_10_1_prime` | `done` | Literal: for regular `γ ∈ E`, indecomposable roots `Δ(γ)` in `Φ⁺(γ)` form a base; every base has the form `Δ(γ)`; Weyl chambers (= connected components of `E \ ⋃ P_α`) biject with bases via `C(Δ)`; `W`-equivariance of `Δ(γ)` and `C(Δ)`. |
| **Lemma 10.2A** | §10.2, p. 50 | `HumphreysCh3.HumphreysRootSystem.lemma_10_2A` | `done` | Literal: if `α ∈ Φ⁺ \ Δ`, then `α - β ∈ Φ⁺` for some `β ∈ Δ`. |
| **Corollary 10.2A** | §10.2, p. 50 | `HumphreysCh3.HumphreysRootSystem.corollary_10_2A` | `done` | Literal: each `β ∈ Φ⁺` is a sum `α₁ + … + α_k` (`α_i ∈ Δ`) with every partial sum a positive root. |
| **Lemma 10.2B** | §10.2, p. 50 | `HumphreysCh3.HumphreysRootSystem.lemma_10_2B` | `done` | Literal: for `α ∈ Δ`, `σ_α` permutes `Φ⁺ \ {α}` and sends `α ↦ -α`. |
| **Corollary 10.2B** | §10.2, p. 50 | `HumphreysCh3.HumphreysRootSystem.weylVector`, `HumphreysCh3.HumphreysRootSystem.corollary_10_2B` | `done` | Literal: for `δ = (1/2) ∑_{β > 0} β` and `α ∈ Δ`, `σ_α(δ) = δ - α` (and `⟨δ, α⟩ = 1`). |
| **Lemma 10.2C** | §10.2, p. 50 | `HumphreysCh3.HumphreysRootSystem.simpleWordProd`, `HumphreysCh3.HumphreysRootSystem.lemma_10_2C` | `done` | Literal: exchange condition `σ_1 … σ_{t-1}(α_t) ∈ Φ⁻ ⟹ ∃ s < t - 1, σ_1 … σ_t = σ_1 … \widehat{σ_s} … σ_{t-1}`. |
| **Corollary 10.2C** | §10.2, p. 50 | `HumphreysCh3.HumphreysRootSystem.corollary_10_2C` | `done` | Literal (with `l ≠ []`, i.e., `t ≥ 1`, implicit in Humphreys's reference to `α_t`): reduced expression `σ = σ_1 … σ_t` satisfies `σ(α_t) ∈ Φ⁻`. |
| **Theorem 10.3(a)–(e)** | §10.3, p. 51 | `HumphreysCh3.HumphreysRootSystem.theorem_10_3` | `done` | Literal (all 5 parts `(a)–(e)`): `(a)` `W` transitive on Weyl chambers, `(b)` transitive on bases, `(c)` every root `W`-conjugate to a simple root, `(d)` `W` generated by `{σ_α | α ∈ Δ}`, `(e)` simply transitive on bases (`σ(Δ) = Δ ⟹ σ = 1`). |
| **Lemma 10.3A** | §10.3, p. 52 | `HumphreysCh3.HumphreysRootSystem.weylLength`, `HumphreysCh3.HumphreysRootSystem.negPosCount`, `HumphreysCh3.HumphreysRootSystem.lemma_10_3A` | `done` | Literal: `ℓ(σ) = n(σ)` for all `σ ∈ W`. |
| **Lemma 10.3B** | §10.3, p. 52 | `HumphreysCh3.HumphreysRootSystem.closedFundamentalWeylChamber`, `HumphreysCh3.HumphreysRootSystem.closure_fundamentalWeylChamber`, `HumphreysCh3.HumphreysRootSystem.lemma_10_3B` | `done` | Literal: topological closure `\overline{C(Δ)} = {x | ∀ α ∈ Δ, (x, α) ≥ 0}`; if `λ, μ ∈ \overline{C(Δ)}` and `σ λ = μ`, then `σ` is a product of simple reflections fixing `λ` (and `λ = μ`). |
| **Lemma 10.4A** | §10.4, p. 52 | `HumphreysCh3.HumphreysRootSystem.IsIrreducible`, `HumphreysCh3.HumphreysRootSystem.isIrreducible_iff_mathlib`, `HumphreysCh3.HumphreysRootSystem.isIrreducible_iff_base`, `HumphreysCh3.HumphreysRootSystem.lemma_10_4A` | `done` | Literal (`IsIrreducible` includes `Φ.Nonempty`, excluding empty rank-0 root systems and matching Mathlib `RootPairing.IsIrreducible`): unique maximal root `β` with strict max height, `(β, α) ≥ 0`, `(β, α) > 0` for some `α ∈ Δ`, and all simple coefficients `k_α > 0`. |
| **Lemma 10.4B** | §10.4, p. 53 | `HumphreysCh3.HumphreysRootSystem.lemma_10_4B` | `done` | Literal: irreducible `Φ ⟹ W` acts irreducibly on `E` (and `W · α` spans `E`). |
| **Lemma 10.4C** | §10.4, p. 53 | `HumphreysCh3.HumphreysRootSystem.lemma_10_4C` | `done` | Literal: irreducible `Φ` has at most two root lengths, and equal-length roots are `W`-conjugate. |
| **Lemma 10.4D** | §10.4, p. 53 | `HumphreysCh3.HumphreysRootSystem.lemma_10_4D` | `done` | Literal: the unique maximal root `β` of Lemma 10.4A is long (`‖α‖ ≤ ‖β‖` for all `α ∈ Φ`). |

#### §10 Exercises (`Humphreys/Ch3/Exercises10.lean`, pp. 54–55)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 10.1` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.exercise_10_1` | `done` | Literal: `Δ^∨ = {α^∨ | α ∈ Δ}` is a base of `Φ^∨` with identical Weyl chambers. |
| `Ex. 10.2` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.parabolicRootSystem`, `HumphreysCh3.HumphreysRootSystem.parabolicRootSystem_isBase`, `HumphreysCh3.HumphreysRootSystem.exercise_10_2` | `done` | Literal: general parabolic subsystem `(span_ℤ Δ') ∩ Φ` in `span_ℝ Δ'` for any `Δ' ⊆ Δ` with base `Δ'` and rank `|Δ'|`, plus rank-2 specialization `(ℤα + ℤβ) ∩ Φ`. |
| `Ex. 10.3` | §10, p. 54 | `HumphreysCh3.RootSystemIso.ofMathlibEquiv`, `HumphreysCh3.isoOfBaseCartanBracketEq`, `HumphreysCh3.HumphreysRootSystem.exercise_10_3` | `done` | Literal: every rank-2 root system is isomorphic to one of `A₁ × A₁`, `A₂`, `B₂`, `G₂`. |
| `Ex. 10.4` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.exercise_10_4` | `done` | Literal: direct verification of Corollary 10.2A for `G₂` on all 6 positive roots. |
| `Ex. 10.5` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.exercise_10_5` | `done` | Literal: length parity `l.length ≡ ℓ(simpleWordProd l) [MOD 2]`. |
| `Ex. 10.6` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.weylSign`, `HumphreysCh3.HumphreysRootSystem.exercise_10_6` | `done` | Literal: `sn(σ) = (-1)^{ℓ(σ)}` is a group homomorphism `W →* ℤˣ`, and `W(A₂) ≃* S₃`. |
| `Ex. 10.7` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.exercise_10_7` | `done` | Literal: intersection of positive open half-spaces of any basis of `E` is nonempty. |
| `Ex. 10.8` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.exercise_10_8` | `done` | Literal: canonical embedding `W_{αβ} ↪ W` preserves Coxeter length `ℓ_{αβ}(w) = ℓ(ι(w))`. |
| `Ex. 10.9` | §10, p. 54 | `HumphreysCh3.HumphreysRootSystem.exercise_10_9` | `done` | Literal: unique longest element `w₀ ∈ W` sending `Φ⁺` to `Φ⁻`, `w₀² = 1`, `ℓ(w₀) = |Φ⁺|` (strict maximum), and every expression for `w₀` uses every `α ∈ Δ`. |
| `Ex. 10.10` | §10, p. 54 | `HumphreysCh3.exists_mem_subspace_not_mem_finset`, `HumphreysCh3.HumphreysRootSystem.exercise_10_10` | `done` | Literal (`lam = 0 ∨ ∃ c, ∃ α ∈ Φ, lam = c • α` handles the vacuous rank-0 case cleanly alongside all `rank ≥ 1` systems): either `λ` is a scalar multiple of a root (or 0) or `∃ σ ∈ W` with mixed-sign integer simple coordinates for `σ λ`. |
| `Ex. 10.11` | §10, p. 55 | `HumphreysCh3.HumphreysRootSystem.exercise_10_11` | `done` | Literal: irreducible `Φ ⟹ Φ^∨` irreducible, equal-length duality `Φ^∨ ≃ Φ`, two-length duality swapping long ↔ short, and unique maximal short root `β_s` relative to `≺`. |
| `Ex. 10.12` | §10, p. 55 | `HumphreysCh3.HumphreysRootSystem.exercise_10_12` | `done` | Literal: `λ ∈ C(Δ)` and `σ λ = λ ⟹ σ = 1`. |
| `Ex. 10.13` | §10, p. 55 | `HumphreysCh3.HumphreysRootSystem.exercise_10_13` | `done` | Literal: the only reflections in `W` are `σ_α` (`α ∈ Φ`). |
| `Ex. 10.14` | §10, p. 55 | `HumphreysCh3.HumphreysRootSystem.exercise_10_14` | `done` | Literal: every point of `E` is `W`-conjugate to a point in `\overline{C(Δ)}`. |

### §11 Classification (pp. 55–63)

#### §11 Main-Text Headed Results & Constructions (`Humphreys/Ch3/Classification11.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Proposition 11.1** | §11.1, p. 55 | `HumphreysCh3.HumphreysRootSystem.orderedCartanMatrix`, `HumphreysCh3.HumphreysRootSystem.proposition_11_1`, `HumphreysCh3.HumphreysRootSystem.coxeterEdgeCount`, `HumphreysCh3.HumphreysRootSystem.coxeterGraph`, `HumphreysCh3.HumphreysRootSystem.dynkinArrow`, `HumphreysCh3.HumphreysRootSystem.dynkinDiagram_determines_cartanBracket` | `done` | Literal: matching Cartan matrices `⟨α_i, α_j⟩ = ⟨α'_i, α'_j⟩` extend uniquely to a root system isomorphism `ϕ : Φ ≃ Φ'`; plus §11.2 Coxeter graphs, Dynkin diagrams, and unique recovery of Cartan integers. |
| **Proposition 11.3** | §11.3, p. 57 | `HumphreysCh3.HumphreysRootSystem.isIrreducible_iff_coxeterGraph_connected`, `HumphreysCh3.HumphreysRootSystem.componentBase`, `HumphreysCh3.HumphreysRootSystem.componentSubspace`, `HumphreysCh3.HumphreysRootSystem.componentRootSystem`, `HumphreysCh3.HumphreysRootSystem.proposition_11_3` | `done` | Literal: `Φ` is irreducible iff its Coxeter graph is connected, and decomposes uniquely into irreducible components `Φ_c` in pairwise-orthogonal subspaces `E_c` with internal direct sum `E = ⨁_c E_c`. |
| **Theorem 11.4** | §11.4, pp. 57–63 | `HumphreysCh3.HumphreysRootSystem.theorem_11_4`, `HumphreysCh3.HumphreysRootSystem.dynkinType`, `HumphreysCh3.HumphreysRootSystem.dynkinType_valid`, `HumphreysCh3.HumphreysRootSystem.dynkinType_spec`, `HumphreysCh3.HumphreysRootSystem.dynkinType_eq_iff`, `HumphreysCh3.HumphreysRootSystem.dynkinType_rank_eq`, `HumphreysCh3.HumphreysRootSystem.nonempty_iso_iff_dynkinType_eq` | `done` | Literal (reusing `TauCeti.existsUnique_dynkinType`): every irreducible root system has a unique valid Dynkin type (`A_ℓ (ℓ ≥ 1)`, `B_ℓ (ℓ ≥ 2)`, `C_ℓ (ℓ ≥ 3)`, `D_ℓ (ℓ ≥ 4)`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`) with Table 1 Cartan matrix; two irreducibles are isomorphic iff their Dynkin types coincide. |

#### §11 Exercises (`Humphreys/Ch3/Classification11.lean`, p. 63)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 11.1` | §11, p. 63 | `HumphreysCh3.exercise_11_1` | `done` | Literal: verification of all 9 Table 1 Cartan matrices (`A_ℓ, B_ℓ, C_ℓ, D_ℓ, E₆, E₇, E₈, F₄, G₂`) against the Dynkin diagrams. |
| `Ex. 11.2` | §11, p. 63 | `HumphreysCh3.det_prependPath`, `HumphreysCh3.det_cartanMatrix_A`, `HumphreysCh3.det_cartanMatrix_B`, `HumphreysCh3.det_cartanMatrix_C`, `HumphreysCh3.det_cartanMatrix_D`, `HumphreysCh3.exercise_11_2` | `done` | Literal: Cartan matrix determinants `A_ℓ: ℓ+1`; `B_ℓ, C_ℓ, E₇: 2`; `D_ℓ: 4`; `E₆: 3`; `E₈, F₄, G₂: 1`. |
| `Ex. 11.3` | §11, p. 63 | `HumphreysCh3.vec3`, `HumphreysCh3.c3Coords`, `HumphreysCh3.rootSystemC3`, `HumphreysCh3.exercise_11_3` | `done` | Literal: explicit positive-root and full-root enumeration for `G₂` (6 positive, 12 total) and `C₃` (9 positive, 18 total, with exact Table 1 Cartan matrix). |
| `Ex. 11.4` | §11, p. 63 | `HumphreysCh3.exercise_11_4` | `done` | Literal: `W(Φ) ≃* Π_c W(Φ_c)` across irreducible components. |
| `Ex. 11.5` | §11, p. 63 | `HumphreysCh3.exercise_11_5` | `done` | Literal: every irreducible root system is self-dual (`A_ℓ, B₂, D_ℓ, E₆, E₇, E₈, F₄, G₂`) except `B_ℓ` and `C_ℓ` (`ℓ ≥ 3`), which are mutually dual and non-isomorphic. |
| `Ex. 11.6` | §11, p. 63 | `HumphreysCh3.exercise_11_6` | `done` | Literal: Dynkin-diagram inclusion `Δ₁ ↪ Δ₂` induces injective linear map `ϕ : E₁ →ₗ[ℝ] E₂` with `ϕ '' Φ₁ = Φ₂ ∩ range ϕ` preserving Cartan brackets, plus explicit `E₆ ↪ E₇ ↪ E₈` principal submatrix embeddings. |

### §12 Construction of Root Systems and Automorphisms (pp. 63–67)

#### §12 Main-Text Headed Results & Constructions (`Humphreys/Ch3/Classical12.lean`, `Humphreys/Ch3/Constructions12.lean`, `Humphreys/Ch3/Automorphisms12.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Theorem 12.1** | §12.1–12.2, pp. 63–66 | `HumphreysCh3.rootSystemA`, `HumphreysCh3.rootSystemB`, `HumphreysCh3.rootSystemC`, `HumphreysCh3.rootSystemD`, `HumphreysCh3.rootSystemE8`, `HumphreysCh3.rootSystemE7`, `HumphreysCh3.rootSystemE6`, `HumphreysCh3.rootSystemF4`, `HumphreysCh3.rootSystemG2_R3`, `HumphreysCh3.theorem_12_1`, `HumphreysCh3.HumphreysRootSystem.diagramAutGroup`, `HumphreysCh3.HumphreysRootSystem.autGroup_semidirect_weylGroup`, `HumphreysCh3.table_12_2` | `done` | Literal: explicit Euclidean realizations for all 9 irreducible Dynkin types (`A_ℓ (ℓ ≥ 1)`, `B_ℓ (ℓ ≥ 2)`, `C_ℓ (ℓ ≥ 3)`, `D_ℓ (ℓ ≥ 4)`, `E₆, E₇, E₈, F₄, G₂`), plus §12.2 `Aut Φ = W ⋊ Γ`, `Γ ≃* Aut(Dynkin diagram)`, and Table 1 (`|Φ⁺|`, `|W|`, `Γ`, Weyl group structure). **Prose-level erratum note (§12.1, p. 65):** in the `E₈` construction, printed p. 65 writes `I'' = {∑ c_i ε_i ∈ I' | c + ∑ c_i ∈ 2ℤ}` with an extraneous `c`, contradicting the next two sentences and `α₁ = ½(ε₁ + ε₈) - ½(ε₂ + … + ε₇)`; Theorem 12.1 itself holds literally with the intended even-coordinate-sum lattice `{v ∈ I' | ∃ k : ℤ, ∑ v_i = 2k}`. |

#### §12 Exercises (`Humphreys/Ch3/Constructions12.lean`, `Humphreys/Ch3/Exercises12.lean`, pp. 66–67)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 12.1` | §12, p. 66 | `HumphreysCh3.exercise_12_1` | `done` | Literal: verifies all §12.1 constructions `A–G` (lattices, integrality, bases, Table 1 Cartan matrices, irreducibility, and exact root counts). |
| `Ex. 12.2` | §12, p. 66 | `HumphreysCh3.exercise_12_2` | `done` | Literal: verifies Table 2 (unique highest long root `β` and, for two-length systems `B_ℓ, C_ℓ, F₄, G₂`, unique highest short root `β_s`) for all 9 irreducible types `A_ℓ–G₂`. |
| `Ex. 12.3` | §12, p. 66 | `HumphreysCh3.nonReducedBC`, `HumphreysCh3.exercise_12_3` | `done` | Literal: every irreducible non-reduced `(R1), (R3), (R4)` root system is isomorphic to `BC_n` (`n ≥ 1`), the union of `B_n` and `C_n` (with `BC_1 = {±ε₁, ±2ε₁}`). |
| `Ex. 12.4` | §12, p. 67 | `HumphreysCh3.exercise_12_4` | `done` | Literal: long roots of `G₂` form an irreducible root system of type `A₂` in `E`. |
| `Ex. 12.5` | §12, p. 67 | `HumphreysCh3.exercise_12_5` | `done` | Literal: `{v ∈ ℤ^ℓ | ‖v‖² ∈ {2, 4}}` equals `C_ℓ` for `ℓ = 2, 3` and strictly contains `C_ℓ` for `ℓ ≥ 4` (witness `ε₁ + ε₂ + ε₃ + ε₄`). |
| `Ex. 12.6` | §12, p. 67 | `HumphreysCh3.negEquiv`, `HumphreysCh3.exercise_12_6` | `done` | Literal: `-1 ∈ Aut Φ` for every root system, and for irreducible `Φ`, `-1 ∈ W` iff `Φ` has type `A₁, B_ℓ, C_ℓ, D_ℓ (ℓ even), E₇, E₈, F₄, G₂`. |
| `Ex. 12.7` | §12, p. 67 | `HumphreysCh3.HumphreysRootSystem.componentPermHom`, `HumphreysCh3.HumphreysRootSystem.exercise_12_7` | `done` | Literal: for arbitrary (possibly reducible) `Φ`, `Aut Φ ≃* W ⋊ Γ`, `W ≃* Π_c W_c`, `Γ` permutes isomorphic components surjectively onto isomorphism-preserving permutations of `C`, with kernel `≃* Π_c Γ_c`. |

### §13 Abstract Theory of Weights (pp. 67–72)

#### §13 Main-Text Headed Results & Constructions (`Humphreys/Ch3/Weights13.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 13.2A** | §13.1–13.2, pp. 67–69 | `HumphreysCh3.HumphreysRootSystem.weightLattice`, `HumphreysCh3.HumphreysRootSystem.rootLattice`, `HumphreysCh3.HumphreysRootSystem.IsDominantWeight`, `HumphreysCh3.HumphreysRootSystem.IsStronglyDominantWeight`, `HumphreysCh3.HumphreysRootSystem.fundamentalWeight`, `HumphreysCh3.HumphreysRootSystem.weightLatticeBasis`, `HumphreysCh3.HumphreysRootSystem.rootLatticeBasis`, `HumphreysCh3.HumphreysRootSystem.fundamentalGroup`, `HumphreysCh3.HumphreysRootSystem.card_fundamentalGroup_eq_natAbs_det`, `HumphreysCh3.HumphreysRootSystem.card_fundamentalGroup_of_isIrreducible`, `HumphreysCh3.HumphreysRootSystem.lemma_13_2A`, `HumphreysCh3.table_13_1` | `done` | Literal: each weight is `W`-conjugate to a unique dominant weight; dominant `λ ⟹ σ λ ≺ λ`; strongly dominant `λ ⟹ σ λ = λ ↔ σ = 1`. Includes all §13.1 definitions (`Λ`, `Λ_r`, `Λ⁺`, `λ_i`, `|Λ / Λ_r| = |det C|`, orders for all 9 irreducible types) and §13.2 Table 1 (`table_13_1`). |
| **Lemma 13.2B** | §13.2, p. 70 | `HumphreysCh3.HumphreysRootSystem.lemma_13_2B` | `done` | Literal: for `λ ∈ Λ⁺`, `{μ ∈ Λ⁺ | μ ≺ λ}` is finite. |
| **Lemma 13.3A** | §13.3, p. 70 | `HumphreysCh3.HumphreysRootSystem.lemma_13_3A` | `done` | Literal: `δ = ∑_{j} λ_j` is strongly dominant. |
| **Lemma 13.3B** | §13.3, p. 70 | `HumphreysCh3.HumphreysRootSystem.lemma_13_3B` | `done` | Literal: for `μ ∈ Λ⁺` and `ν = σ⁻¹ μ`, `(ν + δ, ν + δ) ≤ (μ + δ, μ + δ)` with equality iff `ν = μ`. |
| **Lemma 13.4A** | §13.4, p. 70 | `HumphreysCh3.HumphreysRootSystem.IsSaturated`, `HumphreysCh3.HumphreysRootSystem.IsSaturated.weylGroup_invariant`, `HumphreysCh3.HumphreysRootSystem.HasHighestWeight`, `HumphreysCh3.HumphreysRootSystem.isSaturated_singleton_zero`, `HumphreysCh3.HumphreysRootSystem.isSaturated_roots_union_zero`, `HumphreysCh3.HumphreysRootSystem.lemma_13_4A` | `done` | Literal: a saturated set of weights with highest weight `λ` is finite (plus `W`-invariance and `{0}`, `Φ ∪ {0}` examples). |
| **Lemma 13.4B** | §13.4, p. 70 | `HumphreysCh3.HumphreysRootSystem.lemma_13_4B` | `done` | Literal: saturated `Π` with highest weight `λ` contains every `μ ∈ Λ⁺` with `μ ≺ λ` (and equals `⋃_{μ ∈ Λ⁺, μ ≺ λ} W · μ`). |
| **Lemma 13.4C** | §13.4, p. 71 | `HumphreysCh3.HumphreysRootSystem.lemma_13_4C` | `done` | Literal: for saturated `Π` with highest weight `λ` and `μ ∈ Π`, `(μ + δ, μ + δ) ≤ (λ + δ, λ + δ)` with equality iff `μ = λ`. |

#### §13 Exercises (`Humphreys/Ch3/Exercises13.lean`, pp. 71–72)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 13.1` | §13, p. 71 | `HumphreysCh3.HumphreysRootSystem.exercise_13_1` | `done` | Literal: component decomposition `Λ ≃+ Π_c Λ_c`, `λ ∈ Λ⁺ ↔ ∀ c, λ_c ∈ Λ_c⁺`, and strongly dominant equivalence across irreducible components. |
| `Ex. 13.2` | §13, p. 71 | `HumphreysCh3.exercise_13_2` | `done` | Literal: explicit `A₂` witness (`λ = -λ₀ + 2 λ₁ ∉ Λ⁺`, `α = α₁ ∈ Δ`, `λ - α = 0 ∈ Λ⁺`). |
| `Ex. 13.3` | §13, p. 71 | `HumphreysCh3.exercise_13_3` | `done` | Literal: packages verification of all 9 entries of Table 1 (`A_ℓ`–`G₂`, including `F₄`). |
| `Ex. 13.4` | §13, p. 71 | `HumphreysCh3.HumphreysRootSystem.fundamentalGroupEquivZModA`, `HumphreysCh3.HumphreysRootSystem.fundamentalGroupEquivZMod4D`, `HumphreysCh3.HumphreysRootSystem.fundamentalGroupEquivKleinD`, `HumphreysCh3.exercise_13_4` | `done` | Literal: explicit additive group isomorphisms `Λ / Λ_r(A_ℓ) ≃+ ZMod (ℓ + 1)` and `Λ / Λ_r(D_ℓ) ≃+ ZMod 4` (`ℓ` odd) or `ZMod 2 × ZMod 2` (`ℓ` even). |
| `Ex. 13.5` | §13, p. 71 | `HumphreysCh3.HumphreysRootSystem.exercise_13_5_weyl_invariant`, `HumphreysCh3.HumphreysRootSystem.autToFundamentalGroupAut`, `HumphreysCh3.HumphreysRootSystem.autQuotToFundamentalGroupAut`, `HumphreysCh3.rootSystemG2xG2`, `HumphreysCh3.exercise_13_5_counterexample`, `HumphreysCh3.HumphreysRootSystem.exercise_13_5_injective_repaired`, `HumphreysCh3.HumphreysRootSystem.exercise_13_5_neg_one_iff` | `done` | **Closed by coordinator ruling 2026-12-13 (`QUEUE.md`):** Printed statement omits irreducibility and claims `φ : Aut Φ / W → Aut(Λ / Λ_r)` is injective for arbitrary `Φ`. Counterexample proved on `Φ = G₂ × G₂` (`exercise_13_5_counterexample`: `|Λ / Λ_r| = 1` while the factor swap lies in `Aut Φ \ W`). `W`-invariance of intermediate lattices (`exercise_13_5_weyl_invariant`), construction of `φ` (`autQuotToFundamentalGroupAut`), repaired injectivity under explicit guard `R.IsIrreducible` (`exercise_13_5_injective_repaired`), and `-1 ∈ W ↔ 2 • Λ ≤ Λ_r` + irreducible classification (`exercise_13_5_neg_one_iff`) are all kernel-proved. |
| `Ex. 13.6` | §13, p. 72 | `HumphreysCh3.HumphreysRootSystem.exercise_13_6` | `done` | Literal: dominant roots of irreducible `Φ` are precisely `{β}` (equal-length) or `{β_L, β_S}` (two lengths). |
| `Ex. 13.7` | §13, p. 72 | `HumphreysCh3.exercise_13_7` | `done` | Literal: the dual basis of an obtuse basis of Euclidean `E` is acute (`∀ i j, 0 ≤ ⟪bDual i, bDual j⟫`). |
| `Ex. 13.8` | §13, p. 72 | `HumphreysCh3.HumphreysRootSystem.fundamentalWeight_nonneg_rat_coords`, `HumphreysCh3.HumphreysRootSystem.exercise_13_8` | `done` | Literal: for irreducible `Φ`, every fundamental weight `λ_α` expands in `Δ` with strictly positive rational coefficients `q_{αβ} ∈ ℚ_{>0}` (proved conceptually from `Ex. 13.7` without Table 1). |
| `Ex. 13.9` | §13, p. 72 | `HumphreysCh3.HumphreysRootSystem.exercise_13_9` | `done` | Literal: for `λ ∈ Λ⁺`, `σ(λ + δ) - δ ∈ Λ⁺ ↔ σ = 1`. |
| `Ex. 13.10` | §13, p. 72 | `HumphreysCh3.HumphreysRootSystem.saturatedSetOf`, `HumphreysCh3.HumphreysRootSystem.exercise_13_10` | `done` | Literal: for `λ ∈ Λ⁺`, `⋃_{μ ∈ Λ⁺, μ ≺ λ} W · μ` is saturated with highest weight `λ`. |
| `Ex. 13.11` | §13, p. 72 | `HumphreysCh3.HumphreysRootSystem.exercise_13_11` | `done` | Literal: every `S ⊆ Λ` has a unique smallest saturated superset, finite whenever `S` is finite. |
| `Ex. 13.12` | §13, p. 72 | `HumphreysCh3.exercise_13_12` | `done` | Literal: explicit `W`-actions on `λ₀, λ₁` and exact dominant-weight posets below `λ₀ + 3 λ₁` in `A₂` (4 dominant weights) and `λ₀ + 2 λ₁` in `G₂` (10 dominant weights). |
| `Ex. 13.13` | §13, p. 72 | `HumphreysCh3.HumphreysRootSystem.IsMinimalWeight`, `HumphreysCh3.HumphreysRootSystem.exercise_13_13_equiv`, `HumphreysCh3.HumphreysRootSystem.exercise_13_13_unique_per_coset`, `HumphreysCh3.HumphreysRootSystem.isMinimalWeight_fundamentalWeight_iff_dual_highestRoot_coeff_eq_one`, `HumphreysCh3.isMinimalWeight_of_iso`, `HumphreysCh3.exercise_13_13_classification` | `done` | Literal: equivalence of minimal dominant weights, saturated `W`-orbits, and `⟨λ, α⟩ ∈ {-1, 0, 1}`; unique minimal weight in every `Λ_r`-coset; complete classification of nonzero minimal weights across all 9 irreducible types (`A_ℓ: all λ_i`, `B_ℓ: {λ_{ℓ-1}}`, `C_ℓ: {λ₀}`, `D_ℓ: {λ₀, λ_{ℓ-2}, λ_{ℓ-1}}`, `E₆: {λ₀, λ₅}`, `E₇: {λ₆}`, `E₈/F₄/G₂: ∅`). |

## Chapter IV — Isomorphism and Conjugacy Theorems (§§14–16, pp. 73–88)

- **Standing conventions in Chapter IV:**
  - **§14 (pp. 73–78):** Returns to Chapter II's standing setup: $\mathsf{F}$ is an algebraically closed field of characteristic $0$, $L$ is a finite-dimensional semisimple Lie algebra over $\mathsf{F}$ (nonzero where root-system base/order-2 claims invoke §8), $H$ a maximal toral subalgebra, $\Phi \subset H^*$ its root system.
  - **§15 (pp. 78–81):** $L$ is an arbitrary finite-dimensional Lie algebra over an algebraically closed field $\mathsf{F}$ of **arbitrary characteristic**, except where otherwise specified (`char F = 0` in `Lem. 15.1` final clause, `Cor. 15.3`, `Ex. 15.2`, `Ex. 15.3`, `Ex. 15.6`; `|F| > dim L` in `Ex. 15.5`).
  - **§16 (pp. 81–88):** $\mathsf{F}$ is algebraically closed of characteristic $0$, and $L$ is an arbitrary finite-dimensional Lie algebra over $\mathsf{F}$ (semisimple where specified).
- **Node counts (enumerated against `humphreys-uci.pdf`, 3rd printing revised 1980, PDF pp. 85–100 = printed pp. 73–88):**
  - **Main-text headed results:** **19 done, 0 held, 0 open** out of 19 blocks (5 in §14, 7 in §15, 7 in §16).
  - **Exercises:** **21 done, 0 held, 0 open** out of 21 (7 in §14, 6 in §15, 8 in §16).
  - **Combined:** **40 done, 0 held, 0 open** out of 40 blocks. The additional §16.5 semidirect product claim is proved separately.

### §14 Isomorphism Theorem (pp. 73–78)

#### §14 Main-Text Headed Results & Constructions (`Humphreys/Ch4/IsomorphismTheorem14.lean`, `Humphreys/Ch4/ChevalleyInvolution14_3.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Proposition 14.1** | §14.1, p. 73 | `HumphreysCh4.lieRootSystem`, `HumphreysCh4.proposition_14_1` | `done` | Literal: for simple `L` and maximal toral `H`, the §8.5 Euclidean root system `Φ ⊂ E` (`lieRootSystem H hH`, ℚ-form of `H*` extended to ℝ with the Killing-dual inner product) is irreducible; also proved for Mathlib's `IsKilling.rootSystem H`. |
| **Corollary 14.1** | §14.1, p. 74 | `HumphreysCh4.corollary_14_1` | `done` | Literal: for semisimple `L = L₁ ⊕ … ⊕ L_t` (simple ideals, internal direct sum), each `H_i = H ∩ L_i` is maximal toral in `L_i`, `H = ⨁ H_i`, and `Φ_i = {α | L_α ⊆ L_i}` are nonempty, pairwise orthogonal, cover `Φ`, span `E = ⨁ E_i`, and each is identified with the irreducible root system of `(L_i, H_i)`. |
| **Proposition 14.2** | §14.2, p. 74 | `HumphreysCh4.proposition_14_2` | `done` | Literal: `L` is generated by `{L_α, L_{-α} | α ∈ Δ}` and by any nonzero `x_α ∈ L_α`, `y_α ∈ L_{-α}` (`α ∈ Δ`). |
| **Theorem 14.2 (Isomorphism Theorem)** | §14.2, p. 75 | `HumphreysCh4.inducedRootEquiv`, `HumphreysCh4.inducedCartanEquiv`, `HumphreysCh4.theorem_14_2`, `HumphreysCh4.theorem_14_2_semisimple`, `HumphreysCh4.isoDiagSubalgebra`, `HumphreysCh4.isoMaxRootSubspace`, `HumphreysCh4.isoDiagSubalgebra_eq_graph` | `done` | Literal statement (simple `L, L'`; root-system isomorphism `Φ ≃ Φ'` inducing `π : H ≃ H'` via the Killing form; base `Δ`; arbitrary nonzero `x_α`, `x'_{α'}` ⟹ `∃!` isomorphism `L ≃ L'` extending `π` and `x_α ↦ x'_{α'}`). **Proof-route delta (named):** existence is proved through the Serre-presentation isomorphism (TauCeti `Presentation.Serre`) for semisimple `L` (`theorem_14_2_semisimple`, which is also `Ex. 14.1`) rather than Winter's `D`/`M` argument; Humphreys's `D` and `M` are defined (`isoDiagSubalgebra`, `isoMaxRootSubspace`) and `D` is proved to be the graph of `π`. |
| **Proposition 14.3** | §14.3, p. 77 | `Humphreys14_3.exists_chevalleyInvolution_of_base`, `Humphreys14_3.chevalleyInvolution_unique_of_base`, `Humphreys14_3.existsUnique_chevalleyInvolution_of_lieBasis`, `HumphreysCh4.proposition_14_3`, `HumphreysCh4.rootWeylAut`, `HumphreysCh4.rootWeylAut_mem_intLieAlgebra`, `HumphreysCh4.rootWeylAut_apply_cartan`, `HumphreysCh4.rootWeylAut_map_rootSpace` | `done` | Literal (plus uniqueness): Chevalley involution `σ` with `σ² = 1`, `σ ≠ 1` when `Nontrivial L`, `σ(x_α) = -y_α`, `σ(y_α) = -x_α` (`α ∈ Δ`), `σ|_H = -1` (`PIN-CHEVALLEY-14-3`, PR #121, re-exported in the §14 `IsMaximalToral` interface as `proposition_14_3`). §14.3 prose: `τ_α = exp ad x_α · exp ad(-y_α) · exp ad x_α ∈ Int L` agrees with `σ_α` on `H` and sends `L_β` to `L_{σ_α β}`. |

#### §14 Exercises (`Humphreys/Ch4/Exercises14.lean`, pp. 77–78)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 14.1` | §14, p. 77 | `HumphreysCh4.exercise_14_1` | `done` | Literal: Theorem 14.2 for semisimple `L, L'` (`∃!` isomorphism extending `π : H ≃ H'` and `x_α ↦ x'_{α'}`). |
| `Ex. 14.2` | §14, p. 77 | `HumphreysCh4.exercise_14_2` | `done` | Literal: any two maximal toral `H, H' ≤ sl(2, F)` satisfy `π(H) = H'` for some `π ∈ Aut sl(2, F)`. |
| `Ex. 14.3` | §14, p. 77 | `HumphreysCh4.exercise_14_3` | `done` | Literal: for simple `L, L'` there are a maximal root `β` and nonzero `x ∈ L_β`, `x' ∈ L'_{β'}` with `M = D` (`isoMaxRootSubspace = isoDiagSubalgebra`). |
| `Ex. 14.4` | §14, p. 77 | `HumphreysCh4.exercise_14_4` | `done` | Answer **no**, proved: for any involution `σ` with `σ|_H = -1` (in particular the Chevalley involution) and every root `α`, some `x_α, y_α` with `[x_α, y_α] = h_α` has `σ(x_α) ≠ -y_α` (rescaling `x_α ↦ t x_α`, `y_α ↦ t⁻¹ y_α`); a normalized pair with `σ(x_α) = -y_α`, `σ(y_α) = -x_α` always exists. |
| `Ex. 14.5` | §14, p. 77 | `HumphreysCh4.exercise_14_5` | `done` | Literal: in `sl(3, F)`, `τ₁² = conj(diag(-1,-1,1))`, `τ₂² = conj(diag(1,-1,-1))` computed explicitly; `G = ⟨τ₁, τ₂⟩ ≤ Int L` surjects onto `S₃` with kernel of order `≥ 4`, so `|G| ≥ 24 > 6` and `G ≄ S₃`. |
| `Ex. 14.6` | §14, p. 77 | `HumphreysCh4.diagramAutToIso`, `HumphreysCh4.exercise_14_6` | `done` | Literal: injective homomorphism `Γ(Φ) = diagramAutGroup →* Aut L` via Theorem 14.2 (acting on `H` by the induced map and permuting the chosen `x_α`), with image `Γ(L) ≃* Γ(Φ)`. |
| `Ex. 14.7` | §14, p. 78 | `HumphreysCh4.exercise_14_7_typeA`, `HumphreysCh4.exercise_14_7_typeB`, `HumphreysCh4.exercise_14_7_typeC`, `HumphreysCh4.exercise_14_7_typeD`, `HumphreysCh4.exercise_14_7` | `done` | Literal: explicit base `Δ` and simple coroots `h_α ∈ H` for `A_ℓ` (`ℓ ≥ 1`), `B_ℓ` (`ℓ ≥ 1`), `C_ℓ` (`ℓ ≥ 1`), `D_ℓ` (`ℓ ≥ 2`) (diagonal `H` of §1.2; reuses `Ex. 8.2/8.3`). |

### §15 Cartan Subalgebras (pp. 78–81)

#### §15 Main-Text Headed Results & Constructions (`Humphreys/Ch4/AdjointEigenspaces15.lean`, `Humphreys/Ch4/EngelSubalgebras15.lean`, `Humphreys/Ch4/CartanSubalgebras15.lean`)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 15.1** | §15.1, p. 78 | `HumphreysCh4.adGenEigenspace`, `HumphreysCh4.adNonzeroEigenspace`, `HumphreysCh4.lemma_15_1_bracket`, `HumphreysCh4.lemma_15_1` | `done` | Literal: `[L_a(ad x), L_b(ad x)] ⊆ L_{a+b}(ad x)`, `L_0(ad x) = engel x` is a subalgebra, `L = L_0 ⊕ L_*`, and for `char F = 0`, `a ≠ 0`, elements of `L_a(ad x)` are ad-nilpotent. |
| **Lemma 15.2A** | §15.2, p. 79 | `HumphreysCh4.lemma_15_2A` | `done` | Literal conclusion; hypothesis on `F` generalized from algebraically closed to `dim L ≤ #F` (any algebraically closed field satisfies it; delta named, strictly stronger). |
| **Lemma 15.2B** | §15.2, p. 79 | `HumphreysCh4.lemma_15_2B` | `done` | Literal (any field): `L_0(ad x) ⊆ K ⟹ N_L(K) = K`; Engel subalgebras are self-normalizing. |
| **Theorem 15.3** | §15.3, p. 80 | `HumphreysCh4.IsMinimalEngelSubalgebra`, `HumphreysCh4.theorem_15_3` | `done` | Literal: CSA ⟺ minimal Engel subalgebra, and CSAs exist; field hypothesis generalized to `dim L ≤ #F` (covers algebraically closed `F`). |
| **Corollary 15.3** | §15.3, p. 80 | `HumphreysCh4.IsRegularElem`, `HumphreysCh4.corollary_15_3` | `done` | Literal: for semisimple `L`, `char F = 0`, CSAs = maximal toral subalgebras, and each CSA is `C_L(s)` for a regular semisimple `s`. **Definition delta (named):** `IsRegularElem x := L_0(ad x)` is a CSA; for semisimple `x` (`L_0(ad x) = C_L(x)`) this is exactly Humphreys's "regular semisimple" (`C_L(s)` maximal toral = CSA by this corollary). |
| **Lemma 15.4A** | §15.4, p. 81 | `HumphreysCh4.lemma_15_4A` | `done` | Literal (field hypothesis `dim L ≤ #F`, as above). |
| **Lemma 15.4B** | §15.4, p. 81 | `HumphreysCh4.lemma_15_4B` | `done` | Literal (field hypothesis `dim L ≤ #F`, as above). |

#### §15 Exercises (`Humphreys/Ch4/CartanSubalgebras15.lean`, p. 81)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 15.1` | §15, p. 81 | `HumphreysCh4.exercise_15_1_counterexample_charTwo`, `HumphreysCh4.exercise_15_1_repaired`, `HumphreysCh4.exercise_15_1_charZero` | `done` | **Fidelity hold closed by coordinator ruling 2026-12-14.** Under §15's standing arbitrary-characteristic convention the printed claim fails for `sl(2, F)`, `char F = 2`: `s = 0` is semisimple and regular (`sl(2, F)` is nilpotent there, so `L_0(ad 0) = L` is a CSA) but its eigenvalues `0, 0` are not distinct and `minpoly ≠ charpoly` (kernel-proved over `AlgebraicClosure (ZMod 2)`). Repaired theorem proved under the sharp guard `¬ (char F = 2 ∧ n = 2)` and under `char F = 0`. Caveat: Humphreys defines "regular semisimple" only for semisimple `L`, `char F = 0` (p. 80); the hold uses `IsRegularElem` (`L_0(ad s)` is a CSA). |
| `Ex. 15.2` | §15, p. 81 | `HumphreysCh4.exercise_15_2` | `done` | Literal (as an iff): an Engel subalgebra `L_0(ad x)` of semisimple `L` is solvable ⟺ it is a CSA. |
| `Ex. 15.3` | §15, p. 81 | `HumphreysCh4.exercise_15_3` | `done` | Literal: semisimple `x` is regular ⟺ `∃!` CSA containing `x`. |
| `Ex. 15.4` | §15, p. 81 | `HumphreysCh4.exercise_15_4` | `done` | Literal: every CSA (any field) is maximal nilpotent; converse refuted over every field by the 1-dimensional ideal of the nonabelian 2-dimensional algebra. |
| `Ex. 15.5` | §15, p. 81 | `HumphreysCh4.exercise_15_5`, `HumphreysCh4.lemma_15_2A` | `done` | Literal: Lemma 15.2A whenever `dim L < #F` (indeed `≤`). |
| `Ex. 15.6` | §15, p. 81 | `HumphreysCh4.exercise_15_6` | `done` | Literal (via `Ex. 6.9`). |

### §16 Conjugacy Theorems (pp. 81–88)

The image assertion about the set of strongly ad-nilpotent elements on p. 82 precedes Lemma 16.1. The surjection from the two-by-two matrix Lie algebra onto zero is a counterexample for the literal definition. `StrongAdNilpotence16.lean` proves the equality when the target admits a nonzero adjoint eigenvalue, and proves it without that guard after adjoining zero to both sets. See `QUEUE.md` for the declarations.

#### §16 Main-Text Headed Results & Constructions

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| **Lemma 16.1** | §16.1, p. 82 | `HumphreysCh4.lemma_16_1`, `HumphreysCh4.elementaryAutSubgroup_restrict_surjective`, `HumphreysCh4.elementaryAutGroup_normal`, `HumphreysCh4.elementaryAutGroup_eq_closure_eigenvalueSet` | `done` | Strongly ad-nilpotent elements `N(L)`, normal subgroup `E(L) ≤ Int L`, `E(L; K)` restricting onto `E(K)`, and epimorphism lifting `φ ∘ σ = σ' ∘ φ`. |
| **Theorem 16.2** | §16.2, p. 82 | `HumphreysCh4.theorem_16_2` | `done` | In solvable `L`, any two CSAs are conjugate under `E(L)`. |
| **Lemma 16.3A** | §16.3, p. 83 | `HumphreysCh4.lemma_16_3A` | `done` | Every maximal solvable subalgebra is self-normalizing. The proof works over any field and in any dimension. |
| **Lemma 16.3B** | §16.3, p. 83 | `HumphreysCh4.lemma_16_3B` | `done` | Each Borel contains the solvable radical. Quotient image and inverse image give mutually inverse bijections on Borels for any finite-dimensional Lie algebra over a field, including when `Rad L = L`. |
| **Lemma 16.3C** | §16.3, p. 84 | `HumphreysCh4.isBorelSubalgebra_standard`, `HumphreysCh4.lemma_16_3C` | `done` | The standard subalgebra for each base is maximal solvable. Its derived algebra is the positive nilradical. Weyl representatives in `E(L)` conjugate the standard Borels associated to any two bases for the same Cartan subalgebra. |
| **Theorem 16.4** | §16.4, p. 84 | `HumphreysCh4.theorem_16_4` | `done` | All Borel subalgebras of an arbitrary finite-dimensional Lie algebra `L` are conjugate under `E(L)`. |
| **Corollary 16.4** | §16.4, p. 84 | `HumphreysCh4.corollary_16_4`, `HumphreysCh4.finrank_eq_lieRank`, `HumphreysCh4.lieRank_eq_card_root_base` | `done` | All Cartan subalgebras of an arbitrary finite-dimensional Lie algebra `L` are conjugate under `E(L)`; hence they have the same dimension. In the semisimple case this dimension equals the number of simple roots. |

In §16.5, `HumphreysCh4.gradingAut_coroot_mem_elementaryAutGroup` and `HumphreysCh4.isDiagonalAut_mem_elementaryAutGroup` prove that diagonal automorphisms belong to `E(L)`. `HumphreysCh4.elementaryAutGroup_eq_innerAutSubgroup` proves `E(L) = Int(L)`. `HumphreysCh4.section_16_5_aut_decomp` proves the semidirect product decomposition using Exercise 14.6 and `HumphreysCh4.innerAut_fixes_cartan_of_stabilizes_borel`. Its highest-weight argument uses `HumphreysCh4.innerAut_fixes_highestWeight`. The stabilizer action on the real root space and faithfulness on the Cartan are proved in `DiagramStabilizers16.lean`. The byproduct on Borels containing a prescribed Cartan is proved independently in `HumphreysCh4.isStandardBorel_of_le`.

#### §16 Exercises (pp. 87–88)

| Node | Book Location | Lean Declaration(s) | Status | Statement / Delta Notes |
|---|---|---|---|---|
| `Ex. 16.1` | §16, p. 87 | `HumphreysCh4.exercise_16_1` | `done` | `E(L)` has order 1 iff `L` is nilpotent. |
| `Ex. 16.2` | §16, p. 87 | `HumphreysCh4.exercise_16_2` | `done` | Maximal subalgebras of semisimple `L` consisting of nilpotent elements are conjugate under `E(L)` to `N(Δ)`. |
| `Ex. 16.3` | §16, p. 87 | `HumphreysCh4.exercise_16_3` | `done` | Any closed asymmetric set of roots `Ψ` (`Ψ ∩ -Ψ = ∅`) is included in `Φ⁺(Δ)` for some base `Δ`. |
| `Ex. 16.4` | §16, p. 87 | `HumphreysCh4.Sl2.exercise_16_4` | `done` | Simplification of the proof of Theorem 16.4 for `L = sl(2, F)` (`dim B = 2`, `B ∩ B' ≠ 0`, 1-step conjugacy). |
| `Ex. 16.5` | §16, p. 87 | `HumphreysCh4.exercise_16_5` | `done` | In semisimple `L`, every regular semisimple element lies in only finitely many Borel subalgebras (plus converse). |
| `Ex. 16.6` | §16, pp. 87–88 | `HumphreysCh4.exercise_16_6` | `done` | Parabolic subalgebras: self-normalizing; `(a)` `P(Δ')` is parabolic; `(b)` every parabolic containing `B(Δ)` is `P(Δ')`; `(c)` every parabolic is `E(L)`-conjugate to some `P(Δ')`. |
| `Ex. 16.7` | §16, p. 88 | `HumphreysCh4.exercise_16_7` | `done` | In `sl(2, F)`, explicit matrices of `w(c)` and `h(c)` in `(x, h, y)`, diagonal automorphisms are inner, and `Aut L = Int L = E(L)`. |
| `Ex. 16.8` | §16, p. 88 | `HumphreysCh4.exercise_16_8` | `done` | For semisimple `L`, the intersection of any two Borel subalgebras includes a CSA of `L` (via steps `(a)–(e)`). |

## Chapter V — Existence Theorem (§§17–19, pp. 89–106)

The contents (pp. x–xi) give §17 Universal enveloping algebras (§§17.1–5), §18 Generators and relations (§§18.1–4) and §19 The simple algebras (§§19.1–3). Chapter VI starts at §20 on p. 107. As in Chapter IV, a headed result counts once across all parts. The 17 headed results and 16 exercises give **33 done, 0 held, 0 open** out of 33 blocks. Section 17 allows arbitrary fields and dimension. Sections 18–19 assume algebraically closed fields of characteristic zero, with infinite dimension allowed in §18.

| Node | Source | Declarations | Status | Statement and fidelity |
|---|---|---|---|---|
| `Lemma 17.3` | §17.3, p. 91 | `HumphreysCh5.lemma_17_3` | `done` | Tensor symbol map kills the commutativity ideal and descends onto gr U. |
| `Theorem 17.3` | §17.3, p. 92 | `HumphreysCh5.theorem_17_3` | `done` | PBW canonical algebra isomorphism. |
| `Corollary 17.3A` | §17.3, p. 92 | `HumphreysCh5.corollary_17_3A` | `done` | Any degree-m section gives a filtration complement. |
| `Corollary 17.3B` | §17.3, p. 92 | `HumphreysCh5.corollary_17_3B` | `done` | Injectivity of the Lie inclusion. |
| `Corollary 17.3C` | §17.3, p. 92 | `HumphreysCh5.corollary_17_3C` | `done` | Ordered monomial basis including the empty product. |
| `Corollary 17.3D` | §17.3, p. 92 | `HumphreysCh5.corollary_17_3D` | `done` | Subalgebra embedding and free left module, expressed as unique finitely supported expansions. The single-coordinate formula places coefficients on the left. |
| `Corollary 17.3E` | §17.3, p. 92 | `HumphreysCh5.corollary_17_3E` | `done` | Characteristic-zero symmetrization splits the filtration. |
| `Lemma 17.4A` | §17.4, p. 93 | `HumphreysCh5.lemma_17_4A` | `done` | Curried maps on degree ≤ m, represented by restrictions of ambient linear maps. The proof establishes agreement for any two truncations on their common degrees. |
| `Lemma 17.4B` | §17.4, p. 94 | `HumphreysCh5.lemma_17_4B` | `done` | Polynomial representation with ordered and leading terms. |
| `Lemma 17.4C` | §17.4, p. 94 | `HumphreysCh5.lemma_17_4C` | `done` | The degree-m part maps to zero whenever its enveloping image has lower degree. This includes the top tensor of a defining relation. |
| `Ex. 17.1` | §17, p. 95 | `HumphreysCh5.exercise_17_1` | `done` | No zero divisors, even without the printed finite-dimensionality assumption. |
| `Ex. 17.2` | §17, p. 95 | `HumphreysCh5.exercise_17_2` | `done` | Direct injectivity for the nonabelian plane. |
| `Ex. 17.3` | §17, p. 95 | `HumphreysCh5.exercise_17_3` | `done` | Local finiteness of the commutator action. |
| `Ex. 17.4` | §17, p. 95 | `HumphreysCh5.exercise_17_4` | `done` | Enveloping algebra of a free Lie algebra is the tensor algebra. |
| `Ex. 17.5` | §17, p. 95 | `HumphreysCh5.exercise_17_5` | `done` | Free Lie algebra on one generator. |
| `Ex. 17.6` | §17, p. 95 | `HumphreysCh5.exercise_17_6` | `done` | PBW embeds the abstract free Lie algebra into the tensor algebra via Exercise 17.4. This reverses the construction on p. 95. |
| `Proposition 18.1` | §18.1, p. 96 | `HumphreysCh5.proposition_18_1` | `done` | The positive and negative generators suffice. TauCeti indexes by acting coroot first, so the Cartan matrix is transposed. |
| `Proposition 18.2` | §18.2, p. 97 | `HumphreysCh5.proposition_18_2` | `done` | The recursive action on finitely supported words kills S1–S3 for any integral matrix. Rows index acting coroots. |
| `Theorem 18.2` | §18.2, pp. 97–98 | `HumphreysCh5.theorem_18_2` | `done` | The diagonal word action proves independence. The three summands are indexed Cartan, negative, positive. Only nonsingularity and diagonal 2 are required. |
| `Lemma 18.3` | §18.3, p. 99 | `HumphreysCh5.lemma_18_3` | `done` | Positive generators kill negative Serre words in any S1–S3 system, including `PreSerre.initial`. Only the indicated Cartan entry conditions are used. |
| `Theorem 18.3` | §18.3, p. 99 | `HumphreysCh5.theorem_18_3` | `done` | The Serre presentation has trivial radical and its Cartan subalgebra has the given based Cartan matrix. Matrix equality under reindexing allows different ground fields. |
| `Theorem 18.4` | §18.4, p. 101 | `HumphreysCh5.theorem_18_4a`, `HumphreysCh5.theorem_18_4b` | `done` | Part (a) gives the root pairing equivalence over the same field. Across fields use Theorem 18.3. Part (b) reuses the semisimple form of §14.2. |
| `Ex. 18.1` | §18, p. 101 | `HumphreysCh5.exercise_18_1` | `done` | Freeness of both triangular halves before Serre relations. |
| `Ex. 18.2` | §18, p. 101 | `HumphreysCh5.exercise_18_2` | `done` | The length-n word maps to n! times the n-th basis vector of Z(0), intertwining all three generators. |
| `Ex. 18.3` | §18, p. 101 | `HumphreysCh5.exercise_18_3` | `done` | Every finite-dimensional quotient of an S1–S3 system kills both families of Serre words, even when some generators vanish. |
| `Ex. 18.4` | §18, p. 101 | `HumphreysCh5.exercise_18_4` | `done` | Inclusions of full oriented subdiagrams induce injective maps on presentations preserving all three families of generators. |
| `Proposition 19.1` | §19.1, p. 102 | `HumphreysCh5.proposition_19_1a`, `HumphreysCh5.proposition_19_1b` | `done` | The zero algebra is allowed as semisimple. A faithful irreducible module represents the linear inclusion. Trace zero is imposed on its endomorphisms. |
| `Ex. 19.1` | §19, p. 106 | `HumphreysCh5.exercise_19_1` | `done` | Trivial radical of the derived algebra implies central radical. This also covers zero and needs no dimension bound. |
| `Ex. 19.2` | §19, p. 106 | `HumphreysCh5.exercise_19_2`, `associative_generation` | `done` | Irreducibility, full associative image, simplicity, trivial radical, Cartan rank, simple root vectors and actual based Cartan matrix for Aₙ, Bₙ₊₁, Cₙ₊₁, Dₙ in the printed rank ranges. For B the action uses the printed form and the type uses the explicit §1.2 isomorphism. See QUEUE.md for the proof route. |
| `Ex. 19.3` | §19, p. 106 | `HumphreysCh5.exercise_19_3`, `printed_coordinates` | `done` | Commutator space, printed basis, trace, complement and restriction of derivations. |
| `Ex. 19.4` | §19, p. 106 | `HumphreysCh5.exercise_19_4` | `done` | The displayed sl₃ action is by Cayley derivations. `cayley_mul` verifies the conversion to TauCeti coordinates by negating the upper vector. |
| `Ex. 19.5` | §19, p. 106 | `HumphreysCh5.exercise_19_5` | `done` | Cayley alternative laws and inner derivation identity in any alternative algebra. |
| `Ex. 19.6` | §19, p. 106 | `HumphreysCh5.exercise_19_6_counterexample`, `frame_bijective`, `exercise_19_6_repaired`, `cayley_structure`, `cayley_type` | `done` | Hold closed by coordinator ruling 2026-12-14. The printed basis fails for g₁. The repaired block action uses a rescaled first vector and three sign changes. See QUEUE.md. |

## Chapter VI — Representation Theory (§§20–24, pp. 107–144)

The contents on p. xi list §20 Weights and maximal vectors, §21 Finite dimensional modules, §22 Multiplicity formula, §23 Characters and §24 Formulas of Weyl, Kostant, and Steinberg. Chapter VII starts on p. 145. The §23 appendix has two headed results. The §24 appendix (pp. 143–144) outlines an alternative Casimir proof without additional headed results. The chapter assumes a semisimple Lie algebra over an algebraically closed field of characteristic zero. Infinite-dimensional modules are allowed unless restricted.

**38 headed results and 53 exercises. 91 done, 0 held, 0 open.**

Declarations are in `HumphreysCh6`. In §24 the denominator is normalized by e(−δ). The partition function P(ν) equals Humphreys’s p(−ν). Infinite character identities are stated coefficientwise.

| Node | Source | Declarations | Status | Statement and fidelity |
|---|---|---|---|---|
| `Lemma 20.1` | §20, p. 107 | `lemma_20_1a` `lemma_20_1b` `lemma_20_1c` | `done` | Root shifts, internal direct sum, stability and finite-dimensional exhaustion. |
| `Theorem 20.2` | §20, p. 108 | `theorem_20_2_maximal` `theorem_20_2_negative_span` `theorem_20_2_top_line` `theorem_20_2a` `theorem_20_2b` `theorem_20_2c` `theorem_20_2d` `theorem_20_2e` `theorem_20_2f` | `done` | Standard cyclic modules (a–f), PBW spanning through nonzero quotients. The ordered monomials are the images of the Verma PBW basis. Generalized spaces bound the ordinary ones. Part (d) isolates each component by killing the other weights successively. Combine (e) with Theorem 20.3A for uniqueness of the simple quotient. |
| `Corollary 20.2` | §20, p. 109 | `corollary_20_2` | `done` | Uniqueness of a maximal vector up to scalar in a simple module. |
| `Theorem 20.3A` | §20, p. 109 | `theorem_20_3A` | `done` | Uniqueness of the simple module of given highest weight. |
| `Theorem 20.3B` | §20, p. 110 | `theorem_20_3B` | `done` | Existence for every highest weight. |
| `Ex. 20.1` | §20, p. 110 | `exercise_20_1` | `done` | Directness of the weight sum. |
| `Ex. 20.2` | §20, pp. 110–111 | `exercise_20_2a` `exercise_20_2b` `exercise_20_2c` `exercise_20_2c_maximal` | `done` | Simple modules, local finiteness and a weightless sl₂ quotient. Local finiteness uses finite invariant spaces containing each vector. Translation on functions rules out a left inverse. The power calculation holds in every indicated simple quotient. |
| `Ex. 20.3` | §20, p. 111 | `exercise_20_3A` `exercise_20_3BCD` `exercise_20_3_weights` | `done` | Natural modules of types A–D. In the split matrix coordinates of §1.2. B places the unpaired coordinate last. Positive root operators are given by their potentially nonzero output entries. The joint kernel includes zero. |
| `Ex. 20.4` | §20, p. 111 | `exercise_20_4` `exercise_20_4_finite` | `done` | Compare sl₂ Verma constructions and classify finite quotients. The PBW lowering string gives an explicit inverse to the universal map onto the module of Exercise 7.7. |
| `Ex. 20.5` | §20, p. 111 | `exercise_20_5` `exercise_20_5_basis` `exercise_20_5_span` | `done` | PBW basis of a Verma weight space and partition count. |
| `Ex. 20.6` | §20, p. 111 | `exercise_20_6` | `done` | Simple generators for I(λ). A system of simple triples supplies the generators. The Cartan relations are indexed by the simple coroot basis. |
| `Ex. 20.7` | §20, p. 111 | `exercise_20_7` `exercise_20_7_proper` | `done` | PBW intersection with U(N⁻) without induction of modules. The PBW equivalence makes the restriction of the quotient map injective. |
| `Ex. 20.8` | §20, p. 111 | `exercise_20_8` `exercise_20_8_finite` `exercise_20_8_simple` | `done` | Finiteness of isomorphism classes in bounded dimension. The finite type Labels indexes all direct sums needed for dimensions at most d. Different labels may yield isomorphic modules. |
| `Ex. 20.9` | §20, p. 111 | `exercise_20_9` | `done` | Positive monomial test for Y(λ). The test works for any ordered Cartan eigenbasis of the positive nilradical. The span excludes the highest weight. |
| `Ex. 20.10` | §20, p. 111 | `exercise_20_10` | `done` | Injectivity of Verma maps from maximal vectors. Right multiplication by a nonzero element in U(N⁻) is injective. |
| `Ex. 20.11` | §20, pp. 111–112 | `exercise_20_11` | `done` | Verma filtration of Z(λ) ⊗ V. Bottom-to-top chain. Each successive quotient is its image in the ambient quotient. The labels form a weight basis, including all repetitions. |
| `Theorem 21.1` | §21, p. 112 | `theorem_21_1` | `done` | Necessity of dominant integrality. |
| `Theorem 21.2` | §21, p. 113 | `theorem_21_2` `theorem_21_2_multiplicity` `theorem_21_2_weights` | `done` | Finite dimension and Weyl invariance of weights and multiplicities. |
| `Corollary 21.2` | §21, p. 113 | `corollary_21_2_injective` `corollary_21_2_surjective` | `done` | Classification by dominant integral weights. |
| `Lemma 21.2` | §21, p. 113 | `lemma_21_2a` `lemma_21_2b` `lemma_21_2c` | `done` | Three commutator identities in U(L). In an arbitrary associative ring, assuming the indicated commutators on generators. The Cartan eigenvalue a is the signed Cartan integer. |
| `Proposition 21.3` | §21, p. 114 | `proposition_21_3` `proposition_21_3_string` | `done` | Saturation and orbit criterion. Both signs of the string use integral multiples in the dual. Generalized and ordinary weight spaces agree here. |
| `Theorem 21.4` | §21, p. 115 | `theorem_21_4` | `done` | Generators for J(λ). Uses Harish-Chandra linkage over a Type 0 field. The relations are imposed for every simple negative root vector. |
| `Lemma 21.4` | §21, p. 116 | `lemma_21_4` | `done` | Associative algebra commutator expansion. |
| `Ex. 21.1` | §21, p. 116 | `exercise_21_1` | `done` | Simple transitivity via representations. Assign distinct positive integers to the simple coroots. Weyl stability and the upper bound on weights force the top weight to be fixed. |
| `Ex. 21.2` | §21, p. 116 | `exercise_21_2` | `done` | B₂ weight diagram. Coordinate diagram, short root first. Interchange axes for the opposite convention. Verified by the Weyl identity. |
| `Ex. 21.3` | §21, p. 116 | `exercise_21_3` | `done` | Zero weight criterion. The lattice is the integer span of all roots. Dominance forces the negative part of the simple coefficients to vanish. |
| `Ex. 21.4` | §21, p. 116 | `exercise_21_4` | `done` | Simple singular vectors in Z(λ). |
| `Ex. 21.5` | §21, p. 116 | `exercise_21_5` `exercise_21_5_bounds` | `done` | Intermediate lattices from faithful representations. Both inclusions and realization. The subgroup is a ℤ-submodule. Finite products implement direct sums. |
| `Ex. 21.6` | §21, p. 116 | `exercise_21_6` | `done` | Dual highest weight. |
| `Ex. 21.7` | §21, p. 117 | `exercise_21_7` `exercise_21_7_multiplicity` `exercise_21_7_sums` `exercise_21_7_weights` | `done` | Tensor product weights, multiplicities and top summand. |
| `Ex. 21.8` | §21, p. 117 | `exercise_21_8` | `done` | Construction from fundamental modules. The inductive construction retains a multiplicity-one summand at every tensor step, starting at the empty product. |
| `Ex. 21.9` | §21, p. 117 | `exercise_21_9_linear` `exercise_21_9_quadratic` | `done` | Prove Lemma 21.4 and deduce Lemma 21.2. The linear and quadratic truncations of Lemma 21.4 now prove the three parts of Lemma 21.2. |
| `Ex. 21.10` | §21, p. 117 | `exercise_21_10_base` `exercise_21_10_basis` `exercise_21_10_fundamental` `exercise_21_10_pairing` `exercise_21_10_positive` `exercise_21_10_reflection` `exercise_21_10_roots` `exercise_21_10_sum` | `done` | Type A coordinates, reflections and fundamental weights. The simple reflection formula on the coordinate basis realizes the adjacent transpositions, which generate the permutations. |
| `Ex. 21.11` | §21, p. 117 | `exercise_21_11_basis` `exercise_21_11_distinct` `exercise_21_11_embedding` `exercise_21_11_expansion` `exercise_21_11_highest` `exercise_21_11_irreducible` `exercise_21_11_natural` `exercise_21_11_orbit` `exercise_21_11_stable` `exercise_21_11_weight` | `done` | Fundamental modules via alternating tensors. The alternating embedding from the exterior power intertwines the tensor derivation. Its range has the signed basis indexed by subsets. The special linear action is irreducible, with highest vector killed by each strictly upper matrix unit. Conjugacy uses coordinate permutations. |
| `Lemma 22.1` | §22, p. 118 | `lemma_22_1` | `done` | Proportionality of invariant forms on a simple Lie algebra. Apply to the simple adjoint module (Chapter II, isIrreducible_ad_of_isSimple). Nonzero invariant forms suffice. |
| `Theorem 22.3` | §22, p. 122 | `theorem_22_3` `theorem_22_3_weight_spaces` | `done` | Freudenthal recursion. The generalized weight spaces are ordinary weight spaces in finite dimension. |
| `Proposition 22.5A` | §22, p. 125 | `proposition_22_5A` | `done` | Irreducible characters form an integral basis of invariants. Existence by orbit subtraction and triangular induction. Uniqueness by Exercise 22.8. Integrality is imposed on the support in the full dual. |
| `Proposition 22.5B` | §22, p. 125 | `proposition_22_5B` | `done` | Tensor product character. |
| `Ex. 22.1` | §22, p. 125 | `exercise_22_1` | `done` | Multiplicity one on a simple string from the top. The Verma weight space has dimension at most one by the partition bound. Saturation supplies nonvanishing in the quotient. |
| `Ex. 22.2` | §22, p. 125 | `exercise_22_2_basis` `exercise_22_2_center` | `done` | Centrality and basis independence of the Casimir. |
| `Ex. 22.3` | §22, p. 125 | `exercise_22_3` | `done` | Weyl orbits in Example 1. Orbit rows in fundamental coordinates, checked for closure and multiplicity. |
| `Ex. 22.4` | §22, p. 125 | `exercise_22_4` | `done` | Figure 1 multiplicities. Figure 1 encoded by dominant representatives with multiplicities and verified by the full Weyl identity. |
| `Ex. 22.5` | §22, p. 126 | `exercise_22_5` | `done` | A₂ diagram for (2,2). The expanded coordinate list gives the diagram. Freudenthal checked at each dominant representative and the full Weyl identity verified. |
| `Ex. 22.6` | §22, p. 126 | `exercise_22_6` | `done` | G₂ multiplicities and dimension 286. Expand the dominant row of Table 2 into orbits in fundamental coordinates. The cardinality with multiplicity is 286. |
| `Ex. 22.7` | §22, p. 126 | `exercise_22_7` `exercise_22_7_factors` `exercise_22_7_character` `exercise_22_7_multiplicity` | `done` | Clebsch–Gordan via characters. The rank-one strings and Proposition 22.5B give the product. Coefficient inversion recovers the summands independently of TauCeti’s explicit internal decomposition. |
| `Ex. 22.8` | §22, p. 126 | `exercise_22_8` | `done` | Uniqueness in Proposition 22.5A. |
| `Theorem 23.1` | §23, p. 127 | `theorem_23_1` | `done` | Chevalley restriction surjectivity. Symmetric algebras via Killing duality and infinitesimal invariants. |
| `Lemma 23.2` | §23, p. 128 | `lemma_23_2` | `done` | Center equals G-invariants. Test the generators of G using a pointwise cutoff for each exponential. A system of simple triples supplies Lie generators. |
| `Proposition 23.2` | §23, p. 129 | `proposition_23_2` | `done` | Simple singular vector and weight. |
| `Corollary 23.2` | §23, p. 129 | `corollary_23_2` | `done` | Central character under a shifted reflection. |
| `Corollary′ 23.2` | §23, p. 130 | `corollary_23_2` | `done` | Linked integral weights have the same central character. |
| `Theorem 23.3` | §23, p. 130 | `theorem_23_3` | `done` | Harish-Chandra linkage from equal central characters. As at the pinned Harish-Chandra isomorphism, the scalar field lives in Type 0. |
| `Lemma 23.3` | §23, p. 131 | `lemma_23_3` `lemma_23_3_translation` | `done` | Separation of distinct Weyl orbits. Translated coordinates identify ordinary and shifted orbits. |
| `Appendix Lemma 23` | §23, p. 133 | `appendix_23_lemma` | `done` | Irreducibility of affine space. |
| `Appendix Corollary 23` | §23, p. 133 | `appendix_23_corollary` | `done` | Density of nonempty open sets. |
| `Ex. 23.1` | §23, p. 134 | `exercise_23_1` | `done` | Rank-one trace polynomial. The normalization is half the trace of the square, giving h*² on the Cartan. |
| `Ex. 23.2` | §23, p. 134 | `exercise_23_2` `exercise_23_2_lifts` `exercise_23_2_central` | `done` | Rank-two invariants and lifts. Long node first. The two simple reflections act in fundamental coordinates. The rotation average gives explicit generators of degrees 2 and 3, 4 or 6. Under the Killing identification the filtered lifting theorem gives central preimages in those PBW degrees. |
| `Ex. 23.3` | §23, p. 134 | `proposition_23_2` | `done` | Singular vector under one integral pairing. The proposition retains m ≥ 0. Only the chosen pairing must be integral. |
| `Ex. 23.4` | §23, p. 134 | `exercise_23_4` `exercise_23_4_scalar` | `done` | Casimir scalar via projection. The scalar is evaluated on the cyclic generator and extended by centrality. |
| `Ex. 23.5` | §23, p. 134 | `exercise_23_5` | `done` | Span by powers of linear forms. The symmetric algebra statement applies to the space of linear forms. |
| `Ex. 23.6` | §23, p. 134 | `exercise_23_6` | `done` | Linked weights of a dominant weight in Z(λ). |
| `Ex. 23.7` | §23, p. 134 | `exercise_23_7` | `done` | Commutators complementary to center. Uses local finiteness from Exercise 17.3 and complete reducibility on each finite piece. |
| `Ex. 23.8` | §23, p. 134 | `exercise_23_8` `exercise_23_8_extension` | `done` | Zariski density of the lattice and extension of linkage. Vanishing on dominant integral weights alone suffices. The shifted projection is invariant for all weights. |
| `Ex. 23.9` | §23, p. 134 | `exercise_23_9` | `done` | Realization of every central character. Type 0 scalar field as in Theorem 23.3. Extend the character by lying over and Zariski’s lemma. |
| `Ex. 23.10` | §23, p. 134 | `exercise_23_10` | `done` | Base independence of the Harish-Chandra map. Compare central scalars on the same simple module, then use density after translation. |
| `Lemma 24.1A` | §24, p. 136 | `lemma_24_1Aa` `lemma_24_1Ab` `lemma_24_1Ac` | `done` | Partition function product, geometric inverse and denominator factorization. Indicator convolution counts tuples from the supports. Part (c) restores the half-root factors. |
| `Lemma 24.1B` | §24, p. 136 | `lemma_24_1B` | `done` | Alternation of the Weyl function. |
| `Lemma 24.1C` | §24, p. 136 | `lemma_24_1C` | `done` | Shifted convolution inverse. |
| `Lemma 24.1D` | §24, p. 136 | `lemma_24_1D` | `done` | Verma character as translated partition function. |
| `Lemma 24.1E` | §24, p. 136 | `lemma_24_1E` | `done` | Denominator times Verma character. |
| `Lemma 24.2` | §24, p. 137 | `lemma_24_2` | `done` | Maximal vector in a nonzero object of Mλ. Only nontriviality, the weight decomposition and a finite union of downward cones are needed. |
| `Proposition 24.2` | §24, p. 137 | `proposition_24_2` | `done` | Verma composition series, linkage and top multiplicity. Type 0 field as in Theorem 23.3. Series records successive simple factors by submodule and quotient. |
| `Corollary 24.2` | §24, p. 138 | `corollary_24_2` | `done` | Integral triangular expansion in Verma characters. Type 0 field. Integral span encodes a finite sum with integer coefficients. |
| `Theorem 24.2` | §24, p. 138 | `theorem_24_2` | `done` | Kostant multiplicity formula. |
| `Lemma 24.3` | §24, p. 138 | `lemma_24_3` | `done` | Weyl denominator identity. |
| `Theorem 24.3` | §24, p. 139 | `theorem_24_3` | `done` | Weyl character formula. |
| `Corollary 24.3` | §24, p. 139 | `corollary_24_3` | `done` | Weyl dimension formula. |
| `Theorem 24.4` | §24, p. 141 | `theorem_24_4` | `done` | Steinberg tensor multiplicity formula. The two shifted actions supply the two subtractions of δ. The partition function uses the opposite argument to the book. |
| `Ex. 24.1` | §24, p. 141 | `exercise_24_1` | `done` | Direct rank-one character formula. |
| `Ex. 24.2` | §24, p. 141 | `exercise_24_2_counterexample` `minimum_pair` `minimum_faithful` | `done` | Smallest faithful simple module. False for semisimple L. For sl₂ × sl₂ the left-minus-right action on 2×2 matrices is faithful and simple. A least faithful simple degree exists, yet neither Cartan generator can kill a maximal vector in any faithful simple. Both fundamental weights have a zero coordinate. The Weyl product argument works when zero is excluded and all fundamental modules are faithful. Exercise closed by coordinator ruling 2026-12-14. |
| `Ex. 24.3` | §24, p. 141 | `exercise_24_3` `exercise_24_3_partition` | `done` | Kostant and Weyl checks for Example 1. Kostant check at each dominant representative and complete signed multiset identity. |
| `Ex. 24.4` | §24, p. 141 | `exercise_24_4` | `done` | Rank-one Steinberg and Clebsch–Gordan. The left side is the tensor multiplicity computed in Theorem 24.4. |
| `Ex. 24.5` | §24, p. 141 | `exercise_24_5` | `done` | G₂ fundamental tensor product. Steinberg calculation after clearing the partition function by Lemma 24.1C. Signed multiset equality in fundamental coordinates. |
| `Ex. 24.6` | §24, p. 141 | `exercise_24_6` | `done` | A₂ natural times dual. As in Exercise 24.5, check the double alternating product after multiplying by the denominator. |
| `Ex. 24.7` | §24, p. 141 | `exercise_24_7_A` `exercise_24_7_B` `exercise_24_7_C` `exercise_24_7_G` `exercise_24_7_coefficients` | `done` | Rank-two degrees, type C and coroot coefficients. Rank-two products use explicit simple coroot coordinates. The C formula pairs the factors for eᵢ ± eⱼ in orthogonal coordinates. |
| `Ex. 24.8` | §24, p. 142 | `exercise_24_8` | `done` | Cancellation for singular weights. |
| `Ex. 24.9` | §24, p. 142 | `exercise_24_9` `exercise_24_9_characters` `exercise_24_9_unique` | `done` | Racah–Speiser decomposition. Coefficientwise, with the sign given by a sum over transporters. There is at most one transporter to any specified shifted dominant weight. |
| `Ex. 24.10` | §24, p. 142 | `exercise_24_10` | `done` | Recompute Exercises 5 and 6. Exercise 9 in its form before collecting the shifted orbits, with both input diagrams checked by Weyl. |
| `Ex. 24.11` | §24, p. 142 | `exercise_24_11` | `done` | A₂ product (1,1) by (1,2). Alternating multiset calculation, with the repeated summand retained. |
| `Ex. 24.12` | §24, p. 142 | `exercise_24_12_example` `exercise_24_12_stable` `exercise_24_12_support` | `done` | Tensor support, stable multiplicities and A₂ example. The tensor arguments are ordered with the fixed shift first. The explicit A₂ list gives all summands with repetitions encoded by multiplicity. |
| `Ex. 24.13` | §24, p. 142 | `exercise_24_13` | `done` | Stabilization near nδ. Bound every coordinate of every partition of γ. The conclusion holds for arbitrary γ. |

### Weight diagrams for Exercises 21.2 and 22.5

Each entry gives the multiplicity at that weight. The coordinates below are integer projections of the fundamental coordinates (a,b) used by `expand` in [Diagrams.lean](Humphreys/Ch6/Diagrams.lean). Empty positions carry multiplicity zero.

**B₂, highest weight (1,1)**. With the short root first, plot (a+2b,a). The outer orbit has eight points of multiplicity one and the inner orbit has four of multiplicity two.

```text
  y     x = −3  −1   1   3
  3              1   1
  1          1   2   2   1
 −1          1   2   2   1
 −3              1   1
```

**A₂, highest weight (2,2)**. Plot (a,a+2b). The nineteen weights have total multiplicity 27. The zero weight has multiplicity three.

```text
  y     x = −4 −3 −2 −1  0  1  2  3  4
  6                1     1     1
  3             1     2     2     1
  0          1     2     3     2     1
 −3             1     2     2     1
 −6                1     1     1
```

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

## Chapter VII — Chevalley Algebras and Groups (§§25–27, pp. 145–164)

The contents on pp. xi–xii give §25 Chevalley basis of L (25.1–5), §26 Kostant’s Theorem (26.1–4) and §27 Admissible lattices (27.1–5). References begin on p. 165. The staged scan's PDF pages 157–176 contain 19 headed blocks and 24 exercises. The construction and survey in §§27.4–5 have no separate headed result. The chapter starts with a semisimple algebra over an algebraically closed field of characteristic zero and explicitly changes base for reduction.

| Node | Source | Declaration | Status | Scope |
|---|---|---|---|---|
| `Proposition 25.1` | §25, p. 145 | `string_lengths` `rootPairing_length_ratio_25_1c` | `done` | String pairing, two lengths and length ratio. Part (c) in rootString_length_ratio_25_1c. |
| `Lemma 25.2` | §25, p. 146 | `TauCeti.lie_f_lie_e_eq_nsmul_of_mem_rootSpace` | `done` | Double bracket on a root string. |
| `Proposition 25.2` | §25, p. 146 | `exists_rootVectors_chevalley_abc` | `done` | Normalized opposite vectors, signs and square identity. |
| `Theorem 25.2` | §25, p. 147 | `chevalley_table` | `done` | Chevalley multiplication table including integral coroot expansion. |
| `Proposition 25.5` | §25, p. 149 | `adDividedPower_mem_chevalleyLieLattice` | `done` | Adjoint divided powers preserve the integral form. |
| `Ex. 25.1` | §25, p. 150 | `RootPairing.InvariantForm.chainTopCoeff_mul_apply_root_self_eq` | `done` | Rank two proof via the five cases of `chainCoeff_cases_of_root_add_mem` at the pin. |
| `Ex. 25.2` | §25, p. 150 | `normalize_classical` | `done` | Uniform square equation on the nonzero root lines, with the simple coroots of Exercise 14.7. Assumes the §1.2 eigenvectors as input, without tabulating matrix scalars by type. |
| `Ex. 25.3` | §25, p. 150 | `all_strings` `string_symmetry` | `done` | Structure constants for genuine root sums, zero forward lengths for absent sums and explicit endpoints for opposite roots. |
| `Ex. 25.4` | §25, p. 150 | `simply_laced_sign` | `done` | Simply laced signs |
| `Ex. 25.5` | §25, p. 150 | `integral_form_independent` | `done` | Integral form independence for fixed Cartan via the Serre presentation and conjugacy of involutions. |
| `Ex. 25.6` | §25, p. 150 | `BTwo.signs` | `done` | All fourteen equations and four opposite brackets in the integral symplectic model B₂ = C₂. |
| `Ex. 25.7` | §25, p. 151 | `Compact.compact_form` `Compact.closed` | `done` | Real bracket closure, complex basis, Killing form restriction by trace and strict negativity by opposite-root orthogonality. |
| `Ex. 25.8` | §25, p. 151 | `TypeA.simple` `two_solvable` `radical_eq_center` `exercise_2_3_sl` | `done` | Standard trace-zero matrix model. Three successive brackets isolate an off-diagonal entry also in characteristic two. Chapter I identifies the center and handles rank one. |
| `Ex. 25.9` | §25, p. 151 | `TypeA.projective` `elementary` `kernel` | `done` | Trace-zero model. Elementary conjugations have the integral quadratic root polynomial. The kernel consists of scalar matrices by SpecialLinearGroup.mem_center_iff. |
| `Ex. 25.10` | §25, p. 151 | `seven_dimensional` `project` | `done` | Octonion derivation model of §19.3, with quotient the adjoint module of sl₃ modulo scalars. Uses this split model directly without a new tensor identification. |
| `Ex. 25.11` | §25, p. 151 | `chevalleyGroupAdjointLieEquiv` | `done` | Group action by Lie automorphisms |
| `Ex. 25.12` | §25, p. 151 | `wrong_sign` | `done` | No. In the §19.6 repaired frame the first short pair fails the sl₂ triple identity. |
| `Lemma 26.1` | §26, p. 152 | `intValuedBinomialBasis` | `done` | Integer-valued polynomial basis |
| `Lemma 26.2` | §26, p. 153 | `LieHom.dividedPower_map_e_mul_dividedPower_map_f` | `done` | Rank one straightening |
| `Corollary 26.2` | §26, p. 153 | `ringChoose_coroot_mem_rootSubring` | `done` | Cartan binomials in the root subring |
| `Lemma 26.3A` | §26, p. 154 | `tensor_stable` | `done` | Tensor stability |
| `Corollary 26.3` | §26, p. 154 | `adjoint_tensor_step` | `done` | Adjoint tensor powers by base and induction step. |
| `Lemma 26.3B` | §26, p. 154 | `closedSubsetSubringBasis` | `done` | Closed asymmetric subsets |
| `Lemma 26.3C` | §26, p. 155 | `dividedPower_mul_dividedPower_sub_comm_mem_lowDegSpan` | `done` | Lower height commutator |
| `Lemma 26.3D` | §26, p. 155 | `translate_polynomial` | `done` | Polynomial translation |
| `Theorem 26.4` | §26, p. 156 | `kostantSubringBasis` | `done` | Integral PBW basis |
| `Ex. 26.1` | §26, p. 157 | `exercise_26_1_first` `exercise_26_1_counterexample` `exercise_26_1_guarded` | `done` | Hold closed by coordinator ruling 2026-12-14. The first assertion holds for all weights. The second fails because the two integral spans coincide for m = 0. For m > 0 the §22.2 rescaling uses the Killing dual f/4. Stability is tested on all root divided powers. |
| `Ex. 26.2` | §26, p. 157 | `integral_word` `word_shift` `multiplicity_matrix` `A2.zero_weight` | `done` | In the simple quotient using the primitive top line from §27.1. The weight shift and integrality of every balanced word are proved directly. The rank formula takes PBW spanning and the separation test from Exercise 20.9 as inputs. No automatic enumeration of PBW words. Adjoint A₂ at zero has matrix [[1,1],[-1,2]] of rank two. |
| `Lemma 27.1` | §27, p. 158 | `exists_intValued_mvPolynomial_sep` | `done` | Integral weight separation |
| `Theorem 27.1` | §27, p. 158 | `weightSpace_inter_directSum_of_isKostantInvariant` `exists_isAdmissibleLattice` | `done` | Weight splitting and existence |
| `Lemma 27.2` | §27, p. 159 | `ad_dividedPower_apply_uea` | `done` | Adjoint divided power expansion |
| `Proposition 27.2` | §27, p. 160 | `isAdmissibleLattice_stabilizerLattice_and_decomposition` `stabilizerLattice_eq_of_moduleWeightLattice_eq` | `done` | Faithful stabilizer decomposition and independence |
| `Proposition 27.3` | §27, p. 162 | `minAdmissibleLattice_le_and_le_maxAdmissibleLattice` | `done` | Normalized lattice bounds |
| `Ex. 27.1` | §27, p. 163 | `full_intersection` `weight_lattice` | `done` | Weight intersections |
| `Ex. 27.2` | §27, p. 163 | `realize_overlattice` | `done` | Over the book’s algebraically closed field, apply Exercise 21.5 to the dual of the toral intersection. |
| `Ex. 27.3` | §27, p. 163 | `tensor_admissible` `stabilizer_stable` | `done` | Tensor lattice and alternative stabilizer proof |
| `Ex. 27.4` | §27, p. 163 | `stabilizer_parity` | `done` | Monomial lattice in Chevalley coordinates, n positive by the faithfulness convention on p. 159. |
| `Ex. 27.5` | §27, p. 163 | `rank_one_base_change` | `done` | Actual Lie equivalence induced by inclusion. Takes the rank-one decomposition of Proposition 27.2 as input, including integrality of the weight 2 on the toral part. |
| `Ex. 27.6` | §27, p. 164 | `Binary.groups` `Binary.universal` `Binary.adjoint` `Binary.root_expansion` | `done` | Monomial lattice model for positive highest weight. Parity distinguishes the weight lattices. Other lattice choices would use §27.5(1), stated without proof in the book. |
| `Ex. 27.7` | §27, p. 164 | `irreducible_below` | `done` | Standard monomial model over any field with n below the characteristic. |
| `Ex. 27.8` | §27, p. 164 | `extremes` `diagonal_basis` `ordinary_action` `minimal_index` | `done` | Monomial realization. Extremal lattices bounded by divided powers and Cartan binomials, with respective coordinates binomial and one. Index computed in the free abelian group on the monomial basis. |
| `Ex. 27.9` | §27, p. 164 | `intermediate_basis` `edge_coefficients` `intermediate` | `done` | Reflection and factorial product proved by `intermediate` and `edge_coefficients` for positive diagonal generators. Cartan binomials extract the coordinates of an arbitrary normalized lattice. Signs are absorbed into the choice of generators. |
| `Ex. 27.10` | §27, p. 164 | `criterion` `four_classification` | `done` | Diagonal coordinates with positive generators (signs do not affect the span). Both divided-power divisibilities and all eight possibilities at weight four. |
