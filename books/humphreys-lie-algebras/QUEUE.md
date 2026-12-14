# Queue — Open Targets and Holds (`humphreys-lie-algebras`)

**Book complete.** Chapters I–VII have 42, 76, 81, 40, 33, 91 and 43 blocks done respectively. **406 done, 0 held, 0 open.**

Ticket: `derekblair/formalize-everything#69`.

## Current Milestone (`PIN-CHEVALLEY-GROUP-25-5`)

- **Proved, landed (merged in FE PR #151, `a38edfc7`):** Ch. VII, §§25.4–25.5 (`Humphreys/Ch7/ChevalleyGroup25_5.lean`) — Chevalley algebra `L(F) = F ⊗[ℤ] L(ℤ)` and `finrank_chevalleyAlgebra`, Proposition 25.5 (`adDividedPowerEnd` & `adDividedPower_mem_chevalleyLieLattice`), root exponentials `expAdRootEnd` with one-parameter group law and Lie-bracket preservation, universal `ℤ[T]` matrix `expAdRootPolyMatrix` with `det = 1` and specialization to arbitrary `[CommRing F]`, adjoint Chevalley group `chevalleyGroupAdjoint` with universal generation, `Aut_F(L(F))` action (`chevalleyGroupAdjointLieEquiv`), faithful `SL` embedding (`chevalleyGroupAdjointToSL` & `chevalleyGroupAdjointToSL_injective`), and unconditional existence `exists_chevalleyGroupAdjoint` (8 defs + 7 public theorems = 15 public declarations, 0 `sorry`; coordinator errata `[B-1]`/`[B-2]`/`[B-3]` applied).
- **Proved, landed (merged in FE PR #149, `086fc61`):** Ch. VII, §26.1 (`Humphreys/Ch7/BinomialBasis26_1.lean`) — Lemma 26.1 integer-valued polynomial binomial `ℤ`-basis with coordinatewise degree bounds, subring generation, bundled `Module.Basis`, and univariate `ℓ = 1` specialization (3 definitions + 4 public theorems, 0 `sorry`).
- **Proved, landed (merged in FE PR #150, `665faebc`):** Ch. VII, §26.3 Lemma B (`Humphreys/Ch7/ClosedSubsetBasis26_3B.lean`) — PBW `K`-linear independence of ordered `Ψ`-monomials, spanning and unique `ℤ`-expansion of `closedSubsetSubring H Ψ x` for arbitrary closed asymmetric root subsets `Ψ ⊆ Φ` and arbitrary orderings `ψOrd : Fin s ≃ ↥Ψ`, bundled `Module.Basis (Fin s → ℕ) ℤ (closedSubsetSubring H Ψ x)`, and Humphreys's canonical `Φ⁺` / two-root-cone examples (5 defs + 4 public theorems + 1 frozen private theorem, 0 `sorry`).
- **Proved, landed (merged in FE PR #148, `a138dbbc`):** Ch. VII, §25.1(c) & §25.2(c) (`Humphreys/Ch7/SquareIdentity25_2c.lean`) — Proposition 25.1(c) (abstract `RootPairing.InvariantForm` & Killing-form `(L, H)` squared-length ratio), universal Proposition 25.2(c) (under `IsSl2System` + scalar `(b)`), `(r + 1)²` reduction, `IsChevalleySystem` specialization, and unconditional Proposition 25.2(a)–(b)–(c) (6 theorems, 0 `sorry`).
- **Landed Ch. VII foundations:** Ch. VII, §25.2(a)–(b) (`Humphreys/Ch7/ChevalleyBasis25_2.lean`, PR #122), §25.1(c) & §25.2(c) (`Humphreys/Ch7/SquareIdentity25_2c.lean`, PR #148, `a138dbbc`), §25.4–25.5 (`Humphreys/Ch7/ChevalleyGroup25_5.lean`, PR #151, `a38edfc7`), §26.1 Lemma 26.1 (`Humphreys/Ch7/BinomialBasis26_1.lean`, PR #149, `086fc61`), §26.3 Lemma B (`Humphreys/Ch7/ClosedSubsetBasis26_3B.lean`, PR #150, `665faebc`), §26.4 (`Humphreys/Ch7/KostantTheorem26_4.lean`, PR #124), §27.1 (`Humphreys/Ch7/AdmissibleLattice27_1.lean`, PR #129, `a790602f`), §27.2 (`Humphreys/Ch7/StabilizerLattice27_2.lean`, PR #131, `b9b927dd`), and §27.3 (`Humphreys/Ch7/LatticeVariation27_3.lean`, PR #132).
- **Fidelity holds:** `0` open in Chapter I (all 5 Ch. I holds closed by coordinator ruling 2026-12-12; plus 1 prose-level `char F = 2` caveat on §1.2 `B_ℓ`); **`0` open in Chapter II** (all 4 Ch. II holds `Ex. 6.5(b)`, `Ex. 7.1`, `Ex. 7.7(b)`, `Ex. 8.11` closed by coordinator ruling 2026-12-13; plus 2 prose-level slips noted on §4.2 p. 17 citation and §7.2 pp. 33–34 `τ` sign); **`0` open in Chapter III** (sole Ch. III hold `Ex. 13.5` closed by coordinator ruling 2026-12-13; plus 1 prose-level typo noted on §12.1 p. 65 `E₈` lattice `I''`); **0 open in Chapter IV** (Ex. 15.1, with a characteristic-two counterexample and guarded repair), plus a prose correction in §16.1 on p. 82. **0 open in Chapter V** (Exercise 19.6, basis normalization). `0` in landed Pin Milestones.

---

# Chapter I — Fidelity Holds (Printed pp. 1–14 / PDF pp. 13–26; All 5 Closed by Coordinator Ruling 2026-12-12)

All **8 / 8** main-text headed theorem/proposition/lemma/corollary blocks (**14 / 14** lettered parts: `Prop. 2.2(a)–(c)`, `Prop. 3.1(a)–(c)`, `Prop. 3.2(a)–(c)`, `Thm. 3.2`, `Lem. 3.2`, `Thm. 3.3`, `Cor. 3.3`, `Lem. 3.3`) in Chapter I are proved literally as printed with zero holds. Among the **34** numbered Chapter I exercises (`1.1`–`1.12`, `2.1`–`2.12`, `3.1`–`3.10`), **29 / 34** are proved literally as printed and the **5** source-fidelity holds (`Ex. 1.8`, `Ex. 1.9`, `Ex. 1.10`, `Ex. 3.8`, `Ex. 3.9`) — each backed by kernel-proved counterexample(s) and repaired theorem(s) with explicit guard — were **accepted as closed by coordinator ruling 2026-12-12**, bringing Chapter I to **42 / 42 blocks `done` / 0 `held` / 0 `open`** (**48 / 48 lettered items `done`**).

> **Prose-level `char F = 2` note (§1.2, printed p. 3, `B_ℓ = o(2ℓ + 1, F)`):** Printed p. 1 declares *"In this chapter $\mathsf{F}$ denotes an arbitrary (commutative) field"*, yet §1.2 (p. 3) writes that $s x = -x^t s$ for $s = \operatorname{diag}(1, J_D)$ forces $a = 0$, $n^t = -n$, $p^t = -p$ with total dimension $2\ell^2 + \ell$. When $\operatorname{char} \mathsf{F} = 2$, $a = -a$ holds for every $a \in \mathsf{F}$ and skew-symmetric blocks become symmetric (arbitrary diagonals), raising the dimension by $1 + 2\ell$ to $2\ell^2 + 3\ell + 1$. `Humphreys/Ch1/Definitions1.lean` kernel-proves both `HumphreysCh1.finrank_humphreysTypeB` ($\dim B_\ell = 2\ell^2 + \ell$ for `(2 : F) ≠ 0`) and `HumphreysCh1.finrank_humphreysTypeB_of_charTwo` ($\dim B_\ell = 2\ell^2 + 3\ell + 1$ for `(2 : F) = 0`).

---

## Ch. I, Exercise 1.8 (§1, printed p. 5) — omitted `char F ≠ 2` hypothesis (fidelity hold)

- **Printed statement (p. 5, referring to §1.2 p. 3):** *"Verify the stated dimension of $\mathsf{D}_\ell$."* (§1.2, p. 3: *"We leave it as an exercise for the reader to construct a basis and to verify that $\dim \mathfrak{o}(2\ell, \mathsf{F}) = 2\ell^2 - \ell$ (Exercise 8)."*)
- **Exact blocker:** Printed p. 1 sets $\mathsf{F}$ to be an arbitrary field in Chapter I. When $\operatorname{char} \mathsf{F} = 2$, $-1 = 1$, so the skew-symmetry conditions $n^t = -n$ and $p^t = -p$ coincide with the symmetry conditions $n^t = n$ and $p^t = p$ of $\mathfrak{sp}(2\ell, \mathsf{F})$. Hence $\mathfrak{o}(2\ell, \mathsf{F}) = \mathfrak{sp}(2\ell, \mathsf{F})$ (`HumphreysCh1.typeD_eq_sp_of_charTwo`) has dimension $2\ell^2 + \ell \ne 2\ell^2 - \ell$ for every $\ell \ge 1$.
- **Kernel-proved declarations in `Humphreys/Ch1/Definitions1.lean` & `Humphreys/Ch1/Exercises1.lean`:**
  - `HumphreysCh1.exercise_1_8_charTwo_counterexample`: proves over `ZMod 2` that for all `ℓ ≥ 1`, `Module.finrank (ZMod 2) (typeD (Fin ℓ) (ZMod 2)) = 2 * ℓ ^ 2 + ℓ` and `Module.finrank (ZMod 2) (typeD (Fin ℓ) (ZMod 2)) ≠ 2 * ℓ ^ 2 - ℓ`.
  - `HumphreysCh1.typeDStdBasis`, `HumphreysCh1.finrank_typeD`, `HumphreysCh1.exercise_1_8`: construct Humphreys's explicit basis of `typeD (Fin ℓ) F` and prove `Module.finrank F (typeD (Fin ℓ) F) = 2 * ℓ ^ 2 - ℓ` whenever `(2 : F) ≠ 0`.
- **Status:** Closed by coordinator ruling 2026-12-12 (counterexample over `ZMod 2` + repaired theorem with explicit guard `(2 : F) ≠ 0`).

---

## Ch. I, Exercise 1.9 (§1, printed p. 5) — literal claim fails at `D₁ = o(2, F)` (fidelity hold)

- **Printed statement (p. 5):** *"When $\operatorname{char} \mathsf{F} = 0$, show that each classical algebra $L = \mathsf{A}_\ell, \mathsf{B}_\ell, \mathsf{C}_\ell$, or $\mathsf{D}_\ell$ is equal to $[LL]$. (This shows again that each algebra consists of trace $0$ matrices.)"*
- **Exact blocker:** For $\ell = 1$, $\mathsf{D}_1 = \mathfrak{o}(2, \mathsf{F})$ (with $s = \begin{pmatrix}0&1\\1&0\end{pmatrix}$) has dimension $2 \cdot 1^2 - 1 = 1$ whenever $\operatorname{char} \mathsf{F} \ne 2$ (in particular when $\operatorname{char} \mathsf{F} = 0$): it consists solely of diagonal matrices $\operatorname{diag}(a, -a)$, so it is 1-dimensional abelian and $[\mathsf{D}_1, \mathsf{D}_1] = 0 \ne \mathsf{D}_1$.
- **Kernel-proved declarations in `Humphreys/Ch1/Exercises1.lean`:**
  - `HumphreysCh1.exercise_1_9_typeD1_counterexample`: proves for every field `F` with `(2 : F) ≠ 0` (in particular every `CharZero` field) that `typeD (Fin 1) F` has `derivedSeries F (typeD (Fin 1) F) 1 = ⊥ ≠ ⊤`.
  - `HumphreysCh1.exercise_1_9_typeA`, `HumphreysCh1.exercise_1_9_typeB`, `HumphreysCh1.exercise_1_9_typeC`, `HumphreysCh1.exercise_1_9_typeD`: prove `[L, L] = L` (`derivedSeries F L 1 = ⊤`) for `A_ℓ`, `B_ℓ`, `C_ℓ` (`ℓ ≥ 1`) and `D_ℓ` (`ℓ ≥ 2`) over every field `F` with `(2 : F) ≠ 0` (stronger than printed `char F = 0`).
- **Status:** Closed by coordinator ruling 2026-12-12 (counterexample at `D₁ = o(2, F)` + repaired theorems with explicit guard `2 ≤ ℓ` for `D_ℓ`, under `(2 : F) ≠ 0`).

---

## Ch. I, Exercise 1.10 (§1, printed p. 6) — omitted `char F ≠ 2` hypothesis & open-ended `D₂` prompt (fidelity hold)

- **Printed statement (p. 6):** *"For small values of $\ell$, isomorphisms occur among certain of the classical algebras. Show that $\mathsf{A}_1, \mathsf{B}_1, \mathsf{C}_1$ are all isomorphic, while $\mathsf{D}_1$ is the one dimensional Lie algebra. Show that $\mathsf{B}_2$ is isomorphic to $\mathsf{C}_2$, $\mathsf{D}_3$ to $\mathsf{A}_3$. What can you say about $\mathsf{D}_2$?"*
- **Exact blockers:**
  1. **Characteristic 2 failure:** Under Chapter I's standing arbitrary-field convention (p. 1), every assertion involving $\mathsf{B}_\ell$ or $\mathsf{D}_\ell$ fails when $\operatorname{char} \mathsf{F} = 2$: over $\mathbb{F}_2$, $\dim \mathsf{B}_1 = 6 \ne 3 = \dim \mathsf{A}_1$, $\dim \mathsf{D}_1 = 3 \ne 1$, $\dim \mathsf{B}_2 = 15 \ne 10 = \dim \mathsf{C}_2$, and $\dim \mathsf{D}_3 = 21 \ne 15 = \dim \mathsf{A}_3$, making all four orthogonal isomorphisms/dimension claims impossible. (Only $\mathsf{A}_1 \cong \mathsf{C}_1$ holds in all characteristics.)
  2. **Open-ended prompt:** The final sentence *"What can you say about $\mathsf{D}_2$?"* is an open-ended question rather than a fixed proposition (mathematically, $\mathsf{D}_2 \cong \mathsf{A}_1 \times \mathsf{A}_1$ for $\operatorname{char} \mathsf{F} \ne 2$).
- **Kernel-proved declarations in `Humphreys/Ch1/Exercises1.lean`:**
  - `HumphreysCh1.exercise_1_10_charTwo_counterexamples`: proves over `ZMod 2` all five dimension mismatches ruling out the orthogonal isomorphisms in characteristic 2: `finrank (humphreysTypeB 1) ≠ finrank (sl (Fin 2))` (`6 ≠ 3`), `finrank (typeD (Fin 1)) ≠ 1` (`3 ≠ 1`), `finrank (humphreysTypeB 2) ≠ finrank (sp (Fin 2))` (`15 ≠ 10`), `finrank (typeD (Fin 3)) ≠ finrank (sl (Fin 4))` (`21 ≠ 15`), and `finrank (typeD (Fin 2)) ≠ finrank (sl (Fin 2) × sl (Fin 2))` (`10 ≠ 6`).
  - `HumphreysCh1.exercise_1_10_A1_equiv_C1`: proves `sl (Fin 2) F ≃ₗ⁅F⁆ sp (Fin 1) F` over an arbitrary field `F` (including `char F = 2`).
  - `HumphreysCh1.exercise_1_10_A1_equiv_B1`, `HumphreysCh1.exercise_1_10_D1`, `HumphreysCh1.exercise_1_10_D2_equiv_A1_prod_A1`, `HumphreysCh1.exercise_1_10_A3_equiv_D3`, `HumphreysCh1.exercise_1_10_C2_equiv_B2`: prove all remaining isomorphisms (`A₁ ≃ B₁`, `dim D₁ = 1`, `D₂ ≃ A₁ × A₁`, `A₃ ≃ D₃`, `C₂ ≃ B₂`) for every field `F` with `(2 : F) ≠ 0`.
- **Status:** Closed by coordinator ruling 2026-12-12 (counterexamples over `ZMod 2` + repaired isomorphisms with explicit guard `(2 : F) ≠ 0` and `D₂ ≃ A₁ × A₁` for the open-ended `D₂` prompt).

---

## Ch. I, Exercise 3.8 (§3, printed p. 14) — omitted `L ≠ 0` hypothesis (fidelity hold)

- **Printed statement (p. 14):** *"Let $L$ be nilpotent. Prove that $L$ has an ideal of codimension $1$."*
- **Exact blocker:** The zero Lie algebra $L = 0$ (`HumphreysCh1.AbelianLie PUnit`) is finite-dimensional and nilpotent, yet every ideal $K \trianglelefteq 0$ satisfies $\dim(0 / K) = 0 \ne 1$, so $L = 0$ has no ideal of codimension $1$. (Compare Proposition 3.2(c) on p. 12, which explicitly writes *"If $L$ is nilpotent and nonzero..."*.)
- **Kernel-proved declarations in `Humphreys/Ch1/SolvableNilpotent3.lean`:**
  - `HumphreysCh1.exercise_3_8_counterexample`: proves `LieRing.IsNilpotent (AbelianLie PUnit) ∧ ¬ ∃ K : LieIdeal F (AbelianLie PUnit), Module.finrank F (AbelianLie PUnit ⧸ K) = 1`.
  - `HumphreysCh1.exercise_3_8_repaired`: proves `∃ K : LieIdeal F L, Module.finrank F (L ⧸ K) = 1` for every finite-dimensional nonzero nilpotent Lie algebra (`[FiniteDimensional F L] [Nontrivial L] [LieRing.IsNilpotent L]`).
- **Status:** Closed by coordinator ruling 2026-12-12 (counterexample at `L = 0` + repaired theorem with explicit guard `[Nontrivial L]`).

---

## Ch. I, Exercise 3.9 (§3, printed p. 14) — omitted `L ≠ 0` hypothesis (fidelity hold)

- **Printed statement (p. 14):** *"Prove that every nilpotent Lie algebra $L$ has an outer derivation (see (1.3)), as follows: Write $L = K + \mathsf{F}x$ for some ideal $K$ of codimension one (Exercise 8). Then $C_L(K) \ne 0$ (why?). Choose $n$ so that $C_L(K) \subset L^n$, $C_L(K) \not\subset L^{n+1}$, and let $z \in C_L(K) - L^{n+1}$. Then the linear map $\delta$ sending $K$ to $0$, $x$ to $z$, is an outer derivation."*
- **Exact blocker:** The zero Lie algebra $L = 0$ (`HumphreysCh1.AbelianLie PUnit`) is finite-dimensional and nilpotent, yet its only derivation is $0 = \operatorname{ad} 0$, which is inner; hence $L = 0$ has no outer derivation (and the first step of the printed hint already fails via Exercise 3.8).
- **Kernel-proved declarations in `Humphreys/Ch1/SolvableNilpotent3.lean`:**
  - `HumphreysCh1.exercise_3_9_counterexample`: proves `LieRing.IsNilpotent (AbelianLie PUnit) ∧ ∀ δ : LieDerivation F (AbelianLie PUnit) (AbelianLie PUnit), IsInnerDerivation δ`.
  - `HumphreysCh1.exercise_3_9_repaired`: proves `∃ δ : LieDerivation F L L, IsOuterDerivation δ` for every finite-dimensional nonzero nilpotent Lie algebra (`[FiniteDimensional F L] [Nontrivial L] [LieRing.IsNilpotent L]`), following Humphreys's Jacobson hint verbatim.
- **Status:** Closed by coordinator ruling 2026-12-12 (counterexample at `L = 0` + repaired theorem with explicit guard `[Nontrivial L]`).

---

# Chapter II — Fidelity Holds (Printed pp. 15–41 / PDF pp. 27–53; All 4 Closed by Coordinator Ruling 2026-12-13)

All **33 / 33** main-text headed theorem/proposition/lemma/corollary blocks (**54 / 54** lettered parts: `Thm. 4.1`, `Cor. 4.1A/B/C`, `Prop. 4.2(a)–(c)`, `Lem. 4.2A/B`, `Lem. 4.3`, `Thm. 4.3`, `Cor. 4.3`, `Lem. 5.1`, `Thm. 5.1`, `Thm. 5.2`, `Cor. 5.2`, `Thm. 5.3`, `Schur's Lemma (§6.1)`, `Lem. 6.3`, `Thm. 6.3`, `Thm. 6.4`, `Cor. 6.4`, `Lem. 7.1`, `Lem. 7.2(a)–(c)`, `Thm. 7.2(a)–(c)`, `Cor. 7.2`, `Lem. 8.1`, `Prop. 8.1`, `Cor. 8.1`, `Lem. 8.2`, `Prop. 8.2`, `Cor. 8.2`, `Prop. 8.3(a)–(g)`, `Prop. 8.4(a)–(f)`, `Thm. 8.5(a)–(d)`) in Chapter II are proved literally as printed with zero holds. Among the **43** numbered Chapter II exercises (`4.1`–`4.8`, `5.1`–`5.8`, `6.1`–`6.9`, `7.1`–`7.7`, `8.1`–`8.11`), **39 / 43** are proved literally as printed and the **4** source-fidelity holds (`Ex. 6.5(b)`, `Ex. 7.1`, `Ex. 7.7(b)`, `Ex. 8.11`) — each backed by a kernel-proved counterexample to the literal printed statement and a kernel-proved repaired theorem with explicit guard — were **accepted as closed by coordinator ruling 2026-12-13**, bringing Chapter II to **76 `done` / 0 `held` / 0 `open`** out of **76** blocks (**97 `done` / 0 `held` / 0 `open`** out of **97** lettered items).

> **Prose-level notes in Chapter II (non-holds):**
> 1. **§4.2, printed p. 17 (simultaneous diagonalization citation):** Printed prose cites *"(Exercise 2)"* for simultaneous diagonalization of commuting semisimple endomorphisms, when the actual exercise is Exercise 5 (p. 21). Both the §4.2 prose claim (`HumphreysCh2.exists_basis_simultaneous_diag_of_commute`) and Exercise 4.5 (`HumphreysCh2.exercise_4_5_commute`) are kernel-proved in `Humphreys/Ch2/LieAndCartan4.lean`.
> 2. **§7.2, printed pp. 33–34 (Weyl symmetry `τ` sign):** Printed prose defines $\tau = \exp \phi(x) \exp \phi(-y) \exp \phi(x)$ and asserts $\tau(v_i) = v_{m-i}$ on the Humphreys basis $(v_0, \dots, v_m)$ of an irreducible $\mathfrak{sl}(2, \mathsf{F})$-module $V(m)$, omitting the sign $(-1)^{m - i}$ (e.g. for $m = 1$, $\tau(v_0) = -v_1$ and $\tau(v_1) = v_0$). `Humphreys/Ch2/Sl2Representations7.lean` kernel-proves the exact formula `HumphreysCh2.weyl_tau_on_irreducible`: $\tau \phi(h) = -\phi(h) \tau$ and $\tau(v_i) = (-1)^{m - i} v_{m - i}$.

---

## Ch. II, Exercise 6.5(b) (§6, printed p. 30) — literal claim fails at `D₁ = o(2, F)` (fidelity hold)

- **Printed statement (p. 30):** *"Prove that all the classical linear Lie algebras (1.2) are semisimple."* (Parts `(a)`, `(c)`, `(d)` and the reductive examples of `Ex. 6.5` hold literally as printed.)
- **Exact blocker:** Just as in Ch. I `Ex. 1.9`, for $\ell = 1$ the classical orthogonal algebra $\mathsf{D}_1 = \mathfrak{o}(2, \mathsf{F})$ is 1-dimensional and abelian (whenever $\operatorname{char} \mathsf{F} \ne 2$, in particular under Chapter II's standing $\operatorname{char} \mathsf{F} = 0$ convention), so $\operatorname{Rad}(\mathsf{D}_1) = \mathsf{D}_1 \ne 0$ and $\mathsf{D}_1$ is not semisimple.
- **Kernel-proved declarations in `Humphreys/Ch2/CompleteReducibility6.lean`:**
  - `HumphreysCh2.exercise_6_5_b_counterexample`: proves for every field `F` with `(2 : F) ≠ 0` that `Module.finrank F (typeD (Fin 1) F) = 1 ∧ IsLieAbelian (typeD (Fin 1) F) ∧ ¬ LieAlgebra.HasTrivialRadical F (typeD (Fin 1) F)`.
  - `HumphreysCh2.exercise_6_5_b_repaired`: proves `LieAlgebra.HasTrivialRadical F` for `A_ℓ` (`ℓ ≥ 1`), `B_ℓ` (`ℓ ≥ 1`), `C_ℓ` (`ℓ ≥ 1`), and `D_ℓ` (`ℓ ≥ 2`) under `[CharZero F] [IsAlgClosed F]`.
  - `HumphreysCh2.exercise_6_5_examples`, `HumphreysCh2.exercise_6_5_a`, `HumphreysCh2.exercise_6_5_c`, `HumphreysCh2.exercise_6_5_d`: prove the remaining parts of Exercise 6.5 literally.
- **Status:** Closed by coordinator ruling 2026-12-13 (counterexample at `D₁ = o(2, F)` + repaired theorem with explicit rank guard `2 ≤ ℓ` for `D_ℓ` and `1 ≤ ℓ` for `A_ℓ, B_ℓ, C_ℓ`).

---

## Ch. II, Exercise 7.1 (§7, printed p. 34) — omitted `V ≠ 0` hypothesis (fidelity hold)

- **Printed statement (p. 34):** *"Suppose $V$ is a finite dimensional $\mathfrak{sl}(2, \mathsf{F})$-module. Use Lie's Theorem to prove directly that $V$ has a maximal vector (consider the 2-dimensional subalgebra spanned by $h, x$)."*
- **Exact blocker:** By Humphreys's definition (§7.2, p. 32), a maximal vector is a **nonzero** vector $v \in V_\lambda$ annihilated by $x$. The zero module $V = 0$ (`PUnit`) is a finite-dimensional $\mathfrak{sl}(2, \mathsf{F})$-module with no nonzero vectors, hence has no maximal vector. (Compare §4.1 Theorem 4.1 on p. 15, which explicitly assumes $V \ne 0$.)
- **Kernel-proved declarations in `Humphreys/Ch2/Sl2Representations7.lean`:**
  - `HumphreysCh2.exercise_7_1_counterexample`: proves that the zero `sl(2, F)`-module `PUnit` satisfies `¬ ∃ (v : PUnit) (lam : F), IsMaximalVector v lam`.
  - `HumphreysCh2.exercise_7_1_repaired`: proves `∃ (v : V) (lam : F), IsMaximalVector v lam` for every nonzero finite-dimensional `sl(2, F)`-module (`[Nontrivial V]`), directly via Lie's Theorem applied to the 2-dimensional solvable Borel subalgebra `B = span{h, x}`.
- **Status:** Closed by coordinator ruling 2026-12-13 (counterexample at `V = 0` + repaired theorem with explicit guard `[Nontrivial V]`).

---

## Ch. II, Exercise 7.7(b) (§7, printed p. 34) — literal claim fails at `i = 0` (`λ = -1`) (fidelity hold)

- **Printed statement (p. 34):** *"If $\lambda + 1 = i$ is a nonnegative integer (e.g., $\lambda = -1, i = 0$), prove that $v_i$ is a maximal vector of $Z(\lambda)$, and use the universal property of $Z(\lambda - 2i)$ to find a nonzero homomorphism $\phi : Z(\lambda - 2i) \to Z(\lambda)$. Show that $\phi$ is injective, $\operatorname{Im} \phi$ is irreducible, and $Z(\lambda) / \operatorname{Im} \phi$ is irreducible of dimension $i$ (so Weyl's Theorem fails for infinite dimensional modules)."* (Parts `(a)` and `(c)` hold literally as printed.)
- **Exact blocker:** When $i = 0$ and $\lambda = -1$ (the very case cited parenthetically by Humphreys), $\lambda - 2i = -1 = \lambda$ and $\phi : Z(-1) \to Z(-1)$ sends $v_0 \mapsto v_0$, so $\phi = \operatorname{id}_{Z(-1)}$ and $\operatorname{Im} \phi = Z(-1)$. Consequently the quotient $Z(-1) / \operatorname{Im} \phi = 0$ is the zero module (dimension $0$), which is **not irreducible** under Humphreys's own definition (§6.1, p. 25: an irreducible module has *precisely two* submodules, $0$ and itself, so the zero module is excluded) and exhibits no failure of complete reducibility ($Z(-1)$ itself is irreducible).
- **Kernel-proved declarations in `Humphreys/Ch2/Sl2Representations7.lean`:**
  - `HumphreysCh2.exercise_7_7_b_counterexample`: proves at `i = 0` (`λ = -1`) that `φ = VermaSl2.vermaEmbed F 0` has `φ.range = ⊤`, `Subsingleton (VermaSl2 F (-1) ⧸ φ.range)`, and `¬ LieModule.IsIrreducible F (Sl2 F) (VermaSl2 F (-1) ⧸ φ.range)`.
  - `HumphreysCh2.exercise_7_7_b_repaired`: proves for every `i : ℕ` (`λ = i - 1`) that `v_i` is maximal, `φ(v_0) = v_i`, `φ` is injective, and `φ.range` is irreducible; and under the explicit guard `0 < i`, proves that `Z(λ) ⧸ φ.range` is irreducible (of dimension `i`) and `φ.range` has no complementary `sl(2, F)`-submodule in `Z(λ)`.
  - `HumphreysCh2.exercise_7_7_a`, `HumphreysCh2.exercise_7_7_c`: prove parts `(a)` and `(c)` literally.
- **Status:** Closed by coordinator ruling 2026-12-13 (counterexample at `i = 0, λ = -1` + repaired theorem with explicit guard `0 < i` for irreducibility of `Z(λ) / Im φ` and non-complete-reducibility).

---

## Ch. II, Exercise 8.11 (§8, printed p. 41) — omitted `α ≠ β` hypothesis (fidelity hold)

- **Printed statement (p. 41):** *"If $\alpha, \beta \in \Phi$ and $(\alpha, \beta) > 0$, prove that $\alpha - \beta$ is a root. Is the converse true?"*
- **Exact blocker:** The statement omits the hypothesis $\alpha \ne \beta$. For any root $\alpha \in \Phi$, positive-definiteness of the inner product on $E = \mathbb{R} \otimes_{\mathbb{Q}} E_{\mathbb{Q}}$ gives $(\alpha, \alpha) > 0$, yet $\alpha - \alpha = 0 \notin \Phi$ (by Theorem 8.5(a), $0 \notin \Phi$). As for the second question (*"Is the converse true?"*), the converse is **false** (even for $\alpha \ne \beta$): in $\mathsf{B}_2$, the roots $\alpha = \varepsilon_0$ and $\beta = -\varepsilon_1$ satisfy $(\alpha, \beta) = 0 \le 0$ yet $\alpha - \beta = \varepsilon_0 + \varepsilon_1 \in \Phi(\mathsf{B}_2)$.
- **Kernel-proved declarations in `Humphreys/Ch2/Exercises8.lean`:**
  - `HumphreysCh2.exercise_8_11_counterexample`: proves for every nonzero semisimple `L` and maximal toral `H` that there exists `α : H.root` with `0 < realInvForm H (rootToReal H α) (rootToReal H α)` and `rootToReal H α - rootToReal H α ∉ Set.range (rootToReal H)`.
  - `HumphreysCh2.exercise_8_11_repaired`: proves for every `α β : H.root` with explicit guard `α ≠ β` and `0 < realInvForm H (rootToReal H α) (rootToReal H β)` that `rootToReal H α - rootToReal H β ∈ Set.range (rootToReal H)` (and `LieAlgebra.rootSpace H (α - β) ≠ ⊥`).
  - `HumphreysCh2.exercise_8_11_converse_false`: proves in `B_2 = humphreysTypeB 2 F` that `α = ε_0` and `β = -ε_1` satisfy `α ≠ β`, `α - β ∈ Φ(B_2)`, and `realInvForm (diagB 2 F) (rootToReal α) (rootToReal β) = 0`.
- **Status:** Closed by coordinator ruling 2026-12-13 (counterexample at `α = β` + repaired theorem with explicit guard `α ≠ β` + `B_2` counterexample settling the converse question).

---

# Chapter III — Fidelity Holds (Printed pp. 42–72 / PDF pp. 54–84; Closed by Coordinator Ruling 2026-12-13)

All **30 / 30** main-text headed theorem/proposition/lemma/corollary blocks (**34 / 34** lettered parts: `Lem. 9.1`, `Lem. 9.2`, `Lem. 9.4`, `Lem. 10.1`, `Thm. 10.1`, `Thm.' 10.1`, `Lem. 10.2A`, `Cor. 10.2A`, `Lem. 10.2B`, `Cor. 10.2B`, `Lem. 10.2C`, `Cor. 10.2C`, `Thm. 10.3(a)–(e)`, `Lem. 10.3A`, `Lem. 10.3B`, `Lem. 10.4A`, `Lem. 10.4B`, `Lem. 10.4C`, `Lem. 10.4D`, `Prop. 11.1`, `Prop. 11.3`, `Thm. 11.4`, `Thm. 12.1`, `Lem. 13.2A`, `Lem. 13.2B`, `Lem. 13.3A`, `Lem. 13.3B`, `Lem. 13.4A`, `Lem. 13.4B`, `Lem. 13.4C`) in Chapter III are proved literally as printed with zero holds. Among the **51** numbered Chapter III exercises (`9.1`–`9.11`, `10.1`–`10.14`, `11.1`–`11.6`, `12.1`–`12.7`, `13.1`–`13.13`), **50 / 51** are proved literally as printed and the sole source-fidelity hold (`Ex. 13.5`) — backed by a kernel-proved counterexample on `G₂ × G₂` (`exercise_13_5_counterexample`) and a kernel-proved repaired theorem with explicit guard `R.IsIrreducible` (`exercise_13_5_injective_repaired`), alongside the literal `W`-invariance and `-1 ∈ W ↔ 2 • Λ ≤ Λ_r` theorems — was **accepted as closed by coordinator ruling 2026-12-13**, bringing Chapter III to **81 `done` / 0 `held` / 0 `open`** out of **81** blocks (**85 `done` / 0 `held` / 0 `open`** out of **85** lettered items).

> **Prose-level note in Chapter III (non-hold):**
> 1. **§12.1, printed p. 65 (`E₈` lattice `I''`):** Printed prose writes $I'' = \{\sum c_i \varepsilon_i \in I' \mid c + \sum c_i \in 2\mathbb{Z}\}$ with an extraneous $c$, contradicting the immediately following sentences (*"$\sum c_i$ is an even integer"*) and the printed simple root $\alpha_1 = \frac{1}{2}(\varepsilon_1 + \varepsilon_8) - \frac{1}{2}(\varepsilon_2 + \dots + \varepsilon_7)$ (whose coordinate sum is $-2 \in 2\mathbb{Z}$). `Humphreys/Ch3/Constructions12.lean` uses the intended even-coordinate-sum lattice (`e8DoubledSubgroup` / `rootSystemE8`), and Theorem 12.1 holds literally.

---

## Ch. III, Exercise 13.5 (§13, printed p. 71) — omitted irreducibility hypothesis for injectivity of `φ : Aut Φ / W → Aut(Λ / Λ_r)` (fidelity hold — closed by coordinator ruling 2026-12-13)

- **Printed statement (p. 71):** *"Prove that any subgroup $\Lambda'$ of $\Lambda$ containing $\Lambda_r$ is $\mathcal{W}$-invariant. Show that $\operatorname{Aut} \Phi / \mathcal{W}$ acts naturally on $\Lambda / \Lambda_r$, and that the resulting homomorphism $\phi : \operatorname{Aut} \Phi / \mathcal{W} \to \operatorname{Aut}(\Lambda / \Lambda_r)$ is injective. Deduce that $-1 \in \mathcal{W}$ if and only if $2\Lambda \subset \Lambda_r$ (which happens for which irreducible $\Phi$?)."*
- **Exact blocker:** The exercise does not assume $\Phi$ is irreducible until the parenthetical question at the very end. For reducible $\Phi$, $\phi : \operatorname{Aut} \Phi / \mathcal{W} \to \operatorname{Aut}(\Lambda / \Lambda_r)$ need **not** be injective: take $\Phi = \mathsf{G}_2 \times \mathsf{G}_2$ (`HumphreysCh3.rootSystemG2xG2` in $\mathbb{R}^4$). Because $\Lambda(\mathsf{G}_2) = \Lambda_r(\mathsf{G}_2)$, the fundamental group $\Lambda / \Lambda_r(\mathsf{G}_2 \times \mathsf{G}_2)$ is trivial (`Nat.card rootSystemG2xG2.fundamentalGroup = 1`), so $\operatorname{Aut}(\Lambda / \Lambda_r)$ is trivial; yet the orthogonal swap $(x, y) \mapsto (y, x)$ exchanging the two $\mathsf{G}_2$ factors lies in $\operatorname{Aut} \Phi \setminus \mathcal{W}$ (since every element of $\mathcal{W}(\mathsf{G}_2 \times \mathsf{G}_2) = \mathcal{W}(\mathsf{G}_2) \times \mathcal{W}(\mathsf{G}_2)$ preserves each factor). Hence $\ker \phi \ne 1$ and $\phi$ is not injective. (The same phenomenon occurs for $\mathsf{E}_8 \times \mathsf{E}_8$, $\mathsf{F}_4 \times \mathsf{F}_4$, and indeed $\mathsf{A}_1 \times \mathsf{A}_1$ / any repeated-factor system with nontrivial swap.)
- **Kernel-proved declarations in `Humphreys/Ch3/Exercises13.lean`:**
  - `HumphreysCh3.HumphreysRootSystem.exercise_13_5_weyl_invariant`: proves literally (for arbitrary `Φ`) that every intermediate lattice `Λ_r ≤ Λ' ≤ Λ` is `W`-invariant.
  - `HumphreysCh3.HumphreysRootSystem.autToFundamentalGroupAut` and `HumphreysCh3.HumphreysRootSystem.autQuotToFundamentalGroupAut`: construct the canonical homomorphism `φ : (R.autGroup ⧸ R.weylGroup.subgroupOf R.autGroup) →* Multiplicative (AddAut R.fundamentalGroup)` for arbitrary `Φ`.
  - `HumphreysCh3.rootSystemG2xG2` and `HumphreysCh3.exercise_13_5_counterexample`: construct `Φ = G₂ × G₂` in `ℝ⁴` and prove `Nat.card rootSystemG2xG2.fundamentalGroup = 1`, `¬ Function.Injective rootSystemG2xG2.autQuotToFundamentalGroupAut`, and `∃ g ∈ rootSystemG2xG2.autGroup, g ∉ rootSystemG2xG2.weylGroup`.
  - `HumphreysCh3.HumphreysRootSystem.exercise_13_5_injective_repaired`: proves under the explicit guard `hirr : R.IsIrreducible` that `Function.Injective R.autQuotToFundamentalGroupAut` (checking all 9 irreducible Dynkin types via `Ex. 13.4` and `table_13_1` for `E₆`).
  - `HumphreysCh3.HumphreysRootSystem.exercise_13_5_neg_one_iff`: deduces from `exercise_13_5_injective_repaired` that for every irreducible `Φ`, `-1 ∈ W ↔ ∀ lam ∈ Λ, 2 • lam ∈ Λ_r`, and recovers the exact list of irreducible types with `-1 ∈ W` (`A₁, B_ℓ, C_ℓ, D_ℓ (ℓ even), E₇, E₈, F₄, G₂`).
- **Status:** Closed by coordinator ruling 2026-12-13 (counterexample on `G₂ × G₂` + repaired injectivity under explicit guard `R.IsIrreducible` + literal `W`-invariance and deduction of `-1 ∈ W ↔ 2 • Λ ≤ Λ_r`).

---

## Ch. IV, Exercise 15.1 (§15, printed p. 81) — fails in characteristic 2 for `n = 2` under §15's arbitrary-characteristic convention (closed by coordinator ruling 2026-12-14)

- **Printed statement (p. 81):** *"A semisimple element of $\mathfrak{sl}(n, \mathsf{F})$ is regular if and only if its eigenvalues are all distinct (i.e., if and only if its minimal and characteristic polynomials coincide)."* §15 (p. 78) declares *"here $\mathsf{F}$ may be of arbitrary characteristic, except where otherwise specified"*; Ex. 15.2, 15.3, 15.6 specify `char F = 0`, Ex. 15.1 does not.
- **Exact blocker:** For `F` algebraically closed of characteristic `2` and `n = 2`, `sl(2, F)` is nilpotent (`[h, x] = 2x = 0`, `[h, y] = 0`, `[x, y] = h` central), so for the semisimple element `s = 0`, `L_0(ad s) = L` is nilpotent and self-normalizing, i.e. a CSA: `s` is regular, yet its eigenvalues `0, 0` are not distinct and `minpoly s = X ≠ X² = charpoly s`.
- **Definition caveat (named):** Humphreys defines "regular semisimple" only for semisimple `L` in characteristic `0` (p. 80: `C_L(s)` maximal toral). The formalization uses `HumphreysCh4.IsRegularElem s := L_0(ad s)` is a CSA, which for semisimple `s` (`L_0(ad s) = C_L(s)`) is exactly that notion in characteristic `0` (`corollary_15_3`), and is the only reading available in characteristic `p` where `sl(n, F)` need not be semisimple.
- **Kernel-proved declarations in `Humphreys/Ch4/CartanSubalgebras15.lean`:**
  - `HumphreysCh4.exercise_15_1_counterexample_charTwo`: over `AlgebraicClosure (ZMod 2)`, `s = 0 ∈ sl(2, F)` has `ad s` semisimple, `IsRegularElem F s`, `minpoly F s ≠ charpoly s`, and `charpoly s` not separable.
  - `HumphreysCh4.exercise_15_1_repaired`: for algebraically closed `F` and any `n` with the explicit guard `¬ (ringChar F = 2 ∧ n = 2)`, a diagonalizable `s = P⁻¹ diag(d) P ∈ sl(n, F)` satisfies `IsRegularElem F s ↔ d injective ↔ charpoly s separable ↔ minpoly F s = charpoly s`.
  - `HumphreysCh4.exercise_15_1_charZero`: the same three equivalences under `[CharZero F]` (the literal reading if the exercise is taken in characteristic `0`).
- **Status:** `done`, closed by coordinator ruling 2026-12-14 (accepted closing form: counterexample + guarded repair + `CharZero` specialization).

---

## Ch. IV, §16.1, p. 82 — image of the set of strongly ad-nilpotent elements

Humphreys defines `N(L)` using an actual nonzero eigenvalue of an adjoint map, then asserts that every epimorphism maps `N(L)` onto `N(L′)`. If the target is the zero algebra, its set is empty. In `gl₂(F)`, the identity `[E₁₁, E₁₂] = E₁₂` supplies an adjoint eigenvalue of one. The image of its nonempty set under the zero epimorphism is therefore the singleton `{0}`.

- `HumphreysCh4.stronglyAdNilpotentEigenvalueSet_image_counterexample` proves this counterexample over any field.
- `HumphreysCh4.map_stronglyAdNilpotentEigenvalueSet_of_surjective` proves the printed equality when the target has an adjoint map with a nonzero eigenvalue, under the chapter's finite-dimensional and algebraically closed hypotheses.
- `HumphreysCh4.stronglyAdNilpotentSet_eq_insert_zero` and `HumphreysCh4.map_stronglyAdNilpotentSet_of_surjective` give the unconditional image formula for the sets with zero adjoined. All four declarations are in `Humphreys/Ch4/StrongAdNilpotence16.lean`.

The assertion is in the prose preceding the headed Lemma 16.1 on lifting elementary automorphisms. The chapter inventory counts that lemma separately.

---

## Chapter V proof conventions

- In §17 the unique finite expansion in Corollary 17.3D expresses freeness as a left module. Lemma 17.4A uses restrictions of ambient linear maps to model truncations. Exercise 17.6 embeds the abstract free Lie algebra via PBW and the tensor algebra isomorphism of Exercise 17.4.
- In §18 the presentation indexes acting coroots by rows, so the input is the transpose of the root base’s Cartan matrix. Theorem 18.3 compares based matrices across fields. Theorem 18.4a also gives an equivalence of root pairings over the same field. No irreducibility hypothesis is added. The proofs of §18.2 and Exercise 18.3 only require the stated matrix conditions.
- In §19.1 semisimplicity means trivial radical, allowing zero. The linear inclusion is a faithful representation. In §19.2 the type A proof uses the scalar decomposition of gl. For B, C and D the orthogonal and symplectic irreducibility results in TauCeti use the defining forms. The full associative image follows from Schur’s lemma and density in `associative_generation`, reversing the order of the argument on p. 103. The Cartan and simplicity arguments use generating pairs of simple root vectors in place of checking every off-diagonal basis element separately. The type B natural action uses the printed form with first entry 1. The type calculation includes `humphreysTypeBEquivMathlibTypeB` from §1.2 to pass to first entry 2.
- Exercise 19.5 proves the derivation formula in every alternative algebra. For the multiplication and basis conventions in Exercises 19.3–4 and 19.6 see below.

## Ch. V, Exercise 19.6 (§19.3, pp. 104–106) — fidelity hold closed by coordinator ruling 2026-12-14

- The text identifies the restriction of the Cayley derivations in the ordered basis on p. 105 with the matrices on pp. 103–104. Let r² = 2. For every derivation the c₆ coefficient of D(c₁−c₂) is twice the c₁ coefficient of D(c₃). The printed g₁ would require these coefficients to be −r and r respectively. `exercise_19_6_counterexample` proves impossibility in characteristic zero.
- In `ShortRoots19.lean`, `frame_bijective` and `exercise_19_6_repaired` verify the replacement basis (−r(c₁−c₂)/2, −c₃, −c₄, −c₅, c₆, c₇, c₈). TauCeti's linear equivalence parametrizes every derivation uniquely by a trace-zero matrix and two vectors. The proof computes its complete action in these coordinates. The two cross-product blocks give the short-root matrices and their negative transposes. `cayley_structure` proves simplicity, dimension 14 and irreducibility on the trace-zero space.
- `printed_coordinates` verifies the original basis of the commutator space. `cayley_type` gives the actual based Cartan matrix with the short simple root first, written `CartanMatrix.G₂ᵀ`. The sign change in `cayley_mul` converts the multiplication convention on p. 105 and is independent of the basis correction above.

## Ch. VI, Exercise 24.2 (§24, p. 141) — closed by coordinator ruling 2026-12-14

The chapter permits semisimple Lie algebras. For sl₂ × sl₂, `Pair.lean` constructs a faithful irreducible action on 2×2 matrices by (a,b)·X = aX − Xb. It proves that a least faithful simple degree exists and that both Cartan eigenvalues at a highest vector must be nonzero in any finite-dimensional faithful simple module. Neither fundamental weight satisfies this requirement.

In `Minimum.lean`, `minimum_faithful` proves the Weyl product argument in fundamental coordinates when the zero weight is excluded and each fundamental module is faithful. The simple case satisfies these guards. The numerator strictly increases when a coordinate increases because the simple coroots occur among the positive coroots.

## Ch. VII, Exercise 26.1 (§26, p. 157) — closed by coordinator ruling 2026-12-14

The first assertion holds for all highest weights (`exercise_26_1_first`). The second fails at zero (`exercise_26_1_counterexample`) and holds for positive highest weight (`exercise_26_1_guarded`). At m = 0 both bases are the same singleton. The second lattice is invariant, contradicting the exercise. For positive m the Killing dual of e is f/4, so the basis on p. 119 has coordinates i! times the binomial coefficient divided by 4ⁱ relative to the monomial basis. For m = 1 or 2, raising from position 1 would require 4 to divide m. For m ≥ 3, the third divided lowering operator from the top would require 6 to divide 64. See `RankOneLattices.lean` for both obstructions and the invariant §7.2 lattice.

## Completed Chapters / Nodes of GTM 9

- **Chapter I (§§1–3, pp. 1–14):** Complete (`Humphreys/Ch1/`, merged in FE PR #165, `65f4fcdc`; 5 fidelity holds closed by coordinator ruling 2026-12-12) — **42 / 42 blocks `done` / 0 `held` / 0 `open`** (**8 / 8** main-text blocks = **14 / 14** lettered parts `done`; **34 / 34** exercises `done`, with `Ex. 1.8`, `1.9`, `1.10`, `3.8`, `3.9` closed via counterexample + guarded repair per ruling).
- **Chapter II (§§4–8, pp. 15–41):** Complete (`Humphreys/Ch2/`, merged in FE PR #166, `c01ddd95`; 4 fidelity holds closed by coordinator ruling 2026-12-13) — **76 / 76 blocks `done` / 0 `held` / 0 `open`** (**33 / 33** main-text blocks = **54 / 54** lettered parts `done`; **43 / 43** exercises `done`, with `Ex. 6.5(b)`, `7.1`, `7.7(b)`, `8.11` closed via counterexample + guarded repair per ruling; **97 / 97** lettered items `done`).
- **Chapter III (§§9–13, pp. 42–72):** Complete (`Humphreys/Ch3/`, merged in FE PR #167, `2c0107f8`; sole fidelity hold `Ex. 13.5` closed by coordinator ruling 2026-12-13) — **81 / 81 blocks `done` / 0 `held` / 0 `open`** (**30 / 30** main-text blocks = **34 / 34** lettered parts `done`; **51 / 51** exercises `done`, with `Ex. 13.5` closed via `G₂ × G₂` counterexample + guarded repair under `R.IsIrreducible` per ruling; **85 / 85** lettered items `done`).
- **Chapter IV (§§14–16, pp. 73–88):** Merged in PR #168. **40 done, 0 held, 0 open** (19 headed results and 21 exercises). Exercise 15.1 closed by coordinator ruling 2026-12-14 with guard `¬ (ringChar F = 2 ∧ n = 2)`, counterexample and characteristic-zero specialization. The separate §16.5 semidirect product claim is proved in `ConjugacyTheorems16.lean`.
- **Chapter V — Existence Theorem (§§17–19, pp. 89–106)** has 33 done, 0 held, 0 open (17 headed results and 16 exercises). Exercise 19.6 closed by coordinator ruling 2026-12-14.
- **Chapter VI — Representation Theory (§§20–24, pp. 107–144)** has 91 done, 0 held, 0 open (38 headed results and 53 exercises). Exercise 24.2 closed by coordinator ruling 2026-12-14.
- **Chapter VII — Chevalley Algebras and Groups (§§25–27, pp. 145–164)** has 43 / 0 / 0 / 43 (done / held / open / total). Exercise 26.1 closed by coordinator ruling 2026-12-14. See the source inventory in `PROGRESS.md` for #69.
