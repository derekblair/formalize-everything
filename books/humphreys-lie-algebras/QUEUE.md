# Queue — Open Targets and Holds (`humphreys-lie-algebras`)

Ticket: `derekblair/formalize-everything#69`.

## Current Milestone (`PIN-CHEVALLEY-GROUP-25-5`)

- **Proved, landed (merged in FE PR #151, `a38edfc7`):** Ch. VII, §§25.4–25.5 (`Humphreys/Ch7/ChevalleyGroup25_5.lean`) — Chevalley algebra `L(F) = F ⊗[ℤ] L(ℤ)` and `finrank_chevalleyAlgebra`, Proposition 25.5 (`adDividedPowerEnd` & `adDividedPower_mem_chevalleyLieLattice`), root exponentials `expAdRootEnd` with one-parameter group law and Lie-bracket preservation, universal `ℤ[T]` matrix `expAdRootPolyMatrix` with `det = 1` and specialization to arbitrary `[CommRing F]`, adjoint Chevalley group `chevalleyGroupAdjoint` with universal generation, `Aut_F(L(F))` action (`chevalleyGroupAdjointLieEquiv`), faithful `SL` embedding (`chevalleyGroupAdjointToSL` & `chevalleyGroupAdjointToSL_injective`), and unconditional existence `exists_chevalleyGroupAdjoint` (8 defs + 7 public theorems = 15 public declarations, 0 `sorry`; coordinator errata `[B-1]`/`[B-2]`/`[B-3]` applied).
- **Proved, landed (merged in FE PR #149, `086fc61`):** Ch. VII, §26.1 (`Humphreys/Ch7/BinomialBasis26_1.lean`) — Lemma 26.1 integer-valued polynomial binomial `ℤ`-basis with coordinatewise degree bounds, subring generation, bundled `Module.Basis`, and univariate `ℓ = 1` specialization (3 definitions + 4 public theorems, 0 `sorry`).
- **Proved, landed (merged in FE PR #150, `665faebc`):** Ch. VII, §26.3 Lemma B (`Humphreys/Ch7/ClosedSubsetBasis26_3B.lean`) — PBW `K`-linear independence of ordered `Ψ`-monomials, spanning and unique `ℤ`-expansion of `closedSubsetSubring H Ψ x` for arbitrary closed asymmetric root subsets `Ψ ⊆ Φ` and arbitrary orderings `ψOrd : Fin s ≃ ↥Ψ`, bundled `Module.Basis (Fin s → ℕ) ℤ (closedSubsetSubring H Ψ x)`, and Humphreys's canonical `Φ⁺` / two-root-cone examples (5 defs + 4 public theorems + 1 frozen private theorem, 0 `sorry`).
- **Proved, landed (merged in FE PR #148, `a138dbbc`):** Ch. VII, §25.1(c) & §25.2(c) (`Humphreys/Ch7/SquareIdentity25_2c.lean`) — Proposition 25.1(c) (abstract `RootPairing.InvariantForm` & Killing-form `(L, H)` squared-length ratio), universal Proposition 25.2(c) (under `IsSl2System` + scalar `(b)`), `(r + 1)²` reduction, `IsChevalleySystem` specialization, and unconditional Proposition 25.2(a)–(b)–(c) (6 theorems, 0 `sorry`).
- **Landed Ch. VII foundations:** Ch. VII, §25.2(a)–(b) (`Humphreys/Ch7/ChevalleyBasis25_2.lean`, PR #122), §25.1(c) & §25.2(c) (`Humphreys/Ch7/SquareIdentity25_2c.lean`, PR #148, `a138dbbc`), §25.4–25.5 (`Humphreys/Ch7/ChevalleyGroup25_5.lean`, PR #151, `a38edfc7`), §26.1 Lemma 26.1 (`Humphreys/Ch7/BinomialBasis26_1.lean`, PR #149, `086fc61`), §26.3 Lemma B (`Humphreys/Ch7/ClosedSubsetBasis26_3B.lean`, PR #150, `665faebc`), §26.4 (`Humphreys/Ch7/KostantTheorem26_4.lean`, PR #124), §27.1 (`Humphreys/Ch7/AdmissibleLattice27_1.lean`, PR #129, `a790602f`), §27.2 (`Humphreys/Ch7/StabilizerLattice27_2.lean`, PR #131, `b9b927dd`), and §27.3 (`Humphreys/Ch7/LatticeVariation27_3.lean`, PR #132).
- **Fidelity holds:** `0` open in Chapter I (all 5 Ch. I holds closed by coordinator ruling 2026-12-12; plus 1 prose-level `char F = 2` caveat on §1.2 `B_ℓ`); Chapter II in progress on `humphreys-ch2-neon`; `0` in landed Pin Milestones.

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

## Remaining Chapters / Nodes of GTM 9

- **Chapter I (§§1–3, pp. 1–14):** Complete (`Humphreys/Ch1/`, merged in FE PR #165, `65f4fcdc`; 5 fidelity holds closed by coordinator ruling 2026-12-12) — **42 / 42 blocks `done` / 0 `held` / 0 `open`** (**8 / 8** main-text blocks = **14 / 14** lettered parts `done`; **34 / 34** exercises `done`, with `Ex. 1.8`, `1.9`, `1.10`, `3.8`, `3.9` closed via counterexample + guarded repair per ruling).
- **Chapter II (§§4–8, pp. 15–41):** Enumerated in `PROGRESS.md` (**76** blocks: **33** main-text blocks = **54** lettered parts, **43** exercises); formalization in progress on branch `humphreys-ch2-neon`.
- **Remaining chapters/nodes of GTM 9 (Ch. III–VII outside landed Ch. IV §14.3 / Ch. VII §§25.1–27.3 pin milestones):** Open; tracked on `derekblair/formalize-everything#69`.
