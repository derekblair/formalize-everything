import Humphreys.Ch2.Sl2Representations7
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.InvariantForm
import TauCeti.Algebra.Lie.Weights.Positivity
import TauCeti.Algebra.Lie.Weights.Root.String

/-!
# Humphreys, Chapter II, §8 — Root Space Decomposition (pp. 35–40)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter II, §8.1–§8.5:

- **§8.1 Maximal toral subalgebras and roots (pp. 35–36):** Toral subalgebras (`IsToral`),
  existence of nonzero toral subalgebras in a nonzero semisimple Lie algebra (`exists_nontrivial_toral`),
  **Lemma 8.1** (`lemma_8_1`: every toral subalgebra is abelian), maximal toral subalgebras
  (`IsMaximalToral`, `exists_isMaximalToral`), root space decomposition `L = C_L(H) ⊕ ⨁_{α ∈ Φ} L_α`
  (`rootSpaceDecomposition_of_isToral`), **Proposition 8.1** (`proposition_8_1`), and
  **Corollary 8.1** (`corollary_8_1`: `κ|_{C_L(H)}` nondegenerate).
- **§8.2 Centralizer of `H` (pp. 36–37):** **Lemma 8.2** (`lemma_8_2`), **Proposition 8.2**
  (`proposition_8_2`: `H = C_L(H)` for any maximal toral subalgebra `H`), Cartan-subalgebra
  equivalence (`isCartanSubalgebra_of_isMaximalToral`), and **Corollary 8.2** (`corollary_8_2`:
  `κ|_H` nondegenerate and `φ ↔ t_φ` identification via `LieAlgebra.IsKilling.cartanEquivDual`).
- **§8.3 Orthogonality properties (pp. 37–38):** **Proposition 8.3(a)–(g)** (`proposition_8_3`).
- **§8.4 Integrality properties (pp. 38–39):** **Proposition 8.4(a)–(f)** (`proposition_8_4`).
- **§8.5 Rationality properties and Summary (pp. 39–40):** Rational root span `E_ℚ`
  (`rootRationalSpan`), `dim_ℚ E_ℚ = dim_F H*`, rational positive-definite form `ratInvForm`,
  real Euclidean space `E = ℝ ⊗_ℚ E_ℚ` with positive-definite symmetric form `realInvForm`,
  and **Theorem 8.5(a)–(d)** (`theorem_8_5`).
-/

open LieAlgebra LieModule Module Module.End
open HumphreysCh1
open scoped TensorProduct DirectSum

namespace HumphreysCh2

open scoped HumphreysCh1.AssocLie

/-! ## §8.1 Maximal toral subalgebras and roots (pp. 35–36) -/

section Sec8_1

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- **Humphreys §8.1 (p. 35):** A subalgebra `T ≤ L` is **toral** if every `h ∈ T` is semisimple
in `L` (i.e. `ad_L h` is a semisimple endomorphism of `L`). -/
def IsToral (T : LieSubalgebra F L) : Prop :=
  ∀ h : T, (LieAlgebra.ad F L h.1).IsSemisimple

/-- **Humphreys §8.1 (p. 35):** A **maximal toral subalgebra** of `L` is a toral subalgebra not
properly included in any other toral subalgebra. -/
def IsMaximalToral (H : LieSubalgebra F L) : Prop :=
  IsToral H ∧ ∀ T : LieSubalgebra F L, IsToral T → H ≤ T → T = H

/-- The centralizer `C_L(H) = {x ∈ L | ∀ h ∈ H, [h, x] = 0}` as a Lie subalgebra of `L`. -/
def centralizerSubalgebra (H : LieSubalgebra F L) : LieSubalgebra F L where
  carrier := {x : L | ∀ h ∈ H, ⁅h, x⁆ = 0}
  add_mem' := fun hx hy h hh => by rw [lie_add, hx h hh, hy h hh, add_zero]
  zero_mem' := fun h _ => lie_zero h
  smul_mem' := fun c x hx h hh => by rw [lie_smul, hx h hh, smul_zero]
  lie_mem' := fun {x y} hx hy h hh => by
    rw [leibniz_lie h x y, hx h hh, hy h hh, zero_lie, lie_zero, add_zero]

@[simp]
theorem mem_centralizerSubalgebra_iff (H : LieSubalgebra F L) (x : L) :
    x ∈ centralizerSubalgebra H ↔ ∀ h ∈ H, ⁅h, x⁆ = 0 := Iff.rfl

/-- **Humphreys §8.1 (p. 35):** Every nonzero finite-dimensional semisimple Lie algebra
(`CharZero F`, `IsAlgClosed F`) contains a nonzero toral subalgebra. -/
theorem exists_nontrivial_toral [CharZero F] [IsAlgClosed F] [FiniteDimensional F L] [Nontrivial L]
    [LieAlgebra.HasTrivialRadical F L] :
    ∃ T : LieSubalgebra F L, IsToral T ∧ T ≠ ⊥ := by
  have : LieAlgebra.IsKilling F L := inferInstance
  -- If every `x ∈ L` had `semisimplePart F x = 0`, then every `ad x` would be nilpotent, so `L`
  -- would be nilpotent by Engel's Theorem, hence solvable, contradicting `HasTrivialRadical` + `Nontrivial`!
  have hex : ∃ x : L, TauCeti.LieAlgebra.semisimplePart F x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hnil_all : ∀ x : L, IsNilpotent (LieAlgebra.ad F L x) := fun x => by
      have hsum := TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x
      rw [hall x, add_zero] at hsum
      rw [← hsum]
      exact TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x
    have hnilL : LieRing.IsNilpotent L := (HumphreysCh1.theorem_3_2_engel (F := F) (L := L)).mp hnil_all
    have hsolL : LieAlgebra.IsSolvable (⊤ : LieIdeal F L) := by
      have : LieAlgebra.IsSolvable L := inferInstance
      exact (show Function.Injective (⊤ : LieIdeal F L).incl from Subtype.val_injective).lieAlgebra_isSolvable
    have htop_bot : (⊤ : LieIdeal F L) = ⊥ :=
      eq_bot_iff.mpr (le_trans (le_sSup (s := {I : LieIdeal F L | LieAlgebra.IsSolvable I}) hsolL)
        (by rw [← LieAlgebra.radical, LieAlgebra.radical_eq_bot]))
    exact top_ne_bot htop_bot
  obtain ⟨x, hx⟩ := hex
  let s := TauCeti.LieAlgebra.semisimplePart F x
  have hs0 : s ≠ 0 := hx
  have hs_ss : (LieAlgebra.ad F L s).IsSemisimple :=
    TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x
  let T : LieSubalgebra F L :=
    { F ∙ s with
      lie_mem' := fun {a b} ha hb => by
        rcases Submodule.mem_span_singleton.mp ha with ⟨ca, rfl⟩
        rcases Submodule.mem_span_singleton.mp hb with ⟨cb, rfl⟩
        rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
        exact Submodule.zero_mem _ }
  refine ⟨T, fun ⟨u, hu⟩ => ?_, fun hbot => hs0 ?_⟩
  · rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [map_smul]
    exact Module.End.IsSemisimple_smul c hs_ss
  · have hsT : s ∈ T := Submodule.mem_span_singleton_self s
    rw [hbot, LieSubalgebra.mem_bot] at hsT
    exact hsT

/-- **Lemma 8.1** (Humphreys §8.1, p. 35): Every toral subalgebra `T` of a finite-dimensional Lie
algebra `L` (`IsAlgClosed F`) is abelian. -/
theorem lemma_8_1 [IsAlgClosed F] [FiniteDimensional F L]
    (T : LieSubalgebra F L) (hT : IsToral T) :
    IsLieAbelian T := by
  -- For any `x : T`, `ad_T x` is the restriction of the semisimple endomorphism `ad_L x` to `T`,
  -- hence is itself semisimple (diagonalizable over `IsAlgClosed F`).
  have had_ss : ∀ x : T, (LieAlgebra.ad F T x).IsSemisimple := fun x => by
    have hinv : T.toSubmodule ∈ (LieAlgebra.ad F L x.1).invtSubmodule := fun u hu => T.lie_mem x.2 hu
    have hfin := (hT x).isFinitelySemisimple.restrict hinv
    have hss_res : Module.End.IsSemisimple ((LieAlgebra.ad F L x.1).restrict hinv) :=
      Module.End.isFinitelySemisimple_iff_isSemisimple.mp hfin
    have heq : LieAlgebra.ad F T x = (LieAlgebra.ad F L x.1).restrict hinv := by
      ext y; rfl
    rw [heq]; exact hss_res
  -- Show `ad_T x = 0` for all `x : T` by ruling out nonzero eigenvalues!
  have hzero : ∀ x : T, LieAlgebra.ad F T x = 0 := by
    intro x
    obtain ⟨b, d, hbd⟩ := (isSemisimple_iff_diagonalizable (F := F) (LieAlgebra.ad F T x)).mp (had_ss x)
    apply b.ext; intro i
    rw [LinearMap.zero_apply]
    by_contra hne
    -- `y := b i` satisfies `⁅x, y⁆ = d i • y ≠ 0`, so `d i ≠ 0` and `y ≠ 0`.
    have hdi : d i ≠ 0 := by
      intro hd0; apply hne; rw [hbd i, hd0, zero_smul]
    have hy0 : b i ≠ 0 := b.ne_zero i
    let y : T := b i
    -- Then `ad_T y (x) = ⁅y, x⁆ = -⁅x, y⁆ = (-d i) • y` lies in `ker (ad_T y)`!
    have hyx : LieAlgebra.ad F T y x = (-d i) • y := by
      change ⁅y, x⁆ = (-d i) • y
      rw [← lie_skew, show ⁅x, y⁆ = d i • y from hbd i, neg_smul]
    have hker : LieAlgebra.ad F T y (LieAlgebra.ad F T y x) = 0 := by
      rw [hyx, map_smul]; change (-d i) • ⁅y, y⁆ = 0; rw [lie_self, smul_zero]
    -- On the other hand, `ad_T y` is diagonalizable, so `ker (ad_T y) ⊓ range (ad_T y) = ⊥`!
    obtain ⟨c, e, hce⟩ := (isSemisimple_iff_diagonalizable (F := F) (LieAlgebra.ad F T y)).mp (had_ss y)
    have hker_eq : ∀ u : T, LieAlgebra.ad F T y (LieAlgebra.ad F T y u) = 0 →
        LieAlgebra.ad F T y u = 0 := by
      intro u hu
      have hu_exp : u = ∑ j, c.repr u j • c j := (c.sum_repr u).symm
      have h1 : LieAlgebra.ad F T y u = ∑ j, (c.repr u j * e j) • c j := by
        conv_lhs => rw [hu_exp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hce j, smul_smul]
      have h2 : LieAlgebra.ad F T y (LieAlgebra.ad F T y u) = ∑ j, (c.repr u j * e j * e j) • c j := by
        rw [h1, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hce j, smul_smul]
      rw [h2] at hu
      rw [h1]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hcoeff : c.repr u j * e j * e j = 0 := by
        have h := congrArg (c.coord j) hu
        rw [map_sum, map_zero, Finset.sum_eq_single j] at h
        · simpa [Module.Basis.coord_apply, Module.Basis.repr_self] using h
        · intro i _ hij; simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hce0 : c.repr u j * e j = 0 := by
        rcases mul_eq_zero.mp hcoeff with h' | he0
        · exact h'
        · rw [he0, mul_zero]
      rw [hce0, zero_smul]
    have h0 : LieAlgebra.ad F T y x = 0 := hker_eq x hker
    rw [hyx] at h0
    exact (smul_eq_zero.mp h0).elim (fun h => hdi (neg_eq_zero.mp h)) hy0
  exact ⟨fun x y => by change LieAlgebra.ad F T x y = 0; rw [hzero x]; rfl⟩

/-- **Humphreys §8.1 (p. 35):** Every toral subalgebra of a finite-dimensional Lie algebra `L` is
contained in a maximal toral subalgebra; in particular, maximal toral subalgebras exist (and are
nonzero when `L` is nonzero semisimple). -/
theorem exists_isMaximalToral_ge [FiniteDimensional F L]
    (T₀ : LieSubalgebra F L) (hT₀ : IsToral T₀) :
    ∃ H : LieSubalgebra F L, T₀ ≤ H ∧ IsMaximalToral H := by
  -- Strong induction on `n = finrank F L - finrank F T₀`!
  suffices ∀ n : ℕ, ∀ T : LieSubalgebra F L, IsToral T →
      Module.finrank F L - Module.finrank F T ≤ n →
      ∃ H : LieSubalgebra F L, T ≤ H ∧ IsMaximalToral H by
    exact this (Module.finrank F L - Module.finrank F T₀) T₀ hT₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro T hT hdim
    have htop : T = ⊤ := by
      have hle : Module.finrank F T ≤ Module.finrank F L := Submodule.finrank_le T.toSubmodule
      have heq : Module.finrank F T.toSubmodule = Module.finrank F L := by
        change Module.finrank F T = Module.finrank F L; omega
      exact LieSubalgebra.toSubmodule_injective (Submodule.eq_top_of_finrank_eq heq)
    refine ⟨T, le_rfl, hT, fun T' _ hTT' => ?_⟩
    exact eq_top_iff.mpr (htop ▸ hTT') |>.trans htop.symm
  | succ n ih =>
    intro T hT hdim
    by_cases hmax : ∀ T' : LieSubalgebra F L, IsToral T' → T ≤ T' → T' = T
    · exact ⟨T, le_rfl, hT, hmax⟩
    · push Not at hmax
      obtain ⟨T', hT', hTT', hne⟩ := hmax
      have hlt : T.toSubmodule < T'.toSubmodule :=
        lt_of_le_of_ne hTT' (fun h => hne (LieSubalgebra.toSubmodule_injective h.symm))
      have hdim_lt : Module.finrank F T < Module.finrank F T' :=
        Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨H, hT'H, hHmax⟩ := ih T' hT' (by omega)
      exact ⟨H, le_trans hTT' hT'H, hHmax⟩

theorem exists_isMaximalToral [CharZero F] [IsAlgClosed F] [FiniteDimensional F L] [Nontrivial L]
    [LieAlgebra.HasTrivialRadical F L] :
    ∃ H : LieSubalgebra F L, IsMaximalToral H ∧ H ≠ ⊥ := by
  obtain ⟨T₀, hT₀, hT₀ne⟩ := exists_nontrivial_toral (F := F) (L := L)
  obtain ⟨H, hle, hHmax⟩ := exists_isMaximalToral_ge T₀ hT₀
  refine ⟨H, hHmax, fun hbot => hT₀ne (eq_bot_iff.mpr (hbot ▸ hle))⟩

/-- A toral subalgebra `H` over an algebraically closed field acts triangularizably on `L`
(indeed diagonalizably!). -/
theorem isTriangularizable_of_isToral [IsAlgClosed F] [FiniteDimensional F L]
    (H : LieSubalgebra F L) (hH : IsToral H) :
    LieModule.IsTriangularizable F H L := by
  refine ⟨fun h => ?_⟩
  have hss : (LieModule.toEnd F H L h).IsSemisimple := hH h
  have htop := (isSemisimple_iff_iSup_eigenspace_eq_top (F := F) _).mp hss
  refine eq_top_iff.mpr (le_trans (eq_top_iff.mp htop) ?_)
  exact iSup_mono fun μ => Module.End.eigenspace_le_maxGenEigenspace

/-- For a toral subalgebra `H`, Mathlib's generalized root spaces `rootSpace H α` coincide with
Humphreys's honest simultaneous eigenspaces `L_α = weightSpace L α`. -/
theorem rootSpace_eq_weightSpace_of_isToral [IsAlgClosed F] [FiniteDimensional F L]
    (H : LieSubalgebra F L) (hH : IsToral H) (α : H → F) :
    have : IsLieAbelian H := lemma_8_1 H hH
    LieAlgebra.rootSpace H α = LieModule.weightSpace L α := by
  have : IsLieAbelian H := lemma_8_1 H hH
  exact TauCeti.genWeightSpace_eq_weightSpace_of_isFinitelySemisimple
    (fun h => (hH h).isFinitelySemisimple) α

/-- For a toral subalgebra `H`, the zero root space `L_0` equals the centralizer `C_L(H)`. -/
theorem rootSpace_zero_eq_centralizer [IsAlgClosed F] [FiniteDimensional F L]
    (H : LieSubalgebra F L) (hH : IsToral H) :
    have : IsLieAbelian H := lemma_8_1 H hH
    (LieAlgebra.rootSpace H (0 : H → F)).toSubmodule = (centralizerSubalgebra H).toSubmodule := by
  dsimp only
  have : IsLieAbelian H := lemma_8_1 H hH
  rw [rootSpace_eq_weightSpace_of_isToral H hH 0]
  ext x
  simp only [LieSubmodule.mem_toSubmodule, LieModule.mem_weightSpace, Pi.zero_apply, zero_smul,
    LieSubalgebra.mem_toSubmodule, mem_centralizerSubalgebra_iff]
  constructor
  · intro hx h hh; exact hx ⟨h, hh⟩
  · intro hx ⟨h, hh⟩; exact hx h hh

/-- **Humphreys §8.1 (`(*)`, p. 35) — Root space decomposition for any toral subalgebra `H`:**
`H ≤ C_L(H) = L_0`, every root space is an honest simultaneous eigenspace `L_α`, and `L` is the
internal direct sum of its weight spaces `L_α` (`α : Weight F H L`). -/
theorem rootSpaceDecomposition_of_isToral [IsAlgClosed F] [FiniteDimensional F L]
    (H : LieSubalgebra F L) (hH : IsToral H) :
    have : IsLieAbelian H := lemma_8_1 H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH
    H ≤ centralizerSubalgebra H ∧
    (∀ α : H → F, ∀ x : L, x ∈ LieAlgebra.rootSpace H α ↔ ∀ h : H, ⁅(h : L), x⁆ = α h • x) ∧
    (∀ [DecidableEq (LieModule.Weight F H L)],
      DirectSum.IsInternal (fun α : LieModule.Weight F H L => (LieAlgebra.rootSpace H α).toSubmodule)) := by
  dsimp only
  have : IsLieAbelian H := lemma_8_1 H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH
  refine ⟨fun x hx h hh => ?_, fun α x => ?_, ?_⟩
  · exact congrArg Subtype.val (trivial_lie_zero H H (⟨h, hh⟩ : H) (⟨x, hx⟩ : H))
  · rw [rootSpace_eq_weightSpace_of_isToral H hH α, LieModule.mem_weightSpace]
    rfl
  · intro _; exact TauCeti.isInternal_genWeightSpace F H L

/-- **Proposition 8.1** (Humphreys §8.1, p. 36): Let `H` be a toral subalgebra of a
finite-dimensional Lie algebra `L` (`IsAlgClosed F`). Then:
1. `[L_α, L_β] ⊆ L_{α + β}` for all `α, β : H → F`;
2. If `x ∈ L_α` with `α ≠ 0`, then `ad_L x` is nilpotent;
3. If `α + β ≠ 0`, then `L_α` is orthogonal to `L_β` relative to the Killing form `κ` of `L`. -/
theorem proposition_8_1 [CharZero F] [IsAlgClosed F] [FiniteDimensional F L]
    (H : LieSubalgebra F L) (hH : IsToral H) :
    have : IsLieAbelian H := lemma_8_1 H hH
    (∀ (α β : H → F) {x y : L}, x ∈ LieAlgebra.rootSpace H α → y ∈ LieAlgebra.rootSpace H β →
      ⁅x, y⁆ ∈ LieAlgebra.rootSpace H (α + β)) ∧
    (∀ (α : H → F), α ≠ 0 → ∀ x ∈ LieAlgebra.rootSpace H α, IsNilpotent (LieAlgebra.ad F L x)) ∧
    (∀ (α β : H → F), α + β ≠ 0 → ∀ x ∈ LieAlgebra.rootSpace H α, ∀ y ∈ LieAlgebra.rootSpace H β,
      killingForm F L x y = 0) := by
  have : IsLieAbelian H := lemma_8_1 H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH
  have hmem := (rootSpaceDecomposition_of_isToral H hH).2.1
  have h1 : ∀ (α β : H → F) {x y : L}, x ∈ LieAlgebra.rootSpace H α → y ∈ LieAlgebra.rootSpace H β →
      ⁅x, y⁆ ∈ LieAlgebra.rootSpace H (α + β) := by
    intro α β x y hx hy
    rw [hmem] at hx hy ⊢
    intro h
    rw [leibniz_lie (h : L) x y, hx h, hy h, smul_lie, lie_smul, ← add_smul, Pi.add_apply]
  refine ⟨h1, fun α hα x hx => ?_, fun α β hαβ x hx y hy => ?_⟩
  · -- Part 2: `ad x` shifts `L_β` into `L_{β + α}`; since there are finitely many weights (`char F = 0`),
    -- `(ad x)^N` annihilates every `L_β` for `N = |Weight F H L| + 1`!
    classical
    let N : ℕ := Fintype.card (LieModule.Weight F H L) + 1
    refine ⟨N, ?_⟩
    have hpow_mem : ∀ (k : ℕ) (β : H → F) {y : L}, y ∈ LieAlgebra.rootSpace H β →
        (LieAlgebra.ad F L x ^ k) y ∈ LieAlgebra.rootSpace H (β + (k : F) • α) := by
      intro k
      induction k with
      | zero => intro β y hy; simpa using hy
      | succ k ih =>
        intro β y hy
        rw [pow_succ', mul_apply_eq_comp]
        have hstep := h1 α (β + (k : F) • α) hx (ih β hy)
        have hfun : α + (β + (k : F) • α) = β + ((k + 1 : ℕ) : F) • α := by
          ext h; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        rwa [hfun] at hstep
    have hkill_wt : ∀ (β : LieModule.Weight F H L) (y : L),
        y ∈ LieAlgebra.rootSpace H β → (LieAlgebra.ad F L x ^ N) y = 0 := by
      intro β y hy
      by_contra hne
      -- Then for EVERY `k ≤ N`, `β + k • α` is a weight (since `(ad x)^k y ≠ 0`, otherwise `(ad x)^N y = 0`)!
      have hwt : ∀ k : Fin (N + 1), LieAlgebra.rootSpace H ((β : H → F) + (k.1 : F) • α) ≠ ⊥ := by
        intro k hbot
        have hk : (LieAlgebra.ad F L x ^ k.1) y = 0 := by
          have hm := hpow_mem k.1 β hy
          rw [hbot, LieSubmodule.mem_bot] at hm; exact hm
        have hN : (LieAlgebra.ad F L x ^ N) y = 0 := by
          have : N = (N - k.1) + k.1 := by omega
          rw [this, pow_add, mul_apply_eq_comp, hk, map_zero]
        exact hne hN
      let f : Fin (N + 1) → LieModule.Weight F H L :=
        fun k => ⟨(β : H → F) + (k.1 : F) • α, hwt k⟩
      have hf_inj : Function.Injective f := by
        intro k1 k2 h
        have hfun : (β : H → F) + (k1.1 : F) • α = (β : H → F) + (k2.1 : F) • α :=
          congrArg (fun w : LieModule.Weight F H L => (w : H → F)) h
        have hsub : ((k1.1 : F) - (k2.1 : F)) • α = 0 := by
          ext u
          have hu := congrFun hfun u
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hu ⊢
          linear_combination hu
        have hcoef : (k1.1 : F) - (k2.1 : F) = 0 := (smul_eq_zero.mp hsub).resolve_right hα
        exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp hcoef))
      have hcard := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_fin, N] at hcard
      omega
    -- Extend from weight spaces to all of `L` via `iSup_genWeightSpace_eq_top'`!
    have htop := LieModule.iSup_genWeightSpace_eq_top' F H L
    ext y
    rw [LinearMap.zero_apply]
    have hy : y ∈ ⨆ β : LieModule.Weight F H L, (LieAlgebra.rootSpace H β).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, htop]; trivial
    induction hy using Submodule.iSup_induction' with
    | mem β z hz => exact hkill_wt β z hz
    | zero => exact map_zero _
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  · -- Part 3: pick `h : H` with `(α + β) h ≠ 0`; invariance gives `(α h + β h) * κ(x, y) = 0`!
    have hex : ∃ h : H, (α + β) h ≠ 0 := by
      by_contra hall; push Not at hall; exact hαβ (funext hall)
    obtain ⟨h, hh⟩ := hex
    have hinv := (killingForm_isSymm_and_associative (F := F) (L := L)).2 (h : L) x y
    have hhx : ⁅(h : L), x⁆ = α h • x := (hmem α x).mp hx h
    have hhy : ⁅(h : L), y⁆ = β h • y := (hmem β y).mp hy h
    have h1 : α h * killingForm F L x y = -(β h * killingForm F L x y) := by
      have hA : killingForm F L ⁅(h : L), x⁆ y = α h * killingForm F L x y := by
        rw [hhx, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hB : killingForm F L ⁅(h : L), x⁆ y = -(β h * killingForm F L x y) := by
        rw [← lie_skew (h : L) x, map_neg, LinearMap.neg_apply,
          (killingForm_isSymm_and_associative (F := F) (L := L)).2 x (h : L) y,
          hhy, map_smul, smul_eq_mul]
      exact hA.symm.trans hB
    have hsum : (α h + β h) * killingForm F L x y = 0 := by linear_combination h1
    exact (mul_eq_zero.mp hsum).resolve_left hh

/-- **Corollary 8.1** (Humphreys §8.1, p. 36): If `L` is semisimple (`CharZero F`, `IsAlgClosed F`)
and `H` is a toral subalgebra of `L`, then the restriction of the Killing form `κ` to
`L_0 = C_L(H)` is nondegenerate. -/
theorem corollary_8_1 [CharZero F] [IsAlgClosed F] [FiniteDimensional F L]
    [LieAlgebra.HasTrivialRadical F L] (H : LieSubalgebra F L) (hH : IsToral H) :
    ((killingForm F L).restrict (centralizerSubalgebra H)).Nondegenerate := by
  have : IsLieAbelian H := lemma_8_1 H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH
  have : LieAlgebra.IsKilling F L := inferInstance
  have hsym : LinearMap.IsSymm ((killingForm F L).restrict (centralizerSubalgebra H)) :=
    ⟨fun x y => (killingForm_isSymm_and_associative (F := F) (L := L)).1.eq x.1 y.1⟩
  rw [LinearMap.BilinForm.Nondegenerate, hsym.isRefl.nondegenerate_iff_separatingLeft]
  intro ⟨z, hz⟩ hperp
  apply Subtype.ext
  have hz0 : z ∈ LieAlgebra.rootSpace H (0 : H → F) := by
    rw [← LieSubmodule.mem_toSubmodule, rootSpace_zero_eq_centralizer H hH]; exact hz
  -- Show `killingForm F L z y = 0` for EVERY `y ∈ L` by weight-space decomposition!
  have hall : ∀ y : L, killingForm F L z y = 0 := by
    intro y
    have hy : y ∈ ⨆ β : LieModule.Weight F H L, (LieAlgebra.rootSpace H β).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H L]; trivial
    induction hy using Submodule.iSup_induction' with
    | mem β w hw =>
      by_cases hβ : (β : H → F) = 0
      · have hwC : w ∈ centralizerSubalgebra H := by
          rw [← LieSubalgebra.mem_toSubmodule, ← rootSpace_zero_eq_centralizer H hH]
          exact hβ ▸ hw
        exact hperp ⟨w, hwC⟩
      · exact (proposition_8_1 H hH).2.2 0 β (by simpa using hβ) z hz0 w hw
    | zero => exact map_zero _
    | add _ _ _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  exact (LieAlgebra.IsKilling.killingForm_nondegenerate F L).1 z hall

end Sec8_1

/-! ## §8.2 Centralizer of `H` (pp. 36–37) -/

section Sec8_2

variable {F : Type*} [Field F]

/-- **Lemma 8.2** (Humphreys §8.2, p. 36): If `x, y ∈ End V` (`dim V < ∞`) commute and `y` is
nilpotent, then `x * y` is nilpotent; in particular `Tr(x * y) = 0`. -/
theorem lemma_8_2 {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {x y : Module.End F V} (hcomm : Commute x y) (hynil : IsNilpotent y) :
    IsNilpotent (x * y) ∧ LinearMap.trace F V (x * y) = 0 := by
  have hnil : IsNilpotent (x * y) := by
    rw [hcomm.eq]; exact hcomm.symm.isNilpotent_mul_right hynil
  exact ⟨hnil, (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero⟩

/-- **Proposition 8.2** (Humphreys §8.2, pp. 36–37): Let `H` be a maximal toral subalgebra of a
finite-dimensional semisimple Lie algebra `L` (`CharZero F`, `IsAlgClosed F`). Then
`H = C_L(H)` (every element centralizing `H` already lies in `H`). -/
theorem proposition_8_2 [CharZero F] [IsAlgClosed F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    H = centralizerSubalgebra H := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have hHab : IsLieAbelian H := lemma_8_1 H hH.1
  let C := centralizerSubalgebra H
  have hHC : H ≤ C := (rootSpaceDecomposition_of_isToral H hH.1).1
  -- Step (1): `C` contains the semisimple and nilpotent parts of all its elements!
  have hstep1 : ∀ x ∈ C,
      TauCeti.LieAlgebra.semisimplePart F x ∈ C ∧ TauCeti.LieAlgebra.nilpotentPart F x ∈ C := by
    intro x hx
    have hmap : ∀ h ∈ H.toSubmodule, (LieAlgebra.ad F L x) h ∈ (⊥ : Submodule F L) := fun h hh => by
      change ⁅x, h⁆ = 0; rw [← lie_skew, hx h hh, neg_zero]
    obtain ⟨hs_map, hn_map⟩ := proposition_4_2_c (F := F) (bot_le : (⊥ : Submodule F L) ≤ H.toSubmodule) hmap
    have hs_eq : LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F x) =
        jordanSemisimplePart (F := F) (LieAlgebra.ad F L x) := by
      have hcomm : Commute (LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F x))
          (LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F x)) := by
        rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew,
          TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart, neg_zero, map_zero]
      have hsum : LieAlgebra.ad F L x =
          LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F x) +
          LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F x) := by
        rw [← map_add, add_comm, TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart]
      exact (jordanParts_unique (F := F) hsum
        (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x)
        (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x) hcomm).1
    have hn_eq : LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F x) =
        jordanNilpotentPart (F := F) (LieAlgebra.ad F L x) := by
      have hcomm : Commute (LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F x))
          (LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F x)) := by
        rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew,
          TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart, neg_zero, map_zero]
      have hsum : LieAlgebra.ad F L x =
          LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F x) +
          LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F x) := by
        rw [← map_add, add_comm, TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart]
      exact (jordanParts_unique (F := F) hsum
        (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x)
        (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x) hcomm).2
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · rw [← lie_skew]; change -(LieAlgebra.ad F L _ h) = 0
      rw [hs_eq, (Submodule.mem_bot F).mp (hs_map h hh), neg_zero]
    · rw [← lie_skew]; change -(LieAlgebra.ad F L _ h) = 0
      rw [hn_eq, (Submodule.mem_bot F).mp (hn_map h hh), neg_zero]
  -- Step (2): Every semisimple element `x ∈ C` already lies in `H`!
  have hstep2 : ∀ x ∈ C, (LieAlgebra.ad F L x).IsSemisimple → x ∈ H := by
    intro x hxC hxss
    let T : LieSubalgebra F L :=
      { H.toSubmodule ⊔ (F ∙ x) with
        lie_mem' := fun {a b} ha hb => by
          rcases Submodule.mem_sup.mp ha with ⟨h1, hh1, u1, hu1, rfl⟩
          rcases Submodule.mem_sup.mp hb with ⟨h2, hh2, u2, hu2, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu1 with ⟨c1, rfl⟩
          rcases Submodule.mem_span_singleton.mp hu2 with ⟨c2, rfl⟩
          have hh : ⁅h1, h2⁆ = 0 := congrArg Subtype.val (trivial_lie_zero H H (⟨h1, hh1⟩ : H) (⟨h2, hh2⟩ : H))
          have h1x : ⁅h1, x⁆ = 0 := hxC h1 hh1
          have hx2 : ⁅x, h2⁆ = 0 := by rw [← lie_skew, hxC h2 hh2, neg_zero]
          simp only [add_lie, lie_add, smul_lie, lie_smul, hh, h1x, hx2, lie_self, smul_zero, add_zero]
          exact Submodule.zero_mem _ }
    have hT_toral : IsToral T := fun ⟨u, hu⟩ => by
      rcases Submodule.mem_sup.mp hu with ⟨h, hh, v, hv, rfl⟩
      rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
      rw [map_add, map_smul]
      have hcomm : Commute (LieAlgebra.ad F L h) (c • LieAlgebra.ad F L x) := by
        rw [commute_iff_lie_eq, lie_smul, ← LieHom.map_lie, hxC h hh, map_zero, smul_zero]
      exact (hH.1 ⟨h, hh⟩).add_of_commute hcomm (Module.End.IsSemisimple_smul c hxss)
    have hTH : T = H := hH.2 T hT_toral (fun h hh => Submodule.mem_sup_left hh)
    have hxT : x ∈ T := Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    rwa [hTH] at hxT
  -- Helper: if `n ∈ C` has `ad_L n` nilpotent and `y ∈ C` commutes with `n`, then `κ(n, y) = 0`!
  have hnil_orth : ∀ n y : L, IsNilpotent (LieAlgebra.ad F L n) → ⁅y, n⁆ = 0 →
      killingForm F L y n = 0 := fun n y hnnil hyn => by
    have hcomm : Commute (LieAlgebra.ad F L y) (LieAlgebra.ad F L n) := by
      rw [commute_iff_lie_eq, ← LieHom.map_lie, hyn, map_zero]
    exact (lemma_8_2 hcomm hnnil).2
  -- Step (3): `κ|_H` is nondegenerate!
  have hstep3 : ∀ h ∈ H, (∀ h' ∈ H, killingForm F L h h' = 0) → h = 0 := by
    intro h hh hperp
    have hperpC : ∀ x ∈ C, killingForm F L h x = 0 := by
      intro x hxC
      obtain ⟨hxs, hxn⟩ := hstep1 x hxC
      have hxsH : TauCeti.LieAlgebra.semisimplePart F x ∈ H :=
        hstep2 _ hxs (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x)
      rw [← TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x, map_add,
        hnil_orth _ h (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x) (hxn h hh),
        hperp _ hxsH, zero_add]
    have hndC := corollary_8_1 H hH.1
    have h0 : (⟨h, hHC hh⟩ : C) = 0 := hndC.1 ⟨h, hHC hh⟩ fun ⟨x, hxC⟩ => hperpC x hxC
    exact congrArg Subtype.val h0
  -- Step (4): `C` is nilpotent (by Engel's Theorem)!
  have hstep4 : LieRing.IsNilpotent C := by
    rw [← HumphreysCh1.theorem_3_2_engel (F := F) (L := C)]
    intro ⟨x, hxC⟩
    obtain ⟨hxs, hxn⟩ := hstep1 x hxC
    have hxsH : TauCeti.LieAlgebra.semisimplePart F x ∈ H :=
      hstep2 _ hxs (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x)
    -- `ad_C x = ad_C x_n` since `x_s ∈ H` centralizes `C`!
    have had_eq : LieAlgebra.ad F C ⟨x, hxC⟩ =
        LieAlgebra.ad F C ⟨TauCeti.LieAlgebra.nilpotentPart F x, hxn⟩ := by
      ext ⟨y, hyC⟩
      change ⁅x, y⁆ = ⁅TauCeti.LieAlgebra.nilpotentPart F x, y⁆
      conv_lhs => rw [← TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x]
      rw [add_lie, hyC _ hxsH, add_zero]
    rw [had_eq]
    obtain ⟨k, hk⟩ := TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x
    refine ⟨k, ?_⟩
    have hpow : ∀ (m : ℕ) (y : C),
        ((LieAlgebra.ad F C ⟨TauCeti.LieAlgebra.nilpotentPart F x, hxn⟩ ^ m) y : L) =
          (LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F x) ^ m) y.1 := by
      intro m y
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change ⁅TauCeti.LieAlgebra.nilpotentPart F x, _⁆ = ⁅TauCeti.LieAlgebra.nilpotentPart F x, _⁆
        rw [ih]
    ext y
    rw [hpow k y, hk]; rfl
  -- Step (5): `H ⊓ [C, C] = ⊥` (as ideals/submodules of `C`)!
  have hstep5 : ∀ z : C, z.1 ∈ H → z ∈ derivedSeries F C 1 → z = 0 := by
    intro z hzH hzder
    apply Subtype.ext
    refine hstep3 z.1 hzH fun h hh => ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hzder
    have hkill : ∀ w : C, w ∈ Submodule.span F {u : C | ∃ a ∈ (⊤ : LieIdeal F C),
        ∃ b ∈ (⊤ : LieIdeal F C), ⁅a, b⁆ = u} → killingForm F L w.1 h = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨a, -, b, -, rfl⟩
        change killingForm F L ⁅a.1, b.1⁆ h = 0
        rw [(killingForm_isSymm_and_associative (F := F) (L := L)).2 a.1 b.1 h,
          ← lie_skew b.1 h, b.2 h hh, neg_zero, map_zero]
      | zero => exact (killingForm F L).map_zero₂ h
      | add _ _ _ _ h1 h2 =>
        change killingForm F L (_ + _) h = 0
        rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
      | smul c _ _ h1 =>
        change killingForm F L (c • _) h = 0
        rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
    exact hkill z hzder
  -- Step (6): `C` is abelian!
  have hstep6 : IsLieAbelian C := by
    by_contra hnotab
    have hder_ne : derivedSeries F C 1 ≠ ⊥ := by
      intro hbot; apply hnotab; refine ⟨fun a b => ?_⟩
      have hab : ⁅a, b⁆ ∈ derivedSeries F C 1 := by
        rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (LieSubmodule.mem_top b)
      rwa [hbot, LieSubmodule.mem_bot] at hab
    have hne : derivedSeries F C 1 ⊓ LieAlgebra.center F C ≠ ⊥ :=
      HumphreysCh1.lemma_3_3 (F := F) (L := C) (derivedSeries F C 1) hder_ne
    obtain ⟨z, ⟨hzder, hzZ⟩, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((LieSubmodule.toSubmodule_eq_bot _).not.mpr hne)
    -- `z_n ≠ 0` (otherwise `z = z_s ∈ H ∩ [C, C] = 0` by Steps (2) & (5))!
    obtain ⟨hzsC, hznC⟩ := hstep1 z.1 z.2
    have hzn0 : TauCeti.LieAlgebra.nilpotentPart F z.1 ≠ 0 := by
      intro h0
      have hzs_eq : z.1 = TauCeti.LieAlgebra.semisimplePart F z.1 := by
        conv_lhs => rw [← TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F z.1, h0, zero_add]
      have hzH : z.1 ∈ H := hzs_eq ▸ hstep2 _ hzsC (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F z.1)
      exact hz0 (hstep5 z hzH hzder)
    -- Also `z_n ∈ Z(C)` (since `ad_L z` maps `C` into `0`, Proposition 4.2(c) gives `ad_L z_n` maps `C` into `0`)!
    have hzn_comm : ∀ y ∈ C, ⁅y, TauCeti.LieAlgebra.nilpotentPart F z.1⁆ = 0 := by
      have hmap : ∀ y ∈ C.toSubmodule, (LieAlgebra.ad F L z.1) y ∈ (⊥ : Submodule F L) := fun y hy => by
        change ⁅z.1, y⁆ = 0
        have := congrArg Subtype.val (hzZ ⟨y, hy⟩)
        rw [← lie_skew]; simpa using congrArg Neg.neg this
      have hn_map := (proposition_4_2_c (F := F) (bot_le : (⊥ : Submodule F L) ≤ C.toSubmodule) hmap).2
      have hn_eq : LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F z.1) =
          jordanNilpotentPart (F := F) (LieAlgebra.ad F L z.1) := by
        have hcomm : Commute (LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F z.1))
            (LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F z.1)) := by
          rw [commute_iff_lie_eq, ← LieHom.map_lie, ← lie_skew,
            TauCeti.LieAlgebra.lie_nilpotentPart_semisimplePart, neg_zero, map_zero]
        have hsum : LieAlgebra.ad F L z.1 =
            LieAlgebra.ad F L (TauCeti.LieAlgebra.semisimplePart F z.1) +
            LieAlgebra.ad F L (TauCeti.LieAlgebra.nilpotentPart F z.1) := by
          rw [← map_add, add_comm, TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart]
        exact (jordanParts_unique (F := F) hsum
          (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F z.1)
          (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F z.1) hcomm).2
      intro y hy
      rw [← lie_skew]; change -(LieAlgebra.ad F L _ y) = 0
      rw [hn_eq, (Submodule.mem_bot F).mp (hn_map y hy), neg_zero]
    -- Hence `κ(y, z_n) = 0` for all `y ∈ C`, contradicting Corollary 8.1!
    have hndC := corollary_8_1 H hH.1
    have h0 : (⟨TauCeti.LieAlgebra.nilpotentPart F z.1, hznC⟩ : C) = 0 :=
      hndC.2 ⟨_, hznC⟩ fun ⟨y, hyC⟩ =>
        hnil_orth _ y (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F z.1) (hzn_comm y hyC)
    exact hzn0 (congrArg Subtype.val h0)
  -- Step (7): `H = C`!
  refine le_antisymm hHC fun x hxC => ?_
  obtain ⟨hxsC, hxnC⟩ := hstep1 x hxC
  have hxn0 : TauCeti.LieAlgebra.nilpotentPart F x = 0 := by
    have hndC := corollary_8_1 H hH.1
    have h0 : (⟨TauCeti.LieAlgebra.nilpotentPart F x, hxnC⟩ : C) = 0 :=
      hndC.2 ⟨_, hxnC⟩ fun ⟨y, hyC⟩ =>
        hnil_orth _ y (TauCeti.LieAlgebra.isNilpotent_ad_nilpotentPart F x)
          (congrArg Subtype.val (trivial_lie_zero C C (⟨y, hyC⟩ : C) ⟨_, hxnC⟩))
    exact congrArg Subtype.val h0
  have hxeq : x = TauCeti.LieAlgebra.semisimplePart F x := by
    conv_lhs => rw [← TauCeti.LieAlgebra.nilpotentPart_add_semisimplePart F x, hxn0, zero_add]
  exact hxeq ▸ hstep2 _ hxsC (TauCeti.LieAlgebra.isSemisimple_ad_semisimplePart F x)

/-- **Bridge theorem (Humphreys §8.2 + Exercise 8.5):** Every maximal toral subalgebra `H` of a
finite-dimensional semisimple Lie algebra `L` (`CharZero F`, `IsAlgClosed F`) is self-normalizing
(`H.normalizer = H`) and hence a splitting Cartan subalgebra (`H.IsCartanSubalgebra`,
`LieModule.IsTriangularizable F H L`). -/
theorem isCartanSubalgebra_of_isMaximalToral [CharZero F] [IsAlgClosed F] {L : Type*}
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    H.IsCartanSubalgebra := by
  have hHab : IsLieAbelian H := lemma_8_1 H hH.1
  have hTri : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  have hHC : H = centralizerSubalgebra H := proposition_8_2 H hH
  refine ⟨inferInstance, le_antisymm ?_ H.le_normalizer⟩
  intro x hxN
  -- Write `x` in the root space decomposition `L = ⨁_α L_α`; since `x ∈ N_L(H)`, for every `h ∈ H`
  -- `⁅h, x⁆ ∈ H = L_0`, so all nonzero-weight components `x_α` vanish!
  classical
  have hdec := (rootSpaceDecomposition_of_isToral H hH.1).2.2
  -- Equivalently, `∀ h ∈ H, ⁅h, x⁆ ∈ H`: use `ad_L h` acting on `x`!
  -- Since `H = L_0 = C_L(H)`, `ad_L h (⁅h, x⁆) = 0` for all `h ∈ H`!
  -- Wait: since `ad_L h` is semisimple (`IsToral H`), `ker (ad_L h)² = ker (ad_L h)`!
  -- OH!! WHAT A ONE-LINE PROOF!! `⁅h, x⁆ ∈ H` ⟹ `⁅h, ⁅h, x⁆⁆ = 0` ⟹ `⁅h, x⁆ = 0` (since `ad_L h` is semisimple)!!
  rw [hHC, mem_centralizerSubalgebra_iff]
  intro h hh
  have h1 : ⁅h, x⁆ ∈ H := by
    rw [← lie_skew]
    exact H.neg_mem ((H.mem_normalizer_iff x).mp hxN h hh)
  have h2 : (LieAlgebra.ad F L h) ((LieAlgebra.ad F L h) x) = 0 := by
    change ⁅h, ⁅h, x⁆⁆ = 0
    exact congrArg Subtype.val (trivial_lie_zero H H (⟨h, hh⟩ : H) (⟨⁅h, x⁆, h1⟩ : H))
  obtain ⟨b, d, hbd⟩ := (isSemisimple_iff_diagonalizable (F := F) (LieAlgebra.ad F L h)).mp (hH.1 ⟨h, hh⟩)
  have hx_exp : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
  have hstep1 : LieAlgebra.ad F L h x = ∑ i, (b.repr x i * d i) • b i := by
    conv_lhs => rw [hx_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hbd i, smul_smul]
  have hstep2 : LieAlgebra.ad F L h (LieAlgebra.ad F L h x) = ∑ i, (b.repr x i * d i * d i) • b i := by
    rw [hstep1, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hbd i, smul_smul]
  rw [hstep2] at h2
  change LieAlgebra.ad F L h x = 0
  rw [hstep1]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcoeff : b.repr x i * d i * d i = 0 := by
    have h' := congrArg (b.coord i) h2
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h'
    · simpa [Module.Basis.coord_apply, Module.Basis.repr_self] using h'
    · intro j _ hji; simp [Module.Basis.coord_apply, Module.Basis.repr_self, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have h0 : b.repr x i * d i = 0 := by
    rcases mul_eq_zero.mp hcoeff with h' | hd0
    · exact h'
    · rw [hd0, mul_zero]
  rw [h0, zero_smul]

/-- **Corollary 8.2** (Humphreys §8.2, p. 37): For a maximal toral subalgebra `H` of a
finite-dimensional semisimple Lie algebra `L` (`CharZero F`, `IsAlgClosed F`), the restriction
of the Killing form `κ` to `H` is nondegenerate, inducing the canonical identification
`φ ↔ t_φ` between `H*` and `H` (`κ(t_φ, h) = φ(h)` for all `h ∈ H`). -/
theorem corollary_8_2 [CharZero F] [IsAlgClosed F] {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    ((killingForm F L).restrict H).Nondegenerate ∧
    (∀ φ : Module.Dual F H, ∃! t : H, ∀ h : H, killingForm F L t h = φ h) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have hnd : ((killingForm F L).restrict H).Nondegenerate :=
    LieAlgebra.IsKilling.traceForm_cartan_nondegenerate F L H
  refine ⟨hnd, fun φ => ⟨(LieAlgebra.IsKilling.cartanEquivDual H).symm φ, fun h => ?_, fun t ht => ?_⟩⟩
  · rw [← TauCeti.cartanEquivDual_apply_apply_eq_killingForm, LinearEquiv.apply_symm_apply]
  · apply (LieAlgebra.IsKilling.cartanEquivDual H).injective
    ext h
    rw [LinearEquiv.apply_symm_apply, TauCeti.cartanEquivDual_apply_apply_eq_killingForm, ht h]

end Sec8_2

/-! ## §8.3 Orthogonality properties (pp. 37–38) -/

section Sec8_3

variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]

/-- **Proposition 8.3(a)–(g)** (Humphreys §8.3, p. 37): Let `H` be a maximal toral subalgebra of
semisimple `L` (`CharZero F`, `IsAlgClosed F`), `Φ = H.root` the set of roots, and
`t_α = (cartanEquivDual H).symm α` (`h_α = coroot α = 2 t_α / κ(t_α, t_α)`). Then:
- **(a)** `Φ` spans `H*`;
- **(b)** If `α ∈ Φ`, then `-α ∈ Φ`;
- **(c)** For `α ∈ Φ`, `x ∈ L_α`, `y ∈ L_{-α}`, `[x, y] = κ(x, y) • t_α`;
- **(d)** For `α ∈ Φ`, `[L_α, L_{-α}] = F • t_α` is 1-dimensional with basis `t_α`;
- **(e)** For `α ∈ Φ`, `α(t_α) = κ(t_α, t_α) ≠ 0`;
- **(f)** For `α ∈ Φ` and any nonzero `x_α ∈ L_α`, there exists `y_α ∈ L_{-α}` such that
  `(x_α, y_α, h_α = [x_α, y_α])` is an `sl(2, F)`-triple spanning a 3-dimensional simple
  subalgebra `S_α ≃ₗ⁅F⁆ sl(2, F)` via `x_α ↦ x, y_α ↦ y, h_α ↦ h`;
- **(g)** `h_α = (2 / κ(t_α, t_α)) • t_α` and `h_α = -h_{-α}`. -/
theorem proposition_8_3 (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    -- (a) `Φ` spans `H*`
    (Submodule.span F ({α : LieModule.Weight F H L | α.IsNonZero}.image
      (LieModule.Weight.toLinear F H L)) = ⊤) ∧
    -- (b) `α ∈ Φ ⟹ -α ∈ Φ`
    (∀ α : LieModule.Weight F H L, α.IsNonZero → (-α).IsNonZero) ∧
    -- (c) `x ∈ L_α, y ∈ L_{-α} ⟹ [x, y] = κ(x, y) • t_α`
    (∀ (α : LieModule.Weight F H L) {x y : L},
      x ∈ LieAlgebra.rootSpace H α → y ∈ LieAlgebra.rootSpace H (-α) →
      ⁅x, y⁆ = killingForm F L x y • (((LieAlgebra.IsKilling.cartanEquivDual H).symm α : H) : L)) ∧
    -- (d) `[L_α, L_{-α}]` is 1-dimensional with basis `t_α`
    (∀ (α : LieModule.Weight F H L), α.IsNonZero →
      (LieAlgebra.corootSpace α).toSubmodule = F ∙ (LieAlgebra.IsKilling.cartanEquivDual H).symm α ∧
      Module.finrank F (LieAlgebra.corootSpace α) = 1) ∧
    -- (e) `α(t_α) = κ(t_α, t_α) ≠ 0`
    (∀ (α : LieModule.Weight F H L), α.IsNonZero →
      let tα := (LieAlgebra.IsKilling.cartanEquivDual H).symm α
      α tα = killingForm F L tα tα ∧ killingForm F L tα tα ≠ 0) ∧
    -- (f) For any nonzero `x_α ∈ L_α`, `∃ y_α ∈ L_{-α}` with `sl(2, F)`-triple `(x_α, y_α, h_α)`
    (∀ (α : LieModule.Weight F H L), α.IsNonZero → ∀ xα ∈ LieAlgebra.rootSpace H α, xα ≠ 0 →
      ∃ yα ∈ LieAlgebra.rootSpace H (-α),
        let hα : L := (LieAlgebra.IsKilling.coroot α : L)
        ⁅xα, yα⁆ = hα ∧ ⁅hα, xα⁆ = (2 : F) • xα ∧ ⁅hα, yα⁆ = -((2 : F) • yα) ∧
        ∃ Sα : LieSubalgebra F L, ∃ e : Sl2 F ≃ₗ⁅F⁆ Sα,
          (e (sl2X F) : L) = xα ∧ (e (sl2Y F) : L) = yα ∧ (e (sl2H F) : L) = hα) ∧
    -- (g) `h_α = (2 / κ(t_α, t_α)) • t_α` and `h_α = -h_{-α}`
    (∀ (α : LieModule.Weight F H L), α.IsNonZero →
      let tα := (LieAlgebra.IsKilling.cartanEquivDual H).symm α
      LieAlgebra.IsKilling.coroot α = ((2 : F) / killingForm F L tα tα) • tα ∧
      LieAlgebra.IsKilling.coroot α = -LieAlgebra.IsKilling.coroot (-α)) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  have htα_val : ∀ (α : LieModule.Weight F H L),
      let tα := (LieAlgebra.IsKilling.cartanEquivDual H).symm α
      α tα = killingForm F L tα tα := fun α => by
    dsimp only
    rw [← TauCeti.cartanEquivDual_apply_apply_eq_killingForm, LinearEquiv.apply_symm_apply]
    rfl
  refine ⟨LieAlgebra.IsKilling.span_weight_isNonZero_eq_top F L H,
    fun α hα => LieModule.Weight.IsNonZero.neg hα,
    fun α _ _ hx hy => LieAlgebra.IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hx hy,
    fun α hα => ?_, fun α hα => ?_, fun α hα xα hxα hxα0 => ?_, fun α hα => ?_⟩
  · -- (d)
    have hsp := LieAlgebra.IsKilling.coe_corootSpace_eq_span_singleton' (K := F) (L := L) (H := H) α
    have ht0 : (LieAlgebra.IsKilling.cartanEquivDual H).symm α ≠ 0 := by
      intro h0
      have hne := LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H := H) hα
      rw [h0] at hne
      exact hne (by rw [← LieModule.Weight.toLinear_apply, map_zero])
    refine ⟨hsp, ?_⟩
    change Module.finrank F (LieAlgebra.corootSpace α).toSubmodule = 1
    rw [hsp, finrank_span_singleton ht0]
  · -- (e)
    have hne := LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H := H) hα
    exact ⟨htα_val α, by rwa [← htα_val α]⟩
  · -- (f)
    have hκne : killingForm F L (((LieAlgebra.IsKilling.cartanEquivDual H).symm α : H) : L)
        (((LieAlgebra.IsKilling.cartanEquivDual H).symm α : H) : L) ≠ 0 := by
      rw [← htα_val α]
      exact LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero (H := H) hα
    obtain ⟨y', hy', hκ'⟩ : ∃ y' ∈ LieAlgebra.rootSpace H (-α), killingForm F L xα y' ≠ 0 := by
      by_contra hall; push Not at hall
      have hker := LieAlgebra.mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg F L H hxα hall
      rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker
      exact hxα0 hker
    let tα := (LieAlgebra.IsKilling.cartanEquivDual H).symm α
    let yα : L := ((2 : F) / (killingForm F L tα tα * killingForm F L xα y')) • y'
    have hyα : yα ∈ LieAlgebra.rootSpace H (-α) := Submodule.smul_mem _ _ hy'
    have hxy : ⁅xα, yα⁆ = (LieAlgebra.IsKilling.coroot α : L) := by
      rw [LieAlgebra.IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg hxα hyα]
      have hκxy : killingForm F L xα yα = (2 : F) / killingForm F L tα tα := by
        simp only [yα, map_smul, smul_eq_mul]
        field_simp [hκne, hκ']
      rw [hκxy]
      change ((2 : F) / killingForm F L tα tα) • (tα : L) =
        ((2 • (α tα)⁻¹ • tα : H) : L)
      rw [htα_val α, two_smul]
      change ((2 : F) / killingForm F L tα tα) • (tα : L) =
        ((killingForm F L tα tα)⁻¹ • (tα : L)) + ((killingForm F L tα tα)⁻¹ • (tα : L))
      rw [← add_smul, ← two_mul, div_eq_mul_inv]
    have hhx : ⁅(LieAlgebra.IsKilling.coroot α : L), xα⁆ = (2 : F) • xα := by
      have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hxα (LieAlgebra.IsKilling.coroot α)
      rw [LieAlgebra.IsKilling.root_apply_coroot hα] at this
      exact this
    have hhy : ⁅(LieAlgebra.IsKilling.coroot α : L), yα⁆ = -((2 : F) • yα) := by
      have := LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hyα (LieAlgebra.IsKilling.coroot α)
      have hneg : (-⇑α) (LieAlgebra.IsKilling.coroot α) = -2 := by
        simp [LieAlgebra.IsKilling.root_apply_coroot hα]
      rw [hneg, neg_smul] at this
      exact this
    -- Build `φ : Sl2 F →ₗ⁅F⁆ L` mapping `x ↦ xα, y ↦ yα, h ↦ hα`, injective since `sl(2, F)` is simple!
    let φ : Sl2 F →ₗ⁅F⁆ L :=
      TauCeti.lieHomOfSl2Basis (TauCeti.slFinTwoBasis F)
        (TauCeti.lie_slFinTwoBasis_zero_one F)
        (TauCeti.lie_slFinTwoBasis_two_zero F)
        (TauCeti.lie_slFinTwoBasis_two_one F)
        xα yα (LieAlgebra.IsKilling.coroot α : L) hxy hhx hhy
    have hφX : φ (sl2X F) = xα := by
      rw [← slFinTwoBasis_zero_eq_sl2X]
      exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 0
    have hφY : φ (sl2Y F) = yα := by
      rw [← slFinTwoBasis_one_eq_sl2Y]
      exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 1
    have hφH : φ (sl2H F) = (LieAlgebra.IsKilling.coroot α : L) := by
      rw [← slFinTwoBasis_two_eq_sl2H]
      exact TauCeti.lieHomOfSl2Basis_apply _ _ _ _ _ _ _ _ _ _ 2
    have hφ_ne : φ ≠ 0 := fun h0 => hxα0 (by rw [← hφX, h0]; rfl)
    have hker : φ.ker = ⊥ := by
      have hsimp : LieAlgebra.IsSimple F (Sl2 F) :=
        HumphreysCh1.isSimple_sl2 (F := F) two_ne_zero
      rcases hsimp.eq_bot_or_eq_top φ.ker with hbot | htop
      · exact hbot
      · exfalso; apply hφ_ne; apply LieHom.ext; intro z
        have hz : z ∈ φ.ker := htop ▸ trivial
        exact hz
    have hφ_inj : Function.Injective φ := (LieHom.ker_eq_bot φ).mp hker
    let e : Sl2 F ≃ₗ⁅F⁆ φ.range :=
      LieEquiv.ofBijective φ.rangeRestrict
        ⟨fun a b h => hφ_inj (congrArg Subtype.val h), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
    exact ⟨yα, hyα, hxy, hhx, hhy, φ.range, e, hφX, hφY, hφH⟩
  · -- (g)
    refine ⟨?_, ?_⟩
    · change 2 • (α ((LieAlgebra.IsKilling.cartanEquivDual H).symm α))⁻¹ •
          (LieAlgebra.IsKilling.cartanEquivDual H).symm α = _
      rw [htα_val α, two_smul, ← add_smul, ← two_mul, div_eq_mul_inv]
    · rw [LieAlgebra.IsKilling.coroot_neg, neg_neg]

end Sec8_3

/-! ## §8.4 Integrality properties (pp. 38–39) -/

section Sec8_4

variable {F L : Type*} [Field F] [CharZero F] [IsAlgClosed F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [LieAlgebra.HasTrivialRadical F L]

/-- **Proposition 8.4(a)–(f)** (Humphreys §8.4, p. 39): Let `H` be a maximal toral subalgebra of
semisimple `L` (`CharZero F`, `IsAlgClosed F`). Then:
- **(a)** For every `α ∈ Φ`, `dim L_α = 1`, `S_α = L_α + L_{-α} + H_α` (`H_α = [L_α, L_{-α}]`),
  and for each nonzero `x_α ∈ L_α` there is a **unique** `y_α ∈ L_{-α}` with `[x_α, y_α] = h_α`;
- **(b)** For `α ∈ Φ`, the only scalar multiples `c • α` that are roots are `±α`;
- **(c)** For `α, β ∈ Φ`, `β(h_α) ∈ ℤ` (Cartan integers) and `β - β(h_α) α ∈ Φ`;
- **(d)** If `α, β, α + β ∈ Φ`, then `[L_α, L_β] = L_{α + β}`;
- **(e)** For `α, β ∈ Φ` with `β ≠ ±α`, letting `r = chainBotCoeff α β` and `q = chainTopCoeff α β`,
  `β + i α ∈ Φ` for all `-r ≤ i ≤ q` (and no other `i : ℤ`), and `β(h_α) = r - q`;
- **(f)** `L` is generated as a Lie algebra by the root spaces `{L_α : α ∈ Φ}`. -/
theorem proposition_8_4 (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    -- (a) `dim L_α = 1`, `S_α = L_α + L_{-α} + H_α`, unique `y_α`
    (∀ (α : LieModule.Weight F H L) (hα : α.IsNonZero),
      Module.finrank F (LieAlgebra.rootSpace H α) = 1 ∧
      LieAlgebra.IsKilling.sl2SubmoduleOfRoot hα =
        LieModule.genWeightSpace L α ⊔ LieModule.genWeightSpace L (-α) ⊔
          LieAlgebra.IsKilling.corootSubmodule α ∧
      ∀ xα ∈ LieAlgebra.rootSpace H α, xα ≠ 0 →
        ∃! yα : L, yα ∈ LieAlgebra.rootSpace H (-α) ∧ ⁅xα, yα⁆ = (LieAlgebra.IsKilling.coroot α : L)) ∧
    -- (b) Only scalar multiples of `α` that are roots are `±α`
    (∀ (α β : LieModule.Weight F H L), α.IsNonZero → β.IsNonZero →
      ∀ c : F, (β : H → F) = c • (α : H → F) → c = 1 ∨ c = -1) ∧
    -- (c) Cartan integers `β(h_α) ∈ ℤ` and reflections `β - β(h_α) α ∈ Φ`
    (∀ (α β : LieModule.Weight F H L), α.IsNonZero → β.IsNonZero →
      (∃ n : ℤ, β (LieAlgebra.IsKilling.coroot α) = (n : F)) ∧
      LieAlgebra.rootSpace H ((β : H → F) - β (LieAlgebra.IsKilling.coroot α) • (α : H → F)) ≠ ⊥ ∧
      ((β : H → F) - β (LieAlgebra.IsKilling.coroot α) • (α : H → F)) ≠ 0) ∧
    -- (d) `α, β, α + β ∈ Φ ⟹ [L_α, L_β] = L_{α + β}`
    (∀ (α β : LieModule.Weight F H L), α.IsNonZero → β.IsNonZero →
      (α : H → F) + (β : H → F) ≠ 0 → LieAlgebra.rootSpace H ((α : H → F) + (β : H → F)) ≠ ⊥ →
      ∀ z ∈ LieAlgebra.rootSpace H ((α : H → F) + (β : H → F)),
        ∃ x ∈ LieAlgebra.rootSpace H α, ∃ y ∈ LieAlgebra.rootSpace H β, ⁅x, y⁆ = z) ∧
    -- (e) `α`-string through `β` (`β ≠ ±α`) and `β(h_α) = r - q`
    (∀ (α β : LieModule.Weight F H L), α.IsNonZero → β.IsNonZero →
      (β : H → F) ≠ α → (β : H → F) ≠ -α →
      let r : ℕ := LieModule.chainBotCoeff α β
      let q : ℕ := LieModule.chainTopCoeff α β
      (∀ i : ℤ,
        (LieAlgebra.rootSpace H ((β : H → F) + i • (α : H → F)) ≠ ⊥ ∧
          (β : H → F) + i • (α : H → F) ≠ 0) ↔ -(r : ℤ) ≤ i ∧ i ≤ q) ∧
      β (LieAlgebra.IsKilling.coroot α) = ((r : ℤ) - (q : ℤ) : ℤ)) ∧
    -- (f) `L` is generated as a Lie algebra by `⋃_{α ∈ Φ} L_α`
    (LieSubalgebra.lieSpan F L (⋃ α ∈ H.root, (LieAlgebra.rootSpace H α : Set L)) = ⊤) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  refine ⟨fun α hα => ?_, fun α β hα hβ c hc => ?_, fun α β hα hβ => ?_,
    fun α β hα hβ hαβ hne z hz => ?_, fun α β hα hβ hne1 hne2 => ?_, ?_⟩
  · -- (a)
    refine ⟨LieAlgebra.IsKilling.finrank_rootSpace_eq_one α hα,
      LieAlgebra.IsKilling.sl2SubmoduleOfRoot_eq_sup α hα,
      fun xα hxα hxα0 => ?_⟩
    obtain ⟨yα, hyα, hxy, -⟩ := (proposition_8_3 H hH).2.2.2.2.2.1 α hα xα hxα hxα0
    refine ⟨yα, ⟨hyα, hxy⟩, fun y' ⟨hy', hxy'⟩ => ?_⟩
    have h1 := LieAlgebra.IsKilling.finrank_rootSpace_eq_one (-α) (LieModule.Weight.IsNonZero.neg hα)
    have hyα0 : yα ≠ 0 := fun h0 => by
      rw [h0, lie_zero] at hxy
      exact (LieAlgebra.IsKilling.coroot_eq_zero_iff (H := H)).not.mpr hα
        (Subtype.ext hxy.symm)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp <| by
      rwa [← LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span (-α) (LieModule.Weight.IsNonZero.neg hα)
        yα hyα0 hyα]
    have hbr : c • (LieAlgebra.IsKilling.coroot α : L) = (LieAlgebra.IsKilling.coroot α : L) := by
      calc c • (LieAlgebra.IsKilling.coroot α : L) = c • ⁅xα, yα⁆ := by rw [hxy]
        _ = ⁅xα, c • yα⁆ := by rw [lie_smul]
        _ = ⁅xα, y'⁆ := by rw [hc]
        _ = (LieAlgebra.IsKilling.coroot α : L) := hxy'
    have hcor0 : (LieAlgebra.IsKilling.coroot α : L) ≠ 0 := fun h0 =>
      (LieAlgebra.IsKilling.coroot_eq_zero_iff (H := H)).not.mpr hα (Subtype.ext h0)
    have hc1 : c = 1 := by
      have hsub : (c - 1) • (LieAlgebra.IsKilling.coroot α : L) = 0 := by
        rw [sub_smul, one_smul, hbr, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hcor0)
    rw [← hc, hc1, one_smul]
  · -- (b)
    rcases LieAlgebra.IsKilling.eq_neg_one_or_eq_zero_or_eq_one_of_eq_smul α β hα c hc with
      rfl | rfl | rfl
    · exact Or.inr rfl
    · exfalso; exact hβ (by rwa [zero_smul] at hc)
    · exact Or.inl rfl
  · -- (c)
    refine ⟨⟨LieModule.chainBotCoeff α β - LieModule.chainTopCoeff α β,
      LieAlgebra.IsKilling.apply_coroot_eq_cast α β⟩,
      (LieAlgebra.IsKilling.reflectRoot α β).genWeightSpace_ne_bot,
      LieAlgebra.IsKilling.reflectRoot_isNonZero α β hβ⟩
  · -- (d)
    obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
    obtain ⟨y, hy, hxy⟩ := TauCeti.exists_mem_rootSpace_lie_eq hα hβ hαβ hne hx hx0 hz
    exact ⟨x, hx, y, hy, hxy⟩
  · -- (e)
    dsimp only
    refine ⟨fun i => ?_, LieAlgebra.IsKilling.apply_coroot_eq_cast α β⟩
    have hiff := LieAlgebra.IsKilling.rootSpace_zsmul_add_ne_bot_iff α β hα i
    rw [add_comm]
    constructor
    · rintro ⟨hne, -⟩
      obtain ⟨h1, h2⟩ := hiff.mp hne
      exact ⟨neg_le.mp h2, h1⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hiff.mpr ⟨h2, neg_le.mpr h1⟩, fun h0 => ?_⟩
      -- If `i • α + β = 0`, then `β = (-i) • α`, so `β = ±α` by part (b), contradiction!
      have hsm : (β : H → F) = (-(i : F)) • (α : H → F) := by
        rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]
        simpa [Int.cast_smul_eq_zsmul] using h0
      rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul α β hβ (-(i : F)) hsm with h | h
      · exact hne2 (congrArg (fun w : LieModule.Weight F H L => (w : H → F)) h)
      · exact hne1 (congrArg (fun w : LieModule.Weight F H L => (w : H → F)) h)
  · -- (f)
    let S := LieSubalgebra.lieSpan F L (⋃ α ∈ H.root, (LieAlgebra.rootSpace H α : Set L))
    have hLα : ∀ α : LieModule.Weight F H L, α.IsNonZero →
        (LieAlgebra.rootSpace H α).toSubmodule ≤ S.toSubmodule := fun α hα x hx =>
      LieSubalgebra.subset_lieSpan (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩) hx)
    -- Every coroot `coroot α` lies in `[L_α, L_{-α}] ≤ S`, and coroots span `H`!
    have hH_le : H.toSubmodule ≤ S.toSubmodule := by
      have hbi := LieAlgebra.IsKilling.biSup_corootSubmodule_eq_cartan (K := F) (L := L) (H := H)
      rw [← LieSubalgebra.coe_toLieSubmodule, ← hbi, LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun α => ?_
      rw [LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun hα => ?_
      -- `corootSubmodule α` is spanned by `(coroot α : L) = ⁅x_α, y_α⁆ ∈ S`!
      intro x hx
      rcases (LieSubmodule.mem_map _).mp hx with ⟨u, hu, rfl⟩
      let uH : H := ⟨u.1, u.2⟩
      have hu' : uH ∈ (LieAlgebra.corootSpace α).toSubmodule := hu
      rw [LieAlgebra.IsKilling.coe_corootSpace_eq_span_singleton] at hu'
      rcases Submodule.mem_span_singleton.mp hu' with ⟨c, hc⟩
      obtain ⟨xα, hxα, hxα0⟩ := α.exists_ne_zero
      obtain ⟨yα, hyα, hxy, -⟩ := (proposition_8_3 H hH).2.2.2.2.2.1 α hα xα hxα hxα0
      have hcorS : (LieAlgebra.IsKilling.coroot α : L) ∈ S := by
        rw [← hxy]
        exact S.lie_mem (hLα α hα hxα) (hLα (-α) (LieModule.Weight.IsNonZero.neg hα) hyα)
      have hueq : H.toLieSubmodule.incl u = c • (LieAlgebra.IsKilling.coroot α : L) := by
        change (uH : L) = _
        rw [← hc]; rfl
      rw [hueq]
      exact S.smul_mem c hcorS
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ ⨆ α : LieModule.Weight F H L, (LieAlgebra.rootSpace H α).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' F H L]; trivial
    have hle : (⨆ α : LieModule.Weight F H L, (LieAlgebra.rootSpace H α).toSubmodule) ≤ S.toSubmodule := by
      refine iSup_le fun α => ?_
      by_cases hα : α.IsNonZero
      · exact hLα α hα
      · have hz : (α : H → F) = 0 := not_not.mp hα
        rw [hz, LieAlgebra.rootSpace_zero_eq, LieSubalgebra.coe_toLieSubmodule]
        exact hH_le
    exact hle hx

end Sec8_4

/-! ## §8.5 Rationality properties and Summary (pp. 39–40) -/

section Sec8_5

variable {F L : Type*} [Field F] [CharZero F]
  [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]

/-- **Humphreys §8.5 (p. 40):** The `ℚ`-subspace `E_ℚ` of `H*` spanned over `ℚ` by the roots `Φ`. -/
noncomputable def rootRationalSpan (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    Submodule ℚ (Module.Dual F H) :=
  Submodule.span ℚ (Set.range (fun α : H.root => (α.1 : Module.Dual F H)))

/-- The real Euclidean space `E = ℝ ⊗_ℚ E_ℚ` (Humphreys §8.5, p. 40). -/
abbrev rootRealSpace (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    Type _ :=
  ℝ ⊗[ℚ] rootRationalSpan H

omit [FiniteDimensional F L] in
private theorem rat_smul_dual_eq_cast_smul (H : LieSubalgebra F L) (q : ℚ) (w : Module.Dual F H) :
    q • w = (q : F) • w := by
  ext h; simp [Rat.smul_def]

/-- Helper: For any two roots `α, β ∈ H.root`, `invForm α β` is a rational number in `F`. -/
theorem exists_rat_invForm_root_root (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α β : H.root) :
    ∃ q : ℚ, TauCeti.invForm (H := H) (α.1 : Module.Dual F H) (β.1 : Module.Dual F H) = (q : F) := by
  obtain ⟨r, -, hr⟩ := TauCeti.exists_pos_rat_invForm_root_self (H := H) (H.isNonZero_coe_root β)
  have hnorm := TauCeti.invForm_coroot_weight (H := H) (α.1 : Module.Dual F H) β.1
  have hint := LieAlgebra.IsKilling.apply_coroot_eq_cast (H := H) β.1 α.1
  rw [show (α.1 : Module.Dual F H) (LieAlgebra.IsKilling.coroot β.1) =
    (LieModule.chainBotCoeff β.1 α.1 - LieModule.chainTopCoeff β.1 α.1 : ℤ) from hint, hr] at hnorm
  refine ⟨((LieModule.chainBotCoeff β.1 α.1 - LieModule.chainTopCoeff β.1 α.1 : ℤ) : ℚ) * r / 2, ?_⟩
  push_cast at hnorm ⊢
  linear_combination -hnorm / 2

/-- Helper: For any two elements `u, v ∈ E_ℚ = rootRationalSpan H`, `invForm u v` is rational. -/
theorem exists_rat_invForm_mem_rootRationalSpan (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (u v : rootRationalSpan H) :
    ∃ q : ℚ, TauCeti.invForm (H := H) u.1 v.1 = (q : F) := by
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  induction hu using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨α, rfl⟩
    induction hv using Submodule.span_induction with
    | mem b hb =>
      rcases hb with ⟨β, rfl⟩
      exact exists_rat_invForm_root_root H α β
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h1 h2 =>
      rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
      exact ⟨q1 + q2, by rw [map_add, hq1, hq2]; push_cast; rfl⟩
    | smul c w _ h1 =>
      rcases h1 with ⟨q1, hq1⟩
      refine ⟨c * q1, ?_⟩
      dsimp only
      rw [rat_smul_dual_eq_cast_smul H c w, map_smul, smul_eq_mul, hq1]; push_cast; rfl
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h1 h2 =>
    rcases h1 with ⟨q1, hq1⟩; rcases h2 with ⟨q2, hq2⟩
    exact ⟨q1 + q2, by rw [map_add, LinearMap.add_apply, hq1, hq2]; push_cast; rfl⟩
  | smul c w _ h1 =>
    rcases h1 with ⟨q1, hq1⟩
    refine ⟨c * q1, ?_⟩
    dsimp only
    rw [rat_smul_dual_eq_cast_smul H c w, map_smul, LinearMap.smul_apply, smul_eq_mul, hq1]; push_cast; rfl

/-- The rational-valued bilinear form `(·, ·)` on `E_ℚ = rootRationalSpan H` obtained by
restricting `TauCeti.invForm` (Humphreys §8.5, p. 40). -/
noncomputable def ratInvForm (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    LinearMap.BilinForm ℚ (rootRationalSpan H) :=
  let val : rootRationalSpan H → rootRationalSpan H → ℚ :=
    fun u v => (exists_rat_invForm_mem_rootRationalSpan H u v).choose
  have hval : ∀ u v, (val u v : F) = TauCeti.invForm (H := H) u.1 v.1 := fun u v =>
    (exists_rat_invForm_mem_rootRationalSpan H u v).choose_spec.symm
  LinearMap.mk₂ ℚ val
    (fun u1 u2 v => Rat.cast_injective (α := F) (by
      rw [Rat.cast_add, hval, hval, hval]; exact LinearMap.map_add₂ _ _ _ _))
    (fun c u v => Rat.cast_injective (α := F) (by
      rw [smul_eq_mul, Rat.cast_mul, hval, hval, Submodule.coe_smul, rat_smul_dual_eq_cast_smul H c u.1,
        map_smul, LinearMap.smul_apply, smul_eq_mul]))
    (fun u v1 v2 => Rat.cast_injective (α := F) (by
      rw [Rat.cast_add, hval, hval, hval]; exact map_add _ _ _))
    (fun c u v => Rat.cast_injective (α := F) (by
      rw [smul_eq_mul, Rat.cast_mul, hval, hval, Submodule.coe_smul, rat_smul_dual_eq_cast_smul H c v.1,
        map_smul, smul_eq_mul]))

theorem ratInvForm_cast (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (u v : rootRationalSpan H) :
    ((ratInvForm H u v : ℚ) : F) = TauCeti.invForm (H := H) u.1 v.1 :=
  (exists_rat_invForm_mem_rootRationalSpan H u v).choose_spec.symm

/-- Embedding of a root `α ∈ H.root` into `E_ℚ = rootRationalSpan H`. -/
noncomputable def rootToRational (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) : rootRationalSpan H :=
  ⟨(α.1 : Module.Dual F H), Submodule.subset_span ⟨α, rfl⟩⟩

/-- **Humphreys §8.5 (p. 40):** `ratInvForm` on `E_ℚ` is symmetric, equals the sum-of-products
`∑_{α ∈ Φ} (α, u)(α, v)`, and is **positive definite** (`0 < (u, u)` for all `u ≠ 0`). -/
theorem ratInvForm_properties (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    LinearMap.IsSymm (ratInvForm H) ∧
    (∀ u v : rootRationalSpan H,
      ratInvForm H u v = ∑ α : H.root, ratInvForm H (rootToRational H α) u *
        ratInvForm H (rootToRational H α) v) ∧
    (∀ u : rootRationalSpan H, 0 ≤ ratInvForm H u u) ∧
    (∀ u : rootRationalSpan H, u ≠ 0 → 0 < ratInvForm H u u) ∧
    (ratInvForm H).Nondegenerate := by
  have hsym : LinearMap.IsSymm (ratInvForm H) := ⟨fun u v => Rat.cast_injective (α := F) (by
    simp only [RingHom.id_apply]
    rw [ratInvForm_cast, ratInvForm_cast]
    exact (TauCeti.invForm_isSymm (H := H)).eq u.1 v.1)⟩
  have hsum : ∀ u v : rootRationalSpan H,
      ratInvForm H u v = ∑ α : H.root, ratInvForm H (rootToRational H α) u *
        ratInvForm H (rootToRational H α) v := fun u v => Rat.cast_injective (α := F) (by
    rw [ratInvForm_cast, Rat.cast_sum, TauCeti.invForm_eq_sum_root]
    rw [← Finset.sum_coe_sort H.root]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Rat.cast_mul, ratInvForm_cast, ratInvForm_cast]; rfl)
  have hnn : ∀ u : rootRationalSpan H, 0 ≤ ratInvForm H u u := fun u => by
    rw [hsum u u]; exact Finset.sum_nonneg fun α _ => mul_self_nonneg _
  have hpos : ∀ u : rootRationalSpan H, u ≠ 0 → 0 < ratInvForm H u u := fun u hu0 => by
    refine lt_of_le_of_ne (hnn u) fun h0 => hu0 ?_
    rw [hsum u u] at h0
    have hall : ∀ α : H.root, ratInvForm H (rootToRational H α) u = 0 := fun α => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => mul_self_nonneg _).mp h0.symm α (Finset.mem_univ α)
      exact mul_self_eq_zero.mp hterm
    apply Subtype.ext
    refine TauCeti.eq_zero_of_forall_invForm_root_eq_zero fun α hα => ?_
    have h := hall ⟨α, hα⟩
    have hc := ratInvForm_cast H (rootToRational H ⟨α, hα⟩) u
    rw [h, Rat.cast_zero] at hc
    exact hc.symm
  have hnd : (ratInvForm H).Nondegenerate :=
    ⟨fun u hu => by by_contra hu0; exact (hpos u hu0).ne' (hu u),
     fun u hu => by by_contra hu0; exact (hpos u hu0).ne' (hu u)⟩
  exact ⟨hsym, hsum, hnn, hpos, hnd⟩

/-- **Humphreys §8.5 (pp. 39–40):** Any `F`-basis of `H*` consisting of roots is also a `ℚ`-basis
of `E_ℚ = rootRationalSpan H`; hence `dim_ℚ E_ℚ = dim_F H* = dim_F H`. -/
theorem exists_rootRationalBasis (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (f : ι → H.root),
      Module.finrank ℚ (rootRationalSpan H) = Module.finrank F (Module.Dual F H) ∧
      Nonempty (Module.Basis ι ℚ (rootRationalSpan H)) ∧
      LinearIndependent F (fun i => ((f i).1 : Module.Dual F H)) ∧
      Submodule.span F (Set.range (fun i => ((f i).1 : Module.Dual F H))) = ⊤ := by
  classical
  -- Extract an `F`-basis of `Dual F H` contained in `Set.range (fun α : H.root => (α.1 : Dual F H))`!
  let S : Set (Module.Dual F H) := Set.range (fun α : H.root => (α.1 : Module.Dual F H))
  have hS_span : Submodule.span F S = ⊤ := by
    have h := LieAlgebra.IsKilling.span_weight_isNonZero_eq_top F L H
    convert h using 2
    ext x
    simp only [S, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists]
    constructor
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, by simpa [LieSubalgebra.root] using hα, rfl⟩
    · rintro ⟨α, hα, rfl⟩; exact ⟨α, by simpa [LieSubalgebra.root] using hα, rfl⟩
  obtain ⟨I, hIS, hIspan, hIli⟩ := exists_linearIndependent F S
  rw [hS_span] at hIspan
  have hI_fin : I.Finite := hIli.finite
  let _ : Fintype I := hI_fin.fintype
  let bF : Module.Basis I F (Module.Dual F H) := Module.Basis.mk hIli (by rw [Subtype.range_coe, hIspan])
  -- Each `i : I` comes from some root `f i : H.root`!
  have hf_ex : ∀ i : I, ∃ α : H.root, (α.1 : Module.Dual F H) = i.1 := fun i => hIS i.2
  choose f hf using hf_ex
  -- Rational Gram matrix `G_{ij} = (f i, f j)` over `ℚ`: nonsingular in `F`, hence nonsingular in `ℚ`!
  let G : Matrix I I ℚ := Matrix.of fun i j => ratInvForm H (rootToRational H (f i)) (rootToRational H (f j))
  have hGdetF : (G.map (Rat.castHom F)).det ≠ 0 := by
    -- If `G.map cast` were singular, there'd be nonzero `v : I → F` in its kernel, giving a nonzero
    -- `w = ∑ v_i f_i ∈ Dual F H` orthogonal to every `f_j`, contradicting nondegeneracy of `invForm`!
    intro hdet0
    obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    let w : Module.Dual F H := ∑ j : I, v j • ((f j).1 : Module.Dual F H)
    have hw0 : w ≠ 0 := by
      intro h0
      have hliF : LinearIndependent F (fun j : I => ((f j).1 : Module.Dual F H)) := by
        simpa [hf] using hIli
      have hall := Fintype.linearIndependent_iff.mp hliF v h0
      exact hv0 (funext hall)
    have hperp : ∀ i : I, TauCeti.invForm (H := H) ((f i).1 : Module.Dual F H) w = 0 := by
      intro i
      simp only [w, map_sum, map_smul, smul_eq_mul]
      have hi := congrFun hGv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply,
        Rat.coe_castHom, G] at hi
      simp only [ratInvForm_cast, mul_comm] at hi
      exact hi
    have hperp_all : ∀ u : Module.Dual F H, TauCeti.invForm (H := H) u w = 0 := by
      intro u
      have hu : u ∈ Submodule.span F (Set.range (fun i : I => ((f i).1 : Module.Dual F H))) := by
        have : Set.range (fun i : I => ((f i).1 : Module.Dual F H)) = I := by
          ext x; simp only [Set.mem_range, hf]; exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
        rw [this, hIspan]; trivial
      induction hu using Submodule.span_induction with
      | mem _ hm => rcases hm with ⟨i, rfl⟩; exact hperp i
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
      | smul c _ _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
    exact hw0 ((TauCeti.invForm_nondegenerate (H := H)).2 w hperp_all)
  have hGdetQ : G.det ≠ 0 := by
    intro h0
    have h1 : (G.map (Rat.castHom F)).det = (G.det : F) :=
      (RingHom.map_det (Rat.castHom F) G).symm
    rw [h1, h0, Rat.cast_zero] at hGdetF
    exact hGdetF rfl
  -- Therefore EVERY root `β ∈ H.root` lies in the `ℚ`-span of `{rootToRational H (f i) | i : I}`!
  have hroot_mem_span : ∀ β : H.root,
      rootToRational H β ∈ Submodule.span ℚ (Set.range (fun i : I => rootToRational H (f i))) := by
    intro β
    let rhs : I → ℚ := fun i => ratInvForm H (rootToRational H (f i)) (rootToRational H β)
    let c : I → ℚ := Matrix.mulVec G⁻¹ rhs
    have hGc : Matrix.mulVec G c = rhs := by
      simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hGdetQ),
        Matrix.one_mulVec]
    have hβ_eq : rootToRational H β = ∑ j : I, c j • rootToRational H (f j) := by
      apply Subtype.ext
      -- Compare `invForm` pairings against every `f i` (which form an `F`-basis of `Dual F H`)!
      have hdiff : (rootToRational H β).1 - (∑ j : I, c j • rootToRational H (f j)).1 = 0 := by
        refine (TauCeti.invForm_nondegenerate (H := H)).2 _ fun u => ?_
        have hperp : ∀ i : I, TauCeti.invForm (H := H) ((f i).1 : Module.Dual F H)
            ((rootToRational H β).1 - (∑ j : I, c j • rootToRational H (f j)).1) = 0 := by
          intro i
          rw [map_sub, sub_eq_zero]
          have hhi : Matrix.mulVec G c i = rhs i := congrFun hGc i
          have hcast := congrArg (fun q : ℚ => (q : F)) hhi
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Rat.cast_sum, Rat.cast_mul,
            ratInvForm_cast, rhs, G] at hcast
          change TauCeti.invForm (rootToRational H (f i)).1 (rootToRational H β).1 = _
          rw [← hcast]
          have hcoe : ((∑ j : I, c j • rootToRational H (f j) : rootRationalSpan H) : Module.Dual F H) =
              ∑ j : I, (c j : F) • ((f j).1 : Module.Dual F H) := by
            rw [Submodule.coe_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Submodule.coe_smul, rat_smul_dual_eq_cast_smul]; rfl
          rw [hcoe, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        have hu : u ∈ Submodule.span F (Set.range (fun i : I => ((f i).1 : Module.Dual F H))) := by
          have : Set.range (fun i : I => ((f i).1 : Module.Dual F H)) = I := by
            ext x; simp only [Set.mem_range, hf]; exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
          rw [this, hIspan]; trivial
        induction hu using Submodule.span_induction with
        | mem _ hm => rcases hm with ⟨i, rfl⟩; exact hperp i
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [map_add, LinearMap.add_apply, h1, h2, add_zero]
        | smul a _ _ h1 => rw [map_smul, LinearMap.smul_apply, h1, smul_zero]
      exact sub_eq_zero.mp hdiff
    rw [hβ_eq]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  -- Hence `i ↦ rootToRational H (f i)` is a `ℚ`-basis of `rootRationalSpan H`!
  have hQspan : Submodule.span ℚ (Set.range (fun i : I => rootToRational H (f i))) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨u, hu⟩ htop; clear htop
    induction hu using Submodule.span_induction with
    | mem x hx => rcases hx with ⟨β, rfl⟩; exact hroot_mem_span β
    | zero => exact Submodule.zero_mem _
    | add x y hx hy ihx ihy => exact Submodule.add_mem _ ihx ihy
    | smul c x hx ihx => exact Submodule.smul_mem _ c ihx
  have hQli : LinearIndependent ℚ (fun i : I => rootToRational H (f i)) := by
    intro l1 l2 hl
    have hl0 : Finsupp.linearCombination ℚ (fun i : I => rootToRational H (f i)) (l1 - l2) = 0 := by
      rw [map_sub, hl, sub_self]
    refine sub_eq_zero.mp ?_
    rw [Finsupp.linearCombination_apply] at hl0
    have hgF : ∑ j ∈ (l1 - l2).support, ((l1 - l2) j : F) • ((f j).1 : Module.Dual F H) = 0 := by
      have h1 := congrArg Subtype.val hl0
      rw [Finsupp.sum, Submodule.coe_sum, ZeroMemClass.coe_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, rat_smul_dual_eq_cast_smul]; rfl
    have hliF : LinearIndependent F (fun j : I => ((f j).1 : Module.Dual F H)) := by
      simpa [hf] using hIli
    ext i
    by_cases hi : i ∈ (l1 - l2).support
    · exact Rat.cast_injective (α := F) (by
        rw [Finsupp.zero_apply, Rat.cast_zero]
        exact linearIndependent_iff'.mp hliF (l1 - l2).support (fun j => ((l1 - l2) j : F)) hgF i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  let bQ : Module.Basis I ℚ (rootRationalSpan H) := Module.Basis.mk hQli (by rw [hQspan])
  have hdim_eq : Module.finrank ℚ (rootRationalSpan H) = Module.finrank F (Module.Dual F H) := by
    rw [Module.finrank_eq_card_basis bQ, Module.finrank_eq_card_basis bF]
  let eFin : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have hliF_I : LinearIndependent F (fun i : I => ((f i).1 : Module.Dual F H)) := by
    simpa [hf] using hIli
  refine ⟨Fin (Fintype.card I), inferInstance, inferInstance, fun k => f (eFin.symm k),
    hdim_eq, ⟨bQ.reindex eFin⟩, hliF_I.comp eFin.symm eFin.symm.injective, ?_⟩
  have hrange : Set.range (fun k : Fin (Fintype.card I) => ((f (eFin.symm k)).1 : Module.Dual F H)) = I := by
    ext x
    simp only [Set.mem_range, hf]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ (eFin.symm k).2,
      fun hx => ⟨eFin ⟨x, hx⟩, by simp⟩⟩
  rw [hrange, hIspan]

/-- Each root `α ∈ H.root` defines a `ℚ`-linear functional `u ↦ (α, u)` on `E_ℚ`, extended
`ℝ`-linearly to `E = ℝ ⊗_ℚ E_ℚ`. -/
noncomputable def rootRealCoord (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) : rootRealSpace H →ₗ[ℝ] ℝ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun r =>
        { toFun := fun u => r * ((ratInvForm H (rootToRational H α) u : ℚ) : ℝ)
          map_add' := fun u1 u2 => by rw [map_add, Rat.cast_add, mul_add]
          map_smul' := fun q u => by
            change r * ((ratInvForm H (rootToRational H α) (q • u) : ℚ) : ℝ) =
              (q : ℝ) * (r * ((ratInvForm H (rootToRational H α) u : ℚ) : ℝ))
            rw [map_smul, smul_eq_mul, Rat.cast_mul]; ring }
      map_add' := fun r1 r2 => by ext u; simp [add_mul]
      map_smul' := fun c r => by ext u; simp [mul_assoc] }

@[simp]
theorem rootRealCoord_tmul (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) (r : ℝ) (u : rootRationalSpan H) :
    rootRealCoord H α (r ⊗ₜ[ℚ] u) = r * ((ratInvForm H (rootToRational H α) u : ℚ) : ℝ) := rfl

/-- **Humphreys §8.5 (p. 40):** The canonical Euclidean inner product `(·, ·)` on
`E = ℝ ⊗_ℚ E_ℚ`, defined as `∑_{α ∈ Φ} rootRealCoord α x * rootRealCoord α y` (extending
`ratInvForm H` bilinearly from `E_ℚ` to `E`). -/
noncomputable def realInvForm (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    LinearMap.BilinForm ℝ (rootRealSpace H) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ α : H.root, rootRealCoord H α x * rootRealCoord H α y)
    (fun x1 x2 y => by simp [map_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [map_smul, mul_assoc, Finset.mul_sum])
    (fun x y1 y2 => by simp [map_add, mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [map_smul, mul_left_comm, Finset.mul_sum])

/-- Embedding `α ↦ 1 ⊗ₜ α` of the roots `Φ = H.root` into the real Euclidean space `E = ℝ ⊗_ℚ E_ℚ`. -/
noncomputable def rootToReal (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (α : H.root) : rootRealSpace H :=
  (1 : ℝ) ⊗ₜ[ℚ] rootToRational H α

theorem realInvForm_tmul (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L]
    (r s : ℝ) (u v : rootRationalSpan H) :
    realInvForm H (r ⊗ₜ[ℚ] u) (s ⊗ₜ[ℚ] v) = (r * s) * ((ratInvForm H u v : ℚ) : ℝ) := by
  simp only [realInvForm]
  rw [(ratInvForm_properties H).2.1 u v, Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  change rootRealCoord H α (r ⊗ₜ[ℚ] u) * rootRealCoord H α (s ⊗ₜ[ℚ] v) = _
  rw [rootRealCoord_tmul, rootRealCoord_tmul, Rat.cast_mul]; ring

/-- **Humphreys §8.5 (p. 40):** `realInvForm` is symmetric and **positive definite** on
`E = ℝ ⊗_ℚ E_ℚ`, making `E` a real Euclidean space of dimension `dim_ℝ E = dim_F H* = dim_F H`. -/
theorem realInvForm_euclidean (H : LieSubalgebra F L)
    [LieAlgebra.IsKilling F L] [H.IsCartanSubalgebra] [LieModule.IsTriangularizable F H L] :
    LinearMap.IsSymm (realInvForm H) ∧
    (∀ x : rootRealSpace H, 0 ≤ realInvForm H x x) ∧
    (∀ x : rootRealSpace H, x ≠ 0 → 0 < realInvForm H x x) ∧
    Module.finrank ℝ (rootRealSpace H) = Module.finrank F (Module.Dual F H) := by
  obtain ⟨ι, _, _, f, hdimQ, ⟨bQ⟩, -, -⟩ := exists_rootRationalBasis H
  let bR : Module.Basis ι ℝ (rootRealSpace H) := bQ.baseChange ℝ
  have hsym : LinearMap.IsSymm (realInvForm H) := ⟨fun x y => by
    simp only [realInvForm]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  have hnn : ∀ x : rootRealSpace H, 0 ≤ realInvForm H x x := fun x =>
    Finset.sum_nonneg fun α _ => mul_self_nonneg _
  have hpos : ∀ x : rootRealSpace H, x ≠ 0 → 0 < realInvForm H x x := by
    intro x hx0
    refine lt_of_le_of_ne (hnn x) fun h0 => hx0 ?_
    have hall : ∀ α : H.root, rootRealCoord H α x = 0 := fun α => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun β _ => mul_self_nonneg _).mp h0.symm α (Finset.mem_univ α)
      exact mul_self_eq_zero.mp hterm
    -- Hence `realInvForm H y x = 0` for ALL `y : rootRealSpace H`!
    have hperp : ∀ y : rootRealSpace H, realInvForm H y x = 0 := fun y =>
      Finset.sum_eq_zero fun α _ => by rw [hall α, mul_zero]
    -- Gram matrix `G_{ji} = ratInvForm H (bQ j) (bQ i)` is nonsingular over `ℚ`, hence over `ℝ`!
    let G : Matrix ι ι ℚ := Matrix.of fun j i => ratInvForm H (bQ j) (bQ i)
    have hGdetQ : G.det ≠ 0 := by
      intro hdet0
      obtain ⟨v, hv0, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      let w : rootRationalSpan H := ∑ i : ι, v i • bQ i
      have hw0 : w ≠ 0 := by
        intro h0
        apply hv0; funext j
        have hj := congrArg (bQ.coord j) h0
        rw [map_sum, map_zero, Finset.sum_eq_single j] at hj
        · simpa [Module.Basis.coord_apply, Module.Basis.repr_self] using hj
        · intro i _ hij; simp [Module.Basis.coord_apply, Module.Basis.repr_self, hij]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      have hww : ratInvForm H w w = 0 := by
        have h1 : ∀ j : ι, ratInvForm H (bQ j) w = 0 := fun j => by
          have hj := congrFun hGv j
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, G] at hj
          simpa [w, map_sum, map_smul, smul_eq_mul, mul_comm] using hj
        have hlin : ∀ u : rootRationalSpan H,
            ratInvForm H (∑ j : ι, v j • bQ j) u = ∑ j : ι, v j * ratInvForm H (bQ j) u := fun u => by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
        calc ratInvForm H w w = ratInvForm H (∑ j : ι, v j • bQ j) w := rfl
          _ = ∑ j : ι, v j * ratInvForm H (bQ j) w := hlin w
          _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h1 j, mul_zero]
      exact ((ratInvForm_properties H).2.2.2.1 w hw0).ne' hww
    have hGdetR : (G.map (Rat.castHom ℝ)).det ≠ 0 := by
      change ((Rat.castHom ℝ).mapMatrix G).det ≠ 0
      rw [← RingHom.map_det]
      exact Rat.cast_ne_zero.mpr hGdetQ
    let c : ι → ℝ := fun i => bR.repr x i
    have hGc : Matrix.mulVec (G.map (Rat.castHom ℝ)) c = 0 := by
      funext j
      have h0j := hperp (bR j)
      conv_lhs at h0j => rw [← bR.sum_repr x]
      rw [map_sum] at h0j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Rat.coe_castHom,
        Pi.zero_apply, G, c]
      rw [← h0j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm, Module.Basis.baseChange_apply,
        Module.Basis.baseChange_apply, realInvForm_tmul, one_mul, one_mul]
    have hc0 : c = 0 := by
      have hinv := congrArg (Matrix.mulVec (G.map (Rat.castHom ℝ))⁻¹) hGc
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hGdetR),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hinv
      exact hinv
    rw [← bR.sum_repr x]
    exact Finset.sum_eq_zero fun i _ => by
      have : bR.repr x i = 0 := congrFun hc0 i
      rw [this, zero_smul]
  have hdimR : Module.finrank ℝ (rootRealSpace H) = Module.finrank F (Module.Dual F H) := by
    rw [Module.finrank_eq_card_basis bR, ← Module.finrank_eq_card_basis bQ, hdimQ]
  exact ⟨hsym, hnn, hpos, hdimR⟩

/-- **Theorem 8.5(a)–(d)** (Humphreys §8.5, p. 40): Let `L` be a finite-dimensional semisimple
Lie algebra (`CharZero F`, `IsAlgClosed F`), `H` a maximal toral subalgebra, `Φ = H.root`, and
`E = ℝ ⊗_ℚ E_ℚ` the real Euclidean space with inner product `(·, ·) = realInvForm H`. Then:
- **(a)** `Φ` spans `E`, and `0 ∉ Φ`;
- **(b)** If `α ∈ Φ`, then `-α ∈ Φ`, and no other real scalar multiple of `α` lies in `Φ`;
- **(c)** If `α, β ∈ Φ`, then `β - (2 (β, α) / (α, α)) • α ∈ Φ`;
- **(d)** If `α, β ∈ Φ`, then `2 (β, α) / (α, α) ∈ ℤ`. -/
theorem theorem_8_5 [IsAlgClosed F] [LieAlgebra.HasTrivialRadical F L]
    (H : LieSubalgebra F L) (hH : IsMaximalToral H) :
    have : LieAlgebra.IsKilling F L := inferInstance
    have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
    have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
    let ΦE : Set (rootRealSpace H) := Set.range (rootToReal H)
    -- (a) `Φ` spans `E` and `0 ∉ Φ`
    (Submodule.span ℝ ΦE = ⊤ ∧ (0 : rootRealSpace H) ∉ ΦE) ∧
    -- (b) `α ∈ Φ ⟹ -α ∈ Φ`, and the only real multiples of `α` in `Φ` are `±α`
    (∀ α : H.root, -rootToReal H α ∈ ΦE ∧
      ∀ (c : ℝ), c • rootToReal H α ∈ ΦE → c = 1 ∨ c = -1) ∧
    -- (c) `α, β ∈ Φ ⟹ β - (2 (β, α) / (α, α)) • α ∈ Φ`
    (∀ α β : H.root,
      rootToReal H β -
        (2 * realInvForm H (rootToReal H β) (rootToReal H α) /
          realInvForm H (rootToReal H α) (rootToReal H α)) • rootToReal H α ∈ ΦE) ∧
    -- (d) `α, β ∈ Φ ⟹ 2 (β, α) / (α, α) ∈ ℤ`
    (∀ α β : H.root, ∃ n : ℤ,
      2 * realInvForm H (rootToReal H β) (rootToReal H α) /
        realInvForm H (rootToReal H α) (rootToReal H α) = (n : ℝ)) := by
  have : LieAlgebra.IsKilling F L := inferInstance
  have : H.IsCartanSubalgebra := isCartanSubalgebra_of_isMaximalToral H hH
  have : LieModule.IsTriangularizable F H L := isTriangularizable_of_isToral H hH.1
  intro ΦE
  -- Key bridge identity: `2 * (β, α)_ℝ / (α, α)_ℝ = (chainBotCoeff α β - chainTopCoeff α β : ℤ)`!
  have hcartan : ∀ α β : H.root,
      2 * realInvForm H (rootToReal H β) (rootToReal H α) /
        realInvForm H (rootToReal H α) (rootToReal H α) =
        ((LieModule.chainBotCoeff α.1 β.1 - LieModule.chainTopCoeff α.1 β.1 : ℤ) : ℝ) := by
    intro α β
    have hα_pos : 0 < ratInvForm H (rootToRational H α) (rootToRational H α) :=
      (ratInvForm_properties H).2.2.2.1 (rootToRational H α) (fun h0 =>
        (H.isNonZero_coe_root α) (LieModule.Weight.coe_toLinear_eq_zero_iff.mp (congrArg Subtype.val h0)))
    have hrat : 2 * ratInvForm H (rootToRational H β) (rootToRational H α) =
        ((LieModule.chainBotCoeff α.1 β.1 - LieModule.chainTopCoeff α.1 β.1 : ℤ) : ℚ) *
          ratInvForm H (rootToRational H α) (rootToRational H α) := by
      apply Rat.cast_injective (α := F)
      push_cast
      rw [ratInvForm_cast, ratInvForm_cast]
      have hnorm := TauCeti.invForm_coroot_weight (H := H) (β.1 : Module.Dual F H) α.1
      have hint := LieAlgebra.IsKilling.apply_coroot_eq_cast (H := H) α.1 β.1
      rw [show (β.1 : Module.Dual F H) (LieAlgebra.IsKilling.coroot α.1) =
        (LieModule.chainBotCoeff α.1 β.1 - LieModule.chainTopCoeff α.1 β.1 : ℤ) from hint] at hnorm
      push_cast at hnorm
      exact hnorm.symm
    have hreal := congrArg (fun q : ℚ => (q : ℝ)) hrat
    push_cast at hreal
    simp only [rootToReal, realInvForm_tmul, one_mul]
    have hne : ((ratInvForm H (rootToRational H α) (rootToRational H α) : ℚ) : ℝ) ≠ 0 :=
      Rat.cast_ne_zero.mpr hα_pos.ne'
    rw [div_eq_iff hne]
    push_cast
    exact hreal
  -- Helper: `rootToReal H α ≠ 0` (since `(α, α)_ℝ > 0`!)
  have hroot_ne0 : ∀ α : H.root, rootToReal H α ≠ 0 := fun α h0 => by
    have hα_pos : 0 < ratInvForm H (rootToRational H α) (rootToRational H α) :=
      (ratInvForm_properties H).2.2.2.1 (rootToRational H α) (fun h =>
        (H.isNonZero_coe_root α) (LieModule.Weight.coe_toLinear_eq_zero_iff.mp (congrArg Subtype.val h)))
    have hpos : (0 : ℝ) < realInvForm H (rootToReal H α) (rootToReal H α) := by
      simp only [rootToReal, realInvForm_tmul, one_mul]
      exact_mod_cast hα_pos
    rw [h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  refine ⟨⟨?_, ?_⟩, fun α => ⟨?_, fun c hc => ?_⟩, fun α β => ?_, fun α β => ⟨_, hcartan α β⟩⟩
  · -- (a1) `ΦE` spans `E`
    rw [eq_top_iff]; intro x hxtop; clear hxtop
    induction x using TensorProduct.inductionOn with
    | tmul r u =>
      have hu : u ∈ Submodule.span ℚ (Set.range (rootToRational H)) := by
        rcases u with ⟨v, hv⟩
        induction hv using Submodule.span_induction with
        | mem _ hm => rcases hm with ⟨α, rfl⟩; exact Submodule.subset_span ⟨α, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
        | smul q _ _ ih => exact Submodule.smul_mem _ q ih
      induction hu using Submodule.span_induction with
      | mem _ hm =>
        rcases hm with ⟨α, rfl⟩
        have heq : r ⊗ₜ[ℚ] rootToRational H α = r • rootToReal H α := by
          simp [rootToReal, TensorProduct.smul_tmul']
        rw [heq]
        exact Submodule.smul_mem _ r (Submodule.subset_span ⟨α, rfl⟩)
      | zero => simp
      | add u1 u2 _ _ ih1 ih2 => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ ih1 ih2
      | smul q u1 _ ih =>
        have heq : r ⊗ₜ[ℚ] (q • u1) = (q : ℝ) • (r ⊗ₜ[ℚ] u1) := by
          rw [← TensorProduct.smul_tmul, Rat.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul']
        rw [heq]; exact Submodule.smul_mem _ _ ih
    | add x1 x2 ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  · -- (a2) `0 ∉ ΦE`
    rintro ⟨α, hα⟩; exact hroot_ne0 α hα
  · -- (b1) `-rootToReal H α ∈ ΦE`
    refine ⟨-α, eq_neg_iff_add_eq_zero.mpr ?_⟩
    change (1 : ℝ) ⊗ₜ[ℚ] rootToRational H (-α) + (1 : ℝ) ⊗ₜ[ℚ] rootToRational H α = 0
    rw [← TensorProduct.tmul_add]
    have h0 : rootToRational H (-α) + rootToRational H α = 0 := by
      apply Subtype.ext; ext h; change (-α.1 h) + α.1 h = 0; ring
    rw [h0, TensorProduct.tmul_zero]
  · -- (b2) `c • rootToReal H α = rootToReal H β ⟹ c = 1 ∨ c = -1`
    rcases hc with ⟨β, hβ⟩
    -- Pair both sides against `rootToReal H α` under `realInvForm` to deduce `2c = n ∈ ℤ` (in fact `c ∈ ℚ`)!
    have hα_pos : 0 < realInvForm H (rootToReal H α) (rootToReal H α) :=
      (realInvForm_euclidean H).2.2.1 _ (hroot_ne0 α)
    have hpair : realInvForm H (rootToReal H β) (rootToReal H α) =
        c * realInvForm H (rootToReal H α) (rootToReal H α) := by
      rw [hβ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have h2c : 2 * c = ((LieModule.chainBotCoeff α.1 β.1 - LieModule.chainTopCoeff α.1 β.1 : ℤ) : ℝ) := by
      have hc' := hcartan α β
      rw [hpair, ← mul_assoc, mul_div_cancel_right₀ _ hα_pos.ne'] at hc'
      exact hc'
    -- So `c = (q : ℝ)` for a rational `q = n / 2`!
    let q : ℚ := ((LieModule.chainBotCoeff α.1 β.1 - LieModule.chainTopCoeff α.1 β.1 : ℤ) : ℚ) / 2
    have hcq : c = (q : ℝ) := by
      simp only [q, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
      linarith
    -- Then `1 ⊗ₜ (rootToRational β + (-q) • rootToRational α) = 0`, so `β = (q : F) • α` in `Dual F H`!
    let d : rootRationalSpan H := rootToRational H β + (-q) • rootToRational H α
    have hdiff0 : (1 : ℝ) ⊗ₜ[ℚ] d = 0 := by
      change (1 : ℝ) ⊗ₜ[ℚ] (rootToRational H β + (-q) • rootToRational H α) = 0
      rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, Rat.smul_def,
        ← smul_eq_mul, ← TensorProduct.smul_tmul', Rat.cast_neg]
      change rootToReal H β + (-(q : ℝ)) • rootToReal H α = 0
      rw [← hcq, hβ, ← add_smul, add_neg_cancel, zero_smul]
    have hQ0 : d = 0 := by
      by_contra hne
      have hposQ : 0 < ratInvForm H d d := (ratInvForm_properties H).2.2.2.1 d hne
      have h0 : realInvForm H ((1 : ℝ) ⊗ₜ[ℚ] d) ((1 : ℝ) ⊗ₜ[ℚ] d) = 0 := by
        rw [hdiff0, map_zero]
      rw [realInvForm_tmul, one_mul, one_mul] at h0
      exact hposQ.ne' (Rat.cast_injective (α := ℝ) (by simpa using h0))
    have hβF : (β.1 : H → F) = (q : F) • (α.1 : H → F) := by
      have hval := congrArg Subtype.val hQ0
      simp only [d, Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero,
        rat_smul_dual_eq_cast_smul] at hval
      ext h
      have hh := congrArg (fun f : Module.Dual F H => f h) hval
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        Rat.cast_neg, Pi.smul_apply, rootToRational, LieModule.Weight.toLinear_apply] at hh ⊢
      linear_combination hh
    rcases (proposition_8_4 H hH).2.1 α.1 β.1 (H.isNonZero_coe_root α) (H.isNonZero_coe_root β)
        (q : F) hβF with h1 | h1
    · left
      have hq1 : q = 1 := Rat.cast_injective (α := F) (by simpa using h1)
      rw [hcq, hq1, Rat.cast_one]
    · right
      have hq1 : q = -1 := Rat.cast_injective (α := F) (by simpa using h1)
      rw [hcq, hq1, Rat.cast_neg, Rat.cast_one]
  · -- (c) `β - (2 (β, α) / (α, α)) • α ∈ ΦE`
    let n : ℤ := LieModule.chainBotCoeff α.1 β.1 - LieModule.chainTopCoeff α.1 β.1
    have href_mem : LieAlgebra.IsKilling.reflectRoot α.1 β.1 ∈ H.root :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        LieAlgebra.IsKilling.reflectRoot_isNonZero α.1 β.1 (H.isNonZero_coe_root β)⟩
    refine ⟨⟨LieAlgebra.IsKilling.reflectRoot α.1 β.1, href_mem⟩, ?_⟩
    rw [hcartan α β]
    change (1 : ℝ) ⊗ₜ[ℚ] rootToRational H ⟨LieAlgebra.IsKilling.reflectRoot α.1 β.1, href_mem⟩ =
      (1 : ℝ) ⊗ₜ[ℚ] rootToRational H β - (n : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] rootToRational H α)
    rw [sub_eq_add_neg]
    have hsm : -((n : ℝ) • ((1 : ℝ) ⊗ₜ[ℚ] rootToRational H α)) =
        (1 : ℝ) ⊗ₜ[ℚ] ((-(n : ℚ)) • rootToRational H α) := by
      refine (eq_neg_iff_add_eq_zero.mpr ?_).symm
      rw [← TensorProduct.smul_tmul, Rat.smul_def, ← smul_eq_mul, ← TensorProduct.smul_tmul',
        Rat.cast_neg, Rat.cast_intCast, ← add_smul, neg_add_cancel, zero_smul]
    rw [hsm, ← TensorProduct.tmul_add]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_add, Submodule.coe_smul, rat_smul_dual_eq_cast_smul]
    ext h
    change (β.1 h - β.1 (LieAlgebra.IsKilling.coroot α.1) * α.1 h) =
      β.1 h + ((-(n : ℚ) : ℚ) : F) * α.1 h
    rw [LieAlgebra.IsKilling.apply_coroot_eq_cast α.1 β.1]
    simp only [n]; push_cast; ring

end Sec8_5

end HumphreysCh2
