import Mathlib
import TauCeti.NumberTheory.NumberField.Units.Torsion
import Marcus.Ch7.CyclotomicUnits
import Marcus.Hard.AbelianZeta.RelativeClassNumber

/-!
# Marcus, Chapter 7: the index of the cyclotomic units `[U(ℚ(ζ_p)⁺) : C_p] = h⁺` (X50, part (iii))

For an odd prime `p`, let `K = ℚ(ζ_p)` and `K⁺ = ℚ(ζ_p)⁺`, and let `C_p` be Marcus's group of real
cyclotomic units (`Marcus.Aux.ch7.realCyclotomicUnits p hodd`).

* `Marcus.Aux.hard_x50.dedekind_det_even`: the Dedekind group determinant on
  `G = (ℤ/p)ˣ / {±1}`, proved by diagonalizing the `(|G|-1) × (|G|-1)` matrix
  `N_{b,a} = f(b a⁻¹) - f(b)` against the character matrix `V_{b,χ} = χ(b)` (`N * V = V * D`).
* `Marcus.Aux.hard_x50.dedekind_det_logSinG_eq`: the Dedekind determinant of
  `log |1 - e^{2πig/p}|` equals `reg(K⁺) · h(K⁺)` via `T46.a` and `acnf_maximalReal_prime`.
* `Marcus.X50.cyclotomicUnitIndex`: `[U(K⁺) : C_p] = h(K⁺)` (Exercises 7.36–7.49) and `C_p` has
  finite index (full rank) in `U(K⁺)`.
-/

open Complex Finset NumberField NumberField.InfinitePlace NumberField.Units
open scoped Real ComplexConjugate Classical Marcus.Aux.hard_zeta

namespace Marcus

namespace Aux.hard_x50

section CyclotomicUnitIndex

variable (p : ℕ) [hp : Fact p.Prime]

/-- Local instance for `CyclotomicField p ℚ`. -/
local instance isCyclotomicExtension_rat_x50 :
    IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
  CyclotomicField.isCyclotomicExtension p ℚ

/-- The Galois group `G = (ℤ/p)ˣ / {±1}` of `ℚ(ζ_p)⁺ / ℚ`. -/
abbrev RealGal (p : ℕ) := (ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)

variable {p}

/-- The subgroup `{±1}` of `(ℤ/p)ˣ` has order `2` for an odd prime `p`. -/
theorem card_zpowers_neg_one (hodd : p ≠ 2) :
    Nat.card (Subgroup.zpowers (-1 : (ZMod p)ˣ)) = 2 := by
  have : Fact (2 < p) := ⟨two_lt_of_ne_two hodd⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_zpowers, orderOf_eq_prime (p := 2) (by simp) (by
    intro h
    exact ZMod.neg_one_ne_one (n := p) (congrArg Units.val h))]

/-- `|(ℤ/p)ˣ / {±1}| = (p - 1) / 2`. -/
theorem card_realGal (hodd : p ≠ 2) : Fintype.card (RealGal p) = (p - 1) / 2 := by
  have hL := Subgroup.card_mul_index (Subgroup.zpowers (-1 : (ZMod p)ˣ))
  rw [card_zpowers_neg_one hodd, Subgroup.index_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hL
  change 2 * Fintype.card (RealGal p) = p - 1 at hL
  omega

/-- `|{g : G // g ≠ 1}| = (p - 3) / 2`. -/
theorem card_realGal_ne_one (hodd : p ≠ 2) :
    Fintype.card {g : RealGal p // g ≠ 1} = (p - 3) / 2 := by
  rw [Fintype.card_subtype_compl, show Fintype.card {x : RealGal p // x = 1} = 1 from
    Fintype.card_unique, card_realGal hodd]
  have h2 := two_lt_of_ne_two hodd
  omega

/-- Even Dirichlet characters modulo `p`. -/
abbrev EvenChar (p : ℕ) := {χ : DirichletCharacter ℂ p // χ.Even}

theorem card_evenChar_ne_one (hodd : p ≠ 2) :
    Fintype.card {χ : EvenChar p // χ.1 ≠ 1} = (p - 3) / 2 := by
  have h1 : (1 : DirichletCharacter ℂ p) ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even) :=
    mem_filter.mpr ⟨mem_univ _, MulChar.one_apply isUnit_one.neg⟩
  have hcard : Fintype.card {χ : EvenChar p // χ.1 ≠ 1} =
      ((univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).erase 1).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun χ ↦ ⟨χ.1.1, mem_erase.mpr ⟨χ.2, mem_filter.mpr ⟨mem_univ _, χ.1.2⟩⟩⟩
        invFun := fun χ ↦ ⟨⟨χ.1, (mem_filter.mp (mem_of_mem_erase χ.2)).2⟩, ne_of_mem_erase χ.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, card_erase_of_mem h1, card_even_chars hodd]
  have h2 := two_lt_of_ne_two hodd
  omega

/-- Descent of an even Dirichlet character modulo `p` to a character of `G = (ℤ/p)ˣ / {±1}`. -/
noncomputable def evenCharToG (χ : EvenChar p) : RealGal p →* ℂ :=
  QuotientGroup.lift (Subgroup.zpowers (-1 : (ZMod p)ˣ))
    ((Units.coeHom ℂ).comp χ.1.toUnitHom) (by
      intro u hu
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Units.coeHom_apply, map_zpow,
        Units.val_zpow_eq_zpow_val, MulChar.coe_toUnitHom, Units.val_neg, Units.val_one, χ.2,
        one_zpow])

@[simp]
theorem evenCharToG_mk (χ : EvenChar p) (u : (ZMod p)ˣ) :
    evenCharToG χ (QuotientGroup.mk u) = χ.1 u := rfl

theorem evenCharToG_inv_eq_conj (χ : EvenChar p) (g : RealGal p) :
    (evenCharToG χ g)⁻¹ = conj (evenCharToG χ g) := by
  induction g using QuotientGroup.induction_on with
  | H u =>
    rw [evenCharToG_mk, ← MulChar.inv_apply_eq_inv', starRingEnd_apply, MulChar.star_apply']

theorem evenCharToG_map_inv (χ : EvenChar p) (g : RealGal p) :
    evenCharToG χ g⁻¹ = conj (evenCharToG χ g) := by
  rw [map_inv, evenCharToG_inv_eq_conj]

/-- A sum over `(ZMod p)ˣ` equals the sum over `ZMod p` when the summand vanishes at `0`. -/
theorem sum_units_eq_sum_zmod {M : Type*} [AddCommMonoid M] (g : ZMod p → M) (hg : g 0 = 0) :
    ∑ u : (ZMod p)ˣ, g (u : ZMod p) = ∑ a : ZMod p, g a := by
  have h0 : ∑ a : ZMod p, g a = ∑ a ∈ univ.erase (0 : ZMod p), g a := by
    rw [← add_sum_erase univ g (mem_univ 0), hg, zero_add]
  rw [h0]
  refine Finset.sum_nbij (fun u : (ZMod p)ˣ ↦ (u : ZMod p)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro u _; exact mem_erase.mpr ⟨u.ne_zero, mem_univ _⟩
  · intro u₁ _ u₂ _ h; exact Units.ext h
  · intro a ha
    have ha0 : a ≠ 0 := ne_of_mem_erase ha
    exact ⟨Units.mk0 a ha0, mem_univ _, rfl⟩

/-- Elements of `Subgroup.zpowers (-1 : (ZMod p)ˣ)` are `1` or `-1`. -/
theorem mem_zpowers_neg_one_iff (u : (ZMod p)ˣ) :
    u ∈ Subgroup.zpowers (-1 : (ZMod p)ˣ) ↔ u = 1 ∨ u = -1 := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, zpow_mul, show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp, one_zpow]
    · right; rw [zpow_add, zpow_mul, show (-1 : (ZMod p)ˣ) ^ (2 : ℤ) = 1 by simp, one_zpow,
        one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- Two units in `(ℤ/p)ˣ` have the same image in `G = (ℤ/p)ˣ / {±1}` iff they agree up to sign. -/
theorem quotientGroup_mk_eq_iff (u₁ u₂ : (ZMod p)ˣ) :
    (QuotientGroup.mk u₁ : RealGal p) = QuotientGroup.mk u₂ ↔ u₁ = u₂ ∨ u₁ = -u₂ := by
  rw [QuotientGroup.eq, mem_zpowers_neg_one_iff]
  constructor
  · rintro (h | h)
    · left; have := congrArg (u₁ * ·) h; simpa [mul_assoc] using this.symm
    · right; have := congrArg (u₁ * ·) h
      have h2 := congrArg (· * (-1 : (ZMod p)ˣ)) this
      have h3 : -u₂ = u₁ := by simpa [mul_assoc] using h2
      exact h3.symm
  · rintro (rfl | rfl)
    · left; simp
    · right; simp

/-- Doubling a sum over `G = (ℤ/p)ˣ / {±1}` gives the sum over `(ℤ/p)ˣ`. -/
theorem two_mul_sum_realGal (hodd : p ≠ 2) {M : Type*} [AddCommMonoid M]
    (h : RealGal p → M) :
    2 • (∑ g : RealGal p, h g) = ∑ u : (ZMod p)ˣ, h (QuotientGroup.mk u) := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (RealGal p)))
    (g := QuotientGroup.mk) (fun _ _ ↦ mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  induction g using QuotientGroup.induction_on with
  | H u₀ =>
    have hfib : univ.filter (fun u : (ZMod p)ˣ ↦ (QuotientGroup.mk u : RealGal p) =
        QuotientGroup.mk u₀) = {u₀, -u₀} := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        quotientGroup_mk_eq_iff]
    have hne : u₀ ≠ -u₀ := by
      intro heq
      have h' : (u₀ : ZMod p) + (u₀ : ZMod p) = 0 := by
        rw [← sub_neg_eq_add, sub_eq_zero]; exact congrArg Units.val heq
      have h20 : ((2 : ℕ) : ZMod p) * (u₀ : ZMod p) = 0 := by simpa [two_mul] using h'
      have h2' : ((2 : ℕ) : ZMod p) = 0 := by
        have hmul := congrArg (· * ((u₀⁻¹ : (ZMod p)ˣ) : ZMod p)) h20
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one, zero_mul] at hmul
        exact hmul
      rw [ZMod.natCast_eq_zero_iff] at h2'
      exact hodd (Nat.prime_two.eq_one_or_self_of_dvd p h2' |>.resolve_left hp.out.ne_one)
    rw [hfib, Finset.sum_pair hne]
    have hmk : (QuotientGroup.mk (-u₀) : RealGal p) = QuotientGroup.mk u₀ :=
      (quotientGroup_mk_eq_iff (-u₀) u₀).mpr (.inr rfl)
    rw [hmk, two_nsmul]

/-- Character sum over `G`: vanishes for every nontrivial even character `χ ≠ 1`. -/
theorem sum_evenCharToG_eq_zero (hodd : p ≠ 2) {χ : EvenChar p} (hχ : χ.1 ≠ 1) :
    ∑ g : RealGal p, evenCharToG χ g = 0 := by
  have h2 := two_mul_sum_realGal hodd (evenCharToG χ)
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h2
  have hu : ∑ u : (ZMod p)ˣ, evenCharToG χ (QuotientGroup.mk u) = 0 := by
    simp only [evenCharToG_mk]
    rw [sum_units_eq_sum_zmod _ (MulChar.map_zero _)]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  rw [hu] at h2
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Orthogonality of even characters on `G`. -/
theorem sum_evenCharToG_mul_conj (hodd : p ≠ 2) (χ ψ : EvenChar p) :
    ∑ g : RealGal p, evenCharToG χ g * conj (evenCharToG ψ g) =
      if χ = ψ then (Fintype.card (RealGal p) : ℂ) else 0 := by
  split_ifs with heq
  · subst heq
    have hterm : ∀ g : RealGal p, evenCharToG χ g * conj (evenCharToG χ g) = 1 := fun g ↦ by
      rw [← evenCharToG_inv_eq_conj, mul_inv_cancel₀]
      induction g using QuotientGroup.induction_on with
      | H u =>
        rw [evenCharToG_mk]
        exact (χ.1.toUnitHom u).ne_zero
    simp [hterm]
  · let η : EvenChar p := ⟨χ.1 * ψ.1⁻¹, by
      rw [DirichletCharacter.Even, MulChar.mul_apply, χ.2, MulChar.inv_apply_eq_inv', ψ.2,
        inv_one, mul_one]⟩
    have hηne1 : η.1 ≠ 1 := by
      intro h1
      apply heq
      apply Subtype.ext
      exact eq_of_mul_inv_eq_one h1
    have hterm : ∀ g : RealGal p, evenCharToG χ g * conj (evenCharToG ψ g) =
        evenCharToG η g := fun g ↦ by
      induction g using QuotientGroup.induction_on with
      | H u =>
        simp only [evenCharToG_mk, η, MulChar.mul_apply, starRingEnd_apply, MulChar.star_apply']
    simp_rw [hterm]
    exact sum_evenCharToG_eq_zero hodd hηne1

/-! ### Dedekind group determinant on `G = (ℤ/p)ˣ / {±1}` -/

/-- **Dedekind determinant on `G`**: for any `f : RealGal p → ℂ`, the `(|G|-1) × (|G|-1)` matrix
`M_{b, a} = f(b * a) - f(b)` (`a, b ∈ G \ {1}`) satisfies
`‖M.det‖ = ∏_{χ even, χ ≠ 1} ‖∑_{c ∈ G} conj (χ c) * f c‖`. -/
theorem dedekind_det_even (hodd : p ≠ 2) (f : RealGal p → ℂ) :
    ‖(Matrix.of fun b a : {g : RealGal p // g ≠ 1} ↦ f (b.1 * a.1) - f b.1).det‖ =
      ∏ χ : {χ : EvenChar p // χ.1 ≠ 1}, ‖∑ c : RealGal p, conj (evenCharToG χ.1 c) * f c‖ := by
  let eChar : {g : RealGal p // g ≠ 1} ≃ {χ : EvenChar p // χ.1 ≠ 1} :=
    Fintype.equivOfCardEq (by rw [card_realGal_ne_one hodd, card_evenChar_ne_one hodd])
  let N : Matrix {g : RealGal p // g ≠ 1} {g : RealGal p // g ≠ 1} ℂ :=
    Matrix.of fun b a ↦ f (b.1 * a.1⁻¹) - f b.1
  let V : Matrix {g : RealGal p // g ≠ 1} {g : RealGal p // g ≠ 1} ℂ :=
    Matrix.of fun b j ↦ evenCharToG (eChar j).1 b.1
  let lam : {g : RealGal p // g ≠ 1} → ℂ :=
    fun j ↦ ∑ c : RealGal p, conj (evenCharToG (eChar j).1 c) * f c
  let D : Matrix {g : RealGal p // g ≠ 1} {g : RealGal p // g ≠ 1} ℂ := Matrix.diagonal lam
  have hNV : N * V = V * D := by
    ext b j
    simp only [Matrix.mul_apply, N, V, D, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte, lam]
    have hsum_all : ∑ a : {g : RealGal p // g ≠ 1}, (f (b.1 * a.1⁻¹) - f b.1) *
        evenCharToG (eChar j).1 a.1 =
        ∑ a : RealGal p, (f (b.1 * a⁻¹) - f b.1) * evenCharToG (eChar j).1 a := by
      rw [← add_sum_erase univ (fun a : RealGal p ↦ (f (b.1 * a⁻¹) - f b.1) *
          evenCharToG (eChar j).1 a) (mem_univ 1)]
      simp only [inv_one, mul_one, sub_self, zero_mul, zero_add]
      refine Finset.sum_nbij (fun a : {g : RealGal p // g ≠ 1} ↦ a.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro a _; exact mem_erase.mpr ⟨a.2, mem_univ _⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro a ha; exact ⟨⟨a, ne_of_mem_erase ha⟩, mem_univ _, rfl⟩
    rw [hsum_all]
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_evenCharToG_eq_zero hodd (eChar j).2, mul_zero, sub_zero]
    have hbij : ∑ a : RealGal p, f (b.1 * a⁻¹) * evenCharToG (eChar j).1 a =
        ∑ c : RealGal p, f c * evenCharToG (eChar j).1 (b.1 * c⁻¹) := by
      have hinv2 : ∀ x : RealGal p, b.1 * (b.1 * x⁻¹)⁻¹ = x := fun x ↦ by
        rw [mul_inv_rev, inv_inv, mul_comm x, ← mul_assoc, mul_inv_cancel, one_mul]
      refine Finset.sum_nbij' (fun a ↦ b.1 * a⁻¹) (fun c ↦ b.1 * c⁻¹)
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (fun a _ ↦ hinv2 a) (fun c _ ↦ hinv2 c)
        fun a _ ↦ ?_
      rw [hinv2]
    rw [hbij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, evenCharToG_map_inv]
    ring
  have hVdet : V.det ≠ 0 := by
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨v, hv0, hVv⟩
    have hb_ne : ∀ b : RealGal p, b ≠ 1 → ∑ j, evenCharToG (eChar j).1 b * v j = 0 := fun b hb ↦ by
      have := congrFun hVv ⟨b, hb⟩
      simpa [Matrix.mulVec, dotProduct, V] using this
    have hb_one : ∑ j, evenCharToG (eChar j).1 1 * v j = 0 := by
      have htot : ∑ b : RealGal p, ∑ j, evenCharToG (eChar j).1 b * v j = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [← Finset.sum_mul, sum_evenCharToG_eq_zero hodd (eChar j).2, zero_mul]
      rw [← add_sum_erase univ _ (mem_univ (1 : RealGal p))] at htot
      have hrest : ∑ b ∈ univ.erase (1 : RealGal p), ∑ j, evenCharToG (eChar j).1 b * v j = 0 :=
        Finset.sum_eq_zero fun b hb ↦ hb_ne b (ne_of_mem_erase hb)
      rwa [hrest, add_zero] at htot
    have hall : ∀ b : RealGal p, ∑ j, evenCharToG (eChar j).1 b * v j = 0 := fun b ↦ by
      by_cases hb : b = 1
      · exact hb ▸ hb_one
      · exact hb_ne b hb
    apply hv0
    funext j₀
    have hproj : ∑ b : RealGal p, (∑ j, evenCharToG (eChar j).1 b * v j) *
        conj (evenCharToG (eChar j₀).1 b) = 0 := by
      simp [hall]
    simp_rw [Finset.sum_mul] at hproj
    rw [Finset.sum_comm] at hproj
    have hterm : ∀ j, ∑ b : RealGal p, evenCharToG (eChar j).1 b * v j *
        conj (evenCharToG (eChar j₀).1 b) =
        v j * (if (eChar j).1 = (eChar j₀).1 then (Fintype.card (RealGal p) : ℂ) else 0) := by
      intro j
      rw [← sum_evenCharToG_mul_conj hodd (eChar j).1 (eChar j₀).1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hterm] at hproj
    have heq_iff : ∀ j, ((eChar j).1 = (eChar j₀).1) ↔ j = j₀ := fun j ↦
      ⟨fun h ↦ eChar.injective (Subtype.ext h), fun h ↦ by subst h; rfl⟩
    simp_rw [heq_iff, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true] at hproj
    have hcard0 : (Fintype.card (RealGal p) : ℂ) ≠ 0 := by
      rw [card_realGal hodd, Nat.cast_ne_zero]
      have h2 := two_lt_of_ne_two hodd
      omega
    exact (mul_eq_zero.mp hproj).resolve_right hcard0
  have hNdet : N.det = ∏ j, lam j := by
    have h1 := congrArg Matrix.det hNV
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm N.det V.det] at h1
    exact mul_left_cancel₀ hVdet h1
  let σ : Equiv.Perm {g : RealGal p // g ≠ 1} :=
    { toFun := fun a ↦ ⟨a.1⁻¹, inv_ne_one.mpr a.2⟩
      invFun := fun a ↦ ⟨a.1⁻¹, inv_ne_one.mpr a.2⟩
      left_inv := fun a ↦ Subtype.ext (inv_inv a.1)
      right_inv := fun a ↦ Subtype.ext (inv_inv a.1) }
  have hMN : (Matrix.of fun b a : {g : RealGal p // g ≠ 1} ↦ f (b.1 * a.1) - f b.1) =
      N.submatrix id σ := by
    ext b a
    simp [N, σ]
  have hdet_eq : ‖(Matrix.of fun b a : {g : RealGal p // g ≠ 1} ↦ f (b.1 * a.1) - f b.1).det‖ =
      ‖N.det‖ := by
    rw [hMN, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose, norm_mul]
    have hsign : ‖(((Equiv.Perm.sign σ : ℤ) : ℂ))‖ = 1 := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]
    rw [hsign, one_mul]
  rw [hdet_eq, hNdet, norm_prod]
  exact Fintype.prod_equiv eChar (fun j ↦ ‖lam j‖)
    (fun χ ↦ ‖∑ c : RealGal p, conj (evenCharToG χ.1 c) * f c‖) (fun _ ↦ rfl)

/-! ### Relating the Dedekind determinant of `log |1 - ζ_p^a|` to `h(K⁺) · reg(K⁺)` -/

/-- `log |1 - e^{2πiu/p}|` on `(ℤ/p)ˣ`. -/
noncomputable def logSinUnit (u : (ZMod p)ˣ) : ℝ :=
  Real.log ‖1 - cexp (2 * π * I * ((u : ZMod p).val : ℂ) / p)‖

theorem cexp_neg_unit (u : (ZMod p)ˣ) :
    cexp (2 * π * I * (((-u : (ZMod p)ˣ) : ZMod p).val : ℂ) / p) =
      conj (cexp (2 * π * I * ((u : ZMod p).val : ℂ) / p)) := by
  have hu0 : (u : ZMod p).val ≠ 0 := by
    intro h
    exact u.ne_zero ((ZMod.val_eq_zero _).mp h)
  have hult : (u : ZMod p).val < p := ZMod.val_lt _
  have hneg : ((-u : (ZMod p)ˣ) : ZMod p).val = p - (u : ZMod p).val := by
    rw [Units.val_neg, ZMod.neg_val']
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hneg, Nat.cast_sub hult.le, ← Complex.exp_conj]
  have harg : 2 * π * I * ((p : ℂ) - ((u : ZMod p).val : ℂ)) / p =
      conj (2 * π * I * ((u : ZMod p).val : ℂ) / p) + ((1 : ℤ) : ℂ) * (2 * π * I) := by
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast,
      map_ofNat, Int.cast_one, one_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem logSinUnit_neg (u : (ZMod p)ˣ) : logSinUnit (-u) = logSinUnit u := by
  unfold logSinUnit
  rw [cexp_neg_unit, show (1 : ℂ) - conj (cexp (2 * π * I * ((u : ZMod p).val : ℂ) / p)) =
    conj (1 - cexp (2 * π * I * ((u : ZMod p).val : ℂ) / p)) by simp,
    Complex.norm_conj]

/-- `f(g) = log |1 - e^{2πig/p}|` descended to `G = (ℤ/p)ˣ / {±1}`. -/
noncomputable def logSinG (g : RealGal p) : ℝ :=
  Quotient.liftOn' g logSinUnit (by
    intro u₁ u₂ h
    have hq : (QuotientGroup.mk u₁ : RealGal p) = QuotientGroup.mk u₂ :=
      QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply).mp h)
    rcases (quotientGroup_mk_eq_iff u₁ u₂).mp hq with rfl | rfl
    · rfl
    · exact logSinUnit_neg u₂)

@[simp]
theorem logSinG_mk (u : (ZMod p)ˣ) : logSinG (QuotientGroup.mk u) = logSinUnit u := rfl

/-- Doubling the character sum over `G` recovers the `T46.a` sum over `1 ≤ x ≤ p - 1`. -/
theorem two_mul_sum_logSinG (hodd : p ≠ 2) (χ : EvenChar p) :
    2 * ∑ c : RealGal p, conj (evenCharToG χ c) * (logSinG c : ℂ) =
      ∑ x ∈ Icc 1 (p - 1), conj (χ.1 x) *
        (Real.log ‖1 - cexp (2 * π * I / p) ^ (-(x : ℤ))‖ : ℂ) := by
  have h2 := two_mul_sum_realGal hodd (fun c ↦ conj (evenCharToG χ c) * (logSinG c : ℂ))
  rw [nsmul_eq_mul, Nat.cast_ofNat] at h2
  rw [h2]
  simp only [evenCharToG_mk, logSinG_mk, logSinUnit]
  rw [sum_units_eq_sum_zmod (fun a : ZMod p ↦ conj (χ.1 a) *
      (Real.log ‖1 - cexp (2 * π * I * (a.val : ℂ) / p)‖ : ℂ))
      (by rw [MulChar.map_zero, map_zero, zero_mul])]
  rw [Aux.hard_zeta.sum_zmod_eq_sum_Icc _ (by rw [MulChar.map_zero, map_zero, zero_mul])]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.mem_Icc] at hx
  rw [ZMod.val_natCast_of_lt (by omega)]
  congr 2
  have hconj : cexp (2 * π * I / p) ^ (-(x : ℤ)) =
      conj (cexp (2 * π * I * (x : ℂ) / p)) := by
    rw [← Complex.exp_int_mul, ← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]
    push_cast
    ring
  rw [hconj, show (1 : ℂ) - conj (cexp (2 * π * I * (x : ℂ) / p)) =
    conj (1 - cexp (2 * π * I * (x : ℂ) / p)) by simp, Complex.norm_conj]

/-- **Core analytic identity**: the real Dedekind determinant of `logSinG` equals
`regulator K⁺ * classNumber K⁺`. -/
theorem abs_det_logSinG_eq (hodd : p ≠ 2) :
    |(Matrix.of fun b a : {g : RealGal p // g ≠ 1} ↦ logSinG (b.1 * a.1) - logSinG b.1).det| =
      regulator ↥(maximalRealSubfield (CyclotomicField p ℚ)) *
        classNumber ↥(maximalRealSubfield (CyclotomicField p ℚ)) := by
  have h1lt : 1 < p := hp.out.one_lt
  have h2 := two_lt_of_ne_two hodd
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  -- Step 1: norm of `T46.a` for each nontrivial even `χ`.
  have hLnorm : ∀ χ : {χ : EvenChar p // χ.1 ≠ 1},
      ‖χ.1.1.LFunction 1‖ =
        (2 / Real.sqrt p) * ‖∑ c : RealGal p, conj (evenCharToG χ.1 c) * (logSinG c : ℂ)‖ := by
    intro χ
    have hprim := isPrimitive_of_prime_ne_one χ.2
    have hT46 := (Marcus.T46.a h1lt χ.1.1 hprim χ.1.2).1
    rw [← Aux.hard_zeta.gaussSum_eq_sum_Icc χ.1.1 h1lt, ← two_mul_sum_logSinG hodd χ.1] at hT46
    have hτ := hprim.norm_gaussSum (ZMod.isPrimitive_stdAddChar p)
    have hnorm := congrArg norm hT46
    simp only [norm_mul, norm_neg, norm_div, hτ, Complex.norm_natCast, Complex.norm_ofNat] at hnorm
    rw [hnorm]
    have hsp0 : Real.sqrt p ≠ 0 := hsp_pos.ne'
    have hfrac : Real.sqrt p / (p : ℝ) = 1 / Real.sqrt p := by
      rw [div_eq_div_iff hp_pos.ne' hsp0, one_mul, Real.mul_self_sqrt hp_pos.le]
    rw [hfrac]
    ring
  -- Step 2: product over nontrivial even characters via `dedekind_det_even`.
  let MR : Matrix {g : RealGal p // g ≠ 1} {g : RealGal p // g ≠ 1} ℝ :=
    Matrix.of fun b a ↦ logSinG (b.1 * a.1) - logSinG b.1
  have hdet_cast : ‖(MR.map Complex.ofRealHom).det‖ = |MR.det| := by
    have hmap_det : (MR.map Complex.ofRealHom).det = Complex.ofRealHom MR.det := by
      simpa [RingHom.mapMatrix_apply] using (RingHom.map_det Complex.ofRealHom MR).symm
    rw [hmap_det, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  have hprod_eq : ∏ χ : {χ : EvenChar p // χ.1 ≠ 1}, ‖χ.1.1.LFunction 1‖ =
      (2 / Real.sqrt p) ^ ((p - 3) / 2) * |MR.det| := by
    rw [← hdet_cast]
    have hmap : MR.map Complex.ofRealHom =
        Matrix.of fun b a : {g : RealGal p // g ≠ 1} ↦ (logSinG (b.1 * a.1) : ℂ) - (logSinG b.1 : ℂ) := by
      ext b a; simp [MR]
    rw [hmap, dedekind_det_even hodd (fun c ↦ (logSinG c : ℂ))]
    simp_rw [hLnorm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_evenChar_ne_one hodd]
  -- Step 3: match with the norm of `acnf_maximalReal_prime`.
  have hacnf := acnf_maximalReal_prime p hodd (CyclotomicField p ℚ)
  have hnorm_acnf := congrArg norm hacnf
  rw [Complex.norm_real, Real.norm_eq_abs, norm_prod] at hnorm_acnf
  have hpos_lhs : 0 < (2 ^ ((p - 1) / 2) *
      regulator ↥(maximalRealSubfield (CyclotomicField p ℚ)) *
      classNumber ↥(maximalRealSubfield (CyclotomicField p ℚ))) /
      (2 * Real.sqrt ((p : ℝ) ^ ((p - 3) / 2))) := by
    refine div_pos ?_ ?_
    · exact mul_pos (mul_pos (pow_pos two_pos _) (regulator_pos _))
        (Nat.cast_pos.mpr (classNumber_pos _))
    · exact mul_pos two_pos (Real.sqrt_pos.mpr (pow_pos hp_pos _))
  rw [abs_of_pos hpos_lhs] at hnorm_acnf
  have hreindex : ∏ χ : {χ : EvenChar p // χ.1 ≠ 1}, ‖χ.1.1.LFunction 1‖ =
      ∏ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).erase 1, ‖χ.LFunction 1‖ := by
    refine Finset.prod_nbij (fun χ : {χ : EvenChar p // χ.1 ≠ 1} ↦ χ.1.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro χ _; exact mem_erase.mpr ⟨χ.2, mem_filter.mpr ⟨mem_univ _, χ.1.2⟩⟩
    · intro χ₁ _ χ₂ _ h; exact Subtype.ext (Subtype.ext h)
    · intro χ hχ
      exact ⟨⟨⟨χ, (mem_filter.mp (mem_of_mem_erase hχ)).2⟩, ne_of_mem_erase hχ⟩, mem_univ _, rfl⟩
  rw [← hreindex, hprod_eq] at hnorm_acnf
  have hsqrt_pow_nat : ∀ k : ℕ, Real.sqrt ((p : ℝ) ^ k) = (Real.sqrt p) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hp_pos.le _), ih, pow_succ]
  have hpow2 : (2 : ℝ) ^ ((p - 1) / 2) = 2 * (2 : ℝ) ^ ((p - 3) / 2) := by
    rw [← pow_succ']
    congr 1
    have := Nat.odd_iff.mp (odd_of_ne_two hodd)
    omega
  rw [hsqrt_pow_nat, hpow2, div_pow] at hnorm_acnf
  have hfac_ne : (2 : ℝ) ^ ((p - 3) / 2) / (Real.sqrt p) ^ ((p - 3) / 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ hsp_pos.ne')
  have hrewrite : (2 * (2 : ℝ) ^ ((p - 3) / 2) *
      regulator ↥(maximalRealSubfield (CyclotomicField p ℚ)) *
      classNumber ↥(maximalRealSubfield (CyclotomicField p ℚ))) /
      (2 * (Real.sqrt p) ^ ((p - 3) / 2)) =
      ((2 : ℝ) ^ ((p - 3) / 2) / (Real.sqrt p) ^ ((p - 3) / 2)) *
        (regulator ↥(maximalRealSubfield (CyclotomicField p ℚ)) *
          classNumber ↥(maximalRealSubfield (CyclotomicField p ℚ))) := by
    have hsp0 : (Real.sqrt p) ^ ((p - 3) / 2) ≠ 0 := pow_ne_zero _ hsp_pos.ne'
    field_simp
  rw [hrewrite] at hnorm_acnf
  exact (mul_left_cancel₀ hfac_ne hnorm_acnf).symm

/-! ### Matching `G` with the infinite places of `ℚ(ζ_p)⁺` and `xiUnit` with `regOfFamily` -/

/-- There exists a complex embedding of `ℚ(ζ_p)` sending `ζ_p` to `e^{2πi/p}`. -/
theorem exists_emb_zeta_eq_exp :
    ∃ φ : CyclotomicField p ℚ →+* ℂ, φ (Aux.ch7.zeta p) = cexp (2 * π * I / p) := by
  let ψ : CyclotomicField p ℚ →+* ℂ := Classical.arbitrary _
  have hζ := Aux.ch7.zeta_isPrimitiveRoot p
  have hψζ : IsPrimitiveRoot (ψ (Aux.ch7.zeta p)) p := hζ.map_of_injective ψ.injective
  have hexp : IsPrimitiveRoot (cexp (2 * π * I / p)) p := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  obtain ⟨k, hklt, hk⟩ := hψζ.eq_pow_of_pow_eq_one hexp.pow_eq_one
  have hkcop : k.Coprime p := (hψζ.pow_iff_coprime hp.out.pos k).mp (hk ▸ hexp)
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime k hkcop
  let σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ :=
    (IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm u
  refine ⟨ψ.comp (σ : CyclotomicField p ℚ →+* CyclotomicField p ℚ), ?_⟩
  simp only [RingHom.comp_apply, RingHom.coe_coe]
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p (CyclotomicField p ℚ) σ hζ.pow_eq_one,
    MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hklt, map_pow, hk]

/-- The canonical complex embedding `φ₀` sending `ζ_p ↦ e^{2πi/p}`. -/
noncomputable def embZero (p : ℕ) [Fact p.Prime] : CyclotomicField p ℚ →+* ℂ :=
  (exists_emb_zeta_eq_exp (p := p)).choose

theorem embZero_zeta : embZero p (Aux.ch7.zeta p) = cexp (2 * π * I / p) :=
  (exists_emb_zeta_eq_exp (p := p)).choose_spec

/-- The complex embedding `φ_u = φ₀ ∘ σ_u` sending `ζ_p ↦ e^{2πiu/p}`. -/
noncomputable def embOfUnit (u : (ZMod p)ˣ) : CyclotomicField p ℚ →+* ℂ :=
  (embZero p).comp
    (((IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm u :
      CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ) : CyclotomicField p ℚ →+* CyclotomicField p ℚ)

theorem embOfUnit_zeta (u : (ZMod p)ˣ) :
    embOfUnit u (Aux.ch7.zeta p) = cexp (2 * π * I * ((u : ZMod p).val : ℂ) / p) := by
  have hζ := Aux.ch7.zeta_isPrimitiveRoot p
  simp only [embOfUnit, RingHom.comp_apply, RingHom.coe_coe]
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq p (CyclotomicField p ℚ) _ hζ.pow_eq_one,
    MulEquiv.apply_symm_apply, map_pow, embZero_zeta, ← Complex.exp_nat_mul]
  congr 1; ring

theorem embOfUnit_zeta_pow (u : (ZMod p)ˣ) (a : ℕ) :
    embOfUnit u (Aux.ch7.zeta p ^ a) =
      cexp (2 * π * I * (((u * (a : ZMod p) : ZMod p).val : ℂ)) / p) := by
  rw [map_pow, embOfUnit_zeta, ← Complex.exp_nat_mul]
  have hmod : ((u : ZMod p).val * a : ℕ) % p = ((u : ZMod p) * (a : ZMod p)).val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  have hdiv : (((u : ZMod p).val * a : ℕ) : ℂ) =
      (((u : ZMod p) * (a : ZMod p)).val : ℂ) + ((((u : ZMod p).val * a : ℕ) / p : ℕ) : ℂ) * p := by
    rw [← hmod, mul_comm _ (p : ℂ)]
    exact_mod_cast (Nat.mod_add_div ((u : ZMod p).val * a) p).symm
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  set q : ℕ := ((u : ZMod p).val * a) / p
  have harg : (a : ℂ) * (2 * π * I * ((u : ZMod p).val : ℂ) / p) =
      2 * π * I * (((u : ZMod p) * (a : ZMod p)).val : ℂ) / p +
        (q : ℤ) * (2 * π * I) := by
    have hmul : (a : ℂ) * ((u : ZMod p).val : ℂ) = (((u : ZMod p).val * a : ℕ) : ℂ) := by
      push_cast; ring
    rw [show (a : ℂ) * (2 * π * I * ((u : ZMod p).val : ℂ) / p) =
        2 * π * I * ((a : ℂ) * ((u : ZMod p).val : ℂ)) / p by ring, hmul, hdiv, Int.cast_natCast]
    field_simp
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- On `K⁺`, `φ_{-u}` agrees with `φ_u`. -/
theorem embOfUnit_neg_eq_on_maxReal (u : (ZMod p)ˣ)
    (x : ↥(maximalRealSubfield (CyclotomicField p ℚ))) :
    embOfUnit (-u) x.1 = embOfUnit u x.1 := by
  have hneg : (-u : (ZMod p)ˣ) = u * (-1 : (ZMod p)ˣ) := by simp
  simp only [embOfUnit, hneg, map_mul, RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.mul_apply]
  have hfix : (IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm (-1) x.1 = x.1 :=
    (TauCeti.IsCyclotomicExtension.Rat.galEquivZMod_symm_neg_one_apply_eq_self_iff p x.1).mpr x.2
  rw [hfix]

/-- The infinite place of `ℚ(ζ_p)⁺` associated to `g ∈ G = (ℤ/p)ˣ / {±1}`. -/
noncomputable def placeOfG (g : RealGal p) :
    InfinitePlace ↥(maximalRealSubfield (CyclotomicField p ℚ)) :=
  Quotient.liftOn' g
    (fun u ↦ InfinitePlace.mk ((embOfUnit u).comp (maximalRealSubfield (CyclotomicField p ℚ)).subtype))
    (by
      intro u₁ u₂ h
      have hq : (QuotientGroup.mk u₁ : RealGal p) = QuotientGroup.mk u₂ :=
        QuotientGroup.eq.mpr ((QuotientGroup.leftRel_apply).mp h)
      rcases (quotientGroup_mk_eq_iff u₁ u₂).mp hq with rfl | rfl
      · rfl
      · congr 1
        ext x
        exact embOfUnit_neg_eq_on_maxReal u₂ x)

@[simp]
theorem placeOfG_mk (u : (ZMod p)ˣ) :
    placeOfG (QuotientGroup.mk u) =
      InfinitePlace.mk ((embOfUnit u).comp (maximalRealSubfield (CyclotomicField p ℚ)).subtype) :=
  rfl

theorem placeOfG_injective : Function.Injective (placeOfG (p := p)) := by
  intro g₁ g₂ h
  induction g₁ using QuotientGroup.induction_on with
  | H u₁ =>
  induction g₂ using QuotientGroup.induction_on with
  | H u₂ =>
  rw [placeOfG_mk, placeOfG_mk, InfinitePlace.mk_eq_iff] at h
  have hagree : ∀ x : ↥(maximalRealSubfield (CyclotomicField p ℚ)),
      embOfUnit u₁ x.1 = embOfUnit u₂ x.1 := by
    intro x
    rcases h with h | h
    · exact RingHom.congr_fun h x
    · have h1 := RingHom.congr_fun h x
      simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.comp_apply, Subfield.coe_subtype] at h1
      have hreal : star (embOfUnit u₁ x.1) = embOfUnit u₁ x.1 := x.2 (embOfUnit u₁)
      rw [← Complex.star_def, hreal] at h1
      exact h1
  -- Therefore `σ = σ_{u₂⁻¹ * u₁}` fixes `K⁺ = maxRealIF p K`, hence lies in `zpowers (σ_{-1})`.
  let σ : CyclotomicField p ℚ ≃ₐ[ℚ] CyclotomicField p ℚ :=
    (IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)).symm (u₂⁻¹ * u₁)
  have hσfix : σ ∈ (maxRealIF p (CyclotomicField p ℚ)).fixingSubgroup := by
    intro x
    have hx : x.1 ∈ maximalRealSubfield (CyclotomicField p ℚ) := by
      rw [← maxRealIF_toSubfield p (CyclotomicField p ℚ)]
      exact x.2
    have h1 := hagree ⟨x.1, hx⟩
    apply (embOfUnit u₂).injective
    have h2 : embOfUnit u₂ (σ x.1) = embOfUnit u₁ x.1 := by
      simp only [embOfUnit, σ, RingHom.comp_apply, RingHom.coe_coe, ← AlgEquiv.mul_apply,
        ← map_mul, mul_inv_cancel_left]
    change embOfUnit u₂ (σ x.1) = embOfUnit u₂ x.1
    rw [h2, h1]
  have : IsGalois ℚ (CyclotomicField p ℚ) := IsCyclotomicExtension.isGalois {p} ℚ _
  rw [maxRealIF, IntermediateField.fixingSubgroup_fixedField] at hσfix
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hσfix
  have hmem : u₂⁻¹ * u₁ ∈ Subgroup.zpowers (-1 : (ZMod p)ˣ) := by
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨k, ?_⟩
    have := congrArg (IsCyclotomicExtension.Rat.galEquivZMod p (CyclotomicField p ℚ)) hk
    simpa [σ, map_zpow] using this
  have hq : (QuotientGroup.mk u₂ : RealGal p) = QuotientGroup.mk u₁ := QuotientGroup.eq.mpr hmem
  exact hq.symm

/-- Bijection `G ≃ InfinitePlace ℚ(ζ_p)⁺`. -/
noncomputable def placeEquiv (hodd : p ≠ 2) :
    RealGal p ≃ InfinitePlace ↥(maximalRealSubfield (CyclotomicField p ℚ)) :=
  Equiv.ofBijective placeOfG <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨placeOfG_injective, ?_⟩
    obtain ⟨-, -, -, hrKp, hcKp, -⟩ := cyclotomic_invariants p hodd (CyclotomicField p ℚ)
    rw [card_realGal hodd, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hrKp, hcKp,
      add_zero]

/-! ### Cyclotomic unit relations and log-matrix matching -/

theorem xi_mod (a : ℕ) : Aux.ch7.xi p (a % p) = Aux.ch7.xi p a := by
  have hζ := Aux.ch7.zeta_isPrimitiveRoot p
  have hζ0 : Aux.ch7.zeta p ≠ 0 := hζ.ne_zero hp.out.ne_zero
  unfold Aux.ch7.xi
  have h1 : Aux.ch7.zeta p ^ (a % p) = Aux.ch7.zeta p ^ a := by
    conv_rhs => rw [← Nat.mod_add_div a p]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have h2 : Aux.ch7.zeta p ^ ((((p + 1) / 2 : ℕ) : ℤ) * (1 - ((a % p : ℕ) : ℤ))) =
      Aux.ch7.zeta p ^ ((((p + 1) / 2 : ℕ) : ℤ) * (1 - (a : ℤ))) := by
    have ha : (a : ℤ) = ((a % p : ℕ) : ℤ) + (p : ℤ) * ((a / p : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div a p).symm
    have hexp : (((p + 1) / 2 : ℕ) : ℤ) * (1 - (a : ℤ)) =
        (((p + 1) / 2 : ℕ) : ℤ) * (1 - ((a % p : ℕ) : ℤ)) +
          (p : ℤ) * (-((((p + 1) / 2 : ℕ) : ℤ) * ((a / p : ℕ) : ℤ))) := by
      rw [ha]; ring
    rw [hexp, zpow_add₀ hζ0,
      show Aux.ch7.zeta p ^ ((p : ℤ) * -((((p + 1) / 2 : ℕ) : ℤ) * ((a / p : ℕ) : ℤ))) = 1 by
        rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow], mul_one]
  rw [h1, h2]

theorem xi_sub_self (hodd : p ≠ 2) {a : ℕ} (hap : a < p) :
    Aux.ch7.xi p (p - a) = -Aux.ch7.xi p a := by
  have hζ := Aux.ch7.zeta_isPrimitiveRoot p
  have hζ0 : Aux.ch7.zeta p ≠ 0 := hζ.ne_zero hp.out.ne_zero
  have hζa0 : Aux.ch7.zeta p ^ a ≠ 0 := pow_ne_zero a hζ0
  have h2h : 2 * ((p + 1) / 2) = p + 1 := by
    have := Nat.odd_iff.mp (odd_of_ne_two hodd); omega
  unfold Aux.ch7.xi
  have hpow : Aux.ch7.zeta p ^ (p - a) = (Aux.ch7.zeta p ^ a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, Nat.sub_add_cancel hap.le, hζ.pow_eq_one]
  have hnum : 1 - Aux.ch7.zeta p ^ (p - a) = -(Aux.ch7.zeta p ^ (-(a : ℤ))) * (1 - Aux.ch7.zeta p ^ a) := by
    rw [hpow, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hphase : Aux.ch7.zeta p ^ ((((p + 1) / 2 : ℕ) : ℤ) * (1 - ((p - a : ℕ) : ℤ))) *
      Aux.ch7.zeta p ^ (-(a : ℤ)) =
      Aux.ch7.zeta p ^ ((((p + 1) / 2 : ℕ) : ℤ) * (1 - (a : ℤ))) := by
    rw [← zpow_add₀ hζ0, Nat.cast_sub hap.le]
    have hexp : (((p + 1) / 2 : ℕ) : ℤ) * (1 - ((p : ℤ) - (a : ℤ))) + -(a : ℤ) =
        (((p + 1) / 2 : ℕ) : ℤ) * (1 - (a : ℤ)) + (p : ℤ) * ((a : ℤ) - (((p + 1) / 2 : ℕ) : ℤ)) := by
      have h2hz : (2 : ℤ) * (((p + 1) / 2 : ℕ) : ℤ) = (p : ℤ) + 1 := by exact_mod_cast h2h
      nlinarith
    rw [hexp, zpow_add₀ hζ0,
      show Aux.ch7.zeta p ^ ((p : ℤ) * ((a : ℤ) - (((p + 1) / 2 : ℕ) : ℤ))) = 1 by
        rw [zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow], mul_one]
  rw [hnum]
  have : Aux.ch7.zeta p ^ ((((p + 1) / 2 : ℕ) : ℤ) * (1 - ((p - a : ℕ) : ℤ))) *
      (-(Aux.ch7.zeta p ^ (-(a : ℤ))) * (1 - Aux.ch7.zeta p ^ a) / (1 - Aux.ch7.zeta p)) =
      -(Aux.ch7.zeta p ^ ((((p + 1) / 2 : ℕ) : ℤ) * (1 - ((p - a : ℕ) : ℤ))) *
        Aux.ch7.zeta p ^ (-(a : ℤ))) * ((1 - Aux.ch7.zeta p ^ a) / (1 - Aux.ch7.zeta p)) := by
    ring
  rw [this, hphase]
  ring

theorem xi_one : Aux.ch7.xi p 1 = 1 := by
  unfold Aux.ch7.xi
  have h1 : 1 - Aux.ch7.zeta p ≠ 0 := by
    simpa using Aux.ch7.one_sub_zeta_pow_ne_zero (a := 1) (n := p)
      (by rw [Nat.dvd_one]; exact hp.out.ne_one)
  simp [h1]

/-- For each `g ∈ G`, the chosen cyclotomic unit `ξ_g` of `ℚ(ζ_p)⁺`. -/
noncomputable def xiOfG (hodd : p ≠ 2) (g : RealGal p) :
    (𝓞 ↥(maximalRealSubfield (CyclotomicField p ℚ)))ˣ :=
  Aux.ch7.xiUnit hodd (ZMod.val_coe_unit_coprime (Quotient.out g))

/-- The log absolute value of `ξ_g` at the infinite place `placeEquiv h` is `logSinG (h * g) - logSinG h`. -/
theorem log_placeEquiv_xiOfG (hodd : p ≠ 2) (h g : RealGal p) :
    Real.log (placeEquiv hodd h (xiOfG hodd g : ↥(maximalRealSubfield (CyclotomicField p ℚ)))) =
      logSinG (h * g) - logSinG h := by
  induction h using QuotientGroup.induction_on with
  | H v =>
  set u := Quotient.out g with hu_def
  have hgu : QuotientGroup.mk u = g := Quotient.out_eq g
  have hplace : placeEquiv hodd (QuotientGroup.mk v)
      (xiOfG hodd g : ↥(maximalRealSubfield (CyclotomicField p ℚ))) =
      ‖embOfUnit v (Aux.ch7.xi p (u : ZMod p).val)‖ := by
    simp only [placeEquiv, Equiv.ofBijective_apply, placeOfG_mk, InfinitePlace.apply]
    rfl
  rw [hplace]
  unfold Aux.ch7.xi
  simp only [map_mul, map_div₀, map_sub, map_one, map_zpow₀, norm_mul, norm_div, norm_zpow,
    embOfUnit_zeta, embOfUnit_zeta_pow, ZMod.natCast_zmod_val]
  have hnorm_exp : ‖cexp (2 * π * I * ((v : ZMod p).val : ℂ) / p)‖ = 1 := by
    rw [show 2 * π * I * ((v : ZMod p).val : ℂ) / p =
        ((2 * π * ((v : ZMod p).val : ℝ) / p : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hnorm_exp, one_zpow, one_mul]
  have hmul_val : ((v : ZMod p) * (u : ZMod p)).val = ((v * u : (ZMod p)ˣ) : ZMod p).val := rfl
  rw [hmul_val]
  have hne_one : ∀ w : (ZMod p)ˣ, 1 - cexp (2 * π * I * ((w : ZMod p).val : ℂ) / p) ≠ 0 := by
    intro w h0
    have heq : cexp (2 * π * I * ((w : ZMod p).val : ℂ) / p) = 1 := (sub_eq_zero.mp h0).symm
    have hpow : cexp (2 * π * I / p) ^ (w : ZMod p).val = 1 := by
      rw [← Complex.exp_nat_mul]
      convert heq using 2; ring
    have hdvd := (Complex.isPrimitiveRoot_exp p hp.out.ne_zero).pow_eq_one_iff_dvd _ |>.mp hpow
    have hlt := ZMod.val_lt (w : ZMod p)
    have hw0 : (w : ZMod p).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact w.ne_zero ((ZMod.val_eq_zero _).mp hw0)
  rw [Real.log_div (norm_ne_zero_iff.mpr (hne_one (v * u))) (norm_ne_zero_iff.mpr (hne_one v))]
  change logSinUnit (v * u) - logSinUnit v = logSinG (QuotientGroup.mk v * g) - logSinG (QuotientGroup.mk v)
  rw [← hgu, ← QuotientGroup.mk_mul, logSinG_mk, logSinG_mk]

/-- The subgroup generated by `{ξ_g : g ≠ 1}` together with torsion is Marcus's `C_p`. -/
theorem closure_xiOfG_sup_torsion_eq (hodd : p ≠ 2) :
    Subgroup.closure (Set.range (fun g : {g : RealGal p // g ≠ 1} ↦ xiOfG hodd g.1)) ⊔
        torsion ↥(maximalRealSubfield (CyclotomicField p ℚ)) =
      Aux.ch7.realCyclotomicUnits p hodd := by
  let Kp := ↥(maximalRealSubfield (CyclotomicField p ℚ))
  have hwKp : torsionOrder Kp = 2 := (cyclotomic_invariants p hodd (CyclotomicField p ℚ)).2.2.2.2.2
  have htors_le : torsion Kp ≤ Aux.ch7.realCyclotomicUnits p hodd := by
    intro u hu
    rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_torsionOrder_eq_two hwKp ⟨u, hu⟩
      with h1 | hm1
    · change u = 1 at h1; rw [h1]; exact one_mem _
    · change u = -1 at hm1; rw [hm1]; exact Subgroup.subset_closure (Set.mem_insert _ _)
  have hneg_mem : (-1 : (𝓞 Kp)ˣ) ∈ torsion Kp := by
    change (-1 : (𝓞 Kp)ˣ) ∈ CommGroup.torsion (𝓞 Kp)ˣ
    rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, by norm_num, by simp⟩
  have hcoe : ∀ x y : (𝓞 Kp)ˣ,
      (Aux.ch7.unitsToCyclotomic (maximalRealSubfield (CyclotomicField p ℚ)) x :
        CyclotomicField p ℚ) =
        (Aux.ch7.unitsToCyclotomic (maximalRealSubfield (CyclotomicField p ℚ)) y :
          CyclotomicField p ℚ) → x = y := by
    intro x y hxy
    exact Units.ext (RingOfIntegers.ext (Subtype.ext hxy))
  have hneg1 : (Aux.ch7.unitsToCyclotomic (maximalRealSubfield (CyclotomicField p ℚ)) (-1) :
      CyclotomicField p ℚ) = -1 := by
    simp
  apply le_antisymm
  · refine sup_le ?_ htors_le
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨⟨_, ZMod.val_coe_unit_coprime _⟩, rfl⟩)
  · rw [Aux.ch7.realCyclotomicUnits, Subgroup.closure_le]
    rintro u (rfl | ⟨⟨a, ha⟩, rfl⟩)
    · exact Subgroup.mem_sup_right hneg_mem
    · let u_a : (ZMod p)ˣ := ZMod.unitOfCoprime a ha
      let g : RealGal p := QuotientGroup.mk u_a
      set u' : (ZMod p)ˣ := Quotient.out g with hu'_def
      have hsame : (QuotientGroup.mk u_a : RealGal p) = QuotientGroup.mk u' :=
        (Quotient.out_eq g).symm
      have hsign : Aux.ch7.xiUnit hodd ha = xiOfG hodd g ∨
          Aux.ch7.xiUnit hodd ha = (-1) * xiOfG hodd g := by
        have hmod_a : Aux.ch7.xi p a = Aux.ch7.xi p (u_a : ZMod p).val := by
          rw [← xi_mod a, ZMod.coe_unitOfCoprime, ZMod.val_natCast]
        rcases (quotientGroup_mk_eq_iff u_a u').mp hsame with heq | hneg
        · left
          apply hcoe
          rw [Aux.ch7.xiUnit_coe, xiOfG, Aux.ch7.xiUnit_coe, hmod_a, heq, hu'_def]
        · right
          apply hcoe
          rw [Aux.ch7.xiUnit_coe, map_mul, Units.val_mul, hneg1, neg_one_mul, xiOfG,
            Aux.ch7.xiUnit_coe, hmod_a, hneg, ← hu'_def]
          have hu'0 : 0 < (u' : ZMod p).val :=
            Nat.pos_of_ne_zero fun h ↦ u'.ne_zero ((ZMod.val_eq_zero _).mp h)
          have hu'lt : (u' : ZMod p).val < p := ZMod.val_lt _
          have hval : ((-u' : (ZMod p)ˣ) : ZMod p).val = p - (u' : ZMod p).val := by
            rw [Units.val_neg, ZMod.neg_val', Nat.mod_eq_of_lt (by omega)]
          rw [hval, xi_sub_self hodd hu'lt]
      have hmem_g : xiOfG hodd g ∈
          Subgroup.closure (Set.range (fun g : {g : RealGal p // g ≠ 1} ↦ xiOfG hodd g.1)) ⊔
            torsion Kp := by
        by_cases hg : g = 1
        · have hu'1 : u' = 1 ∨ u' = -1 := by
            have hq : (QuotientGroup.mk u' : RealGal p) = QuotientGroup.mk 1 :=
              (Quotient.out_eq g).trans hg
            exact (quotientGroup_mk_eq_iff u' 1).mp hq
          rcases hu'1 with h1 | hm1
          · have hxi1 : xiOfG hodd g = 1 := by
              apply hcoe
              rw [xiOfG, Aux.ch7.xiUnit_coe, map_one, Units.val_one, ← hu'_def, h1, Units.val_one,
                ZMod.val_one, xi_one]
            rw [hxi1]; exact one_mem _
          · have hxim1 : xiOfG hodd g = -1 := by
              apply hcoe
              rw [xiOfG, Aux.ch7.xiUnit_coe, hneg1, ← hu'_def, hm1]
              have hval : ((-1 : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
                rw [Units.val_neg, Units.val_one, ZMod.neg_val', ZMod.val_one,
                  Nat.mod_eq_of_lt (by have := hp.out.two_le; omega)]
              rw [hval, xi_sub_self hodd hp.out.one_lt, xi_one]
            rw [hxim1]; exact Subgroup.mem_sup_right hneg_mem
        · exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨⟨g, hg⟩, rfl⟩)
      dsimp only
      rcases hsign with h | h
      · rw [h]; exact hmem_g
      · rw [h]; exact mul_mem (Subgroup.mem_sup_right hneg_mem) hmem_g

end CyclotomicUnitIndex

end Aux.hard_x50

open Aux.hard_x50 in
/-- **`X50` (iii)** — Marcus, Exercises 7.36–7.49 (pp. 155–158): the index of the cyclotomic units.
For an odd prime `p`, the real cyclotomic units `C_p = ⟨-1, ξ_a⟩` of `ℚ(ζ_p)⁺` have finite index
in the full unit group `U(ℚ(ζ_p)⁺)`, and `[U(ℚ(ζ_p)⁺) : C_p] = h(ℚ(ζ_p)⁺)`. -/
theorem X50.cyclotomicUnitIndex (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    (Aux.ch7.realCyclotomicUnits p hodd).index =
      NumberField.classNumber ↥(maximalRealSubfield (CyclotomicField p ℚ)) ∧
    (Aux.ch7.realCyclotomicUnits p hodd).FiniteIndex := by
  let _ : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let _ := Aux.hard_fermat_unitindex.isCMField (K := CyclotomicField p ℚ) hodd
  let Kp := ↥(maximalRealSubfield (CyclotomicField p ℚ))
  have hrank : NumberField.Units.rank Kp = (p - 3) / 2 := by
    obtain ⟨-, -, -, hrKp, hcKp, -⟩ := cyclotomic_invariants p hodd (CyclotomicField p ℚ)
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hrKp, hcKp]
    have h2 := two_lt_of_ne_two hodd
    omega
  let eFin : {g : RealGal p // g ≠ 1} ≃ Fin (NumberField.Units.rank Kp) :=
    Fintype.equivOfCardEq (by rw [card_realGal_ne_one hodd, Fintype.card_fin, hrank])
  let u : Fin (NumberField.Units.rank Kp) → (𝓞 Kp)ˣ := fun i ↦ xiOfG hodd (eFin.symm i).1
  have hrange : Set.range u = Set.range (fun g : {g : RealGal p // g ≠ 1} ↦ xiOfG hodd g.1) := by
    ext x
    simp only [Set.mem_range, u]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨eFin.symm i, hi⟩, fun ⟨g, hg⟩ ↦ ⟨eFin g, by simpa using hg⟩⟩
  have hsup : Subgroup.closure (Set.range u) ⊔ torsion Kp = Aux.ch7.realCyclotomicUnits p hodd := by
    rw [hrange]; exact closure_xiOfG_sup_torsion_eq hodd
  let w₁ : InfinitePlace Kp := placeEquiv hodd 1
  let ePlace : {w : InfinitePlace Kp // w ≠ w₁} ≃ {g : RealGal p // g ≠ 1} :=
    { toFun := fun w ↦ ⟨(placeEquiv hodd).symm w.1, fun h ↦ w.2 (by
        have := congrArg (placeEquiv hodd) h
        simpa [w₁] using this)⟩
      invFun := fun g ↦ ⟨placeEquiv hodd g.1, fun h ↦ g.2 ((placeEquiv hodd).injective h)⟩
      left_inv := fun w ↦ Subtype.ext ((placeEquiv hodd).apply_symm_apply w.1)
      right_inv := fun g ↦ Subtype.ext ((placeEquiv hodd).symm_apply_apply g.1) }
  have hreg : NumberField.Units.regOfFamily u =
      regulator Kp * NumberField.classNumber Kp := by
    rw [NumberField.Units.regOfFamily_eq_det u w₁ (ePlace.trans eFin)]
    rw [← Matrix.det_reindex_self ePlace, ← Matrix.det_transpose]
    have hmat : Matrix.transpose (Matrix.reindex ePlace ePlace
          (Matrix.of fun i w : {w : InfinitePlace Kp // w ≠ w₁} ↦
            (w.1.mult : ℝ) * Real.log (w.1 (u ((ePlace.trans eFin) i) : Kp)))) =
        Matrix.of fun b a : {g : RealGal p // g ≠ 1} ↦ logSinG (b.1 * a.1) - logSinG b.1 := by
      ext b a
      simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, Equiv.trans_apply, Equiv.apply_symm_apply, u]
      have hmult : ((ePlace.symm b).1.mult : ℝ) = 1 := by
        rw [IsTotallyReal.mult_eq, Nat.cast_one]
      rw [hmult, one_mul, Equiv.symm_apply_apply]
      exact log_placeEquiv_xiOfG hodd b.1 a.1
    rw [hmat]
    exact abs_det_logSinG_eq hodd
  have hdiv := NumberField.Units.regOfFamily_div_regulator u
  rw [hsup, hreg, mul_div_cancel_left₀ _ (regulator_ne_zero Kp)] at hdiv
  have hidx : (Aux.ch7.realCyclotomicUnits p hodd).index = NumberField.classNumber Kp :=
    Nat.cast_injective hdiv.symm
  refine ⟨hidx, Subgroup.finiteIndex_iff.mpr ?_⟩
  rw [hidx]
  exact (NumberField.classNumber_pos Kp).ne'

end Marcus
