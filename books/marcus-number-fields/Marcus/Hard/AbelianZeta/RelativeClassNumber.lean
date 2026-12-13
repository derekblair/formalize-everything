import Mathlib
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import TauCeti.NumberTheory.NumberField.Cyclotomic.MaximalRealSubfield
import TauCeti.NumberTheory.NumberField.Units.Torsion
import Marcus.Ch7.Exercises
import Marcus.Hard.AbelianZeta.Abelian
import Marcus.Hard.AbelianZeta.GaussSign
import Marcus.Hard.AbelianZeta.LValueOne
import Marcus.Hard.CaseIFermat.ClassNumberRatio

/-!
# Marcus, Chapter 7: Kummer's relative class number formula for `ℚ(ζ_p)` (X50, part (ii))

For an odd prime `p` and `K = ℚ(ζ_p)` with maximal real subfield `K⁺`:
* `Marcus.Aux.hard_x50.prod_neg_I_mul_gaussSum_odd`: `∏_{χ odd} (-i τ(χ)) = (√p)^{(p-1)/2}`,
  obtained by pairing non-real odd characters with their inverses (`τ(χ) τ(χ̄) = -p`) and using
  Gauss's sign `τ(χ_p) = i √p` (`Marcus.Aux.hard_gauss.G_one`) for the unique real odd character
  when `p ≡ 3 (mod 4)`.
* `Marcus.Aux.hard_x50.discr_natAbs_maximalReal_prime`: `|disc K⁺| = p^{(p-3)/2}` from the
  conductor–discriminant formula (`Marcus.T44.C3`).
* `Marcus.X50.relativeClassNumber`: Kummer's relative class number formula (Exercise 7.35),
  `h⁻ = Q w ∏_{χ odd} (-½ B_{1,χ}) = 2p ∏_{χ odd} (-1/(2p) ∑_{x=1}^{p-1} χ(x) x)`, together
  with `h(K) = h(K⁺) · h⁻`.
-/

open Complex Finset NumberField NumberField.InfinitePlace NumberField.Units
open scoped Real ComplexConjugate Classical Marcus.Aux.hard_zeta

namespace Marcus

namespace Aux.hard_x50

/-! ### Involution pairing on finite products -/

section Involution

variable {α : Type*} [DecidableEq α]

/-- Pairing elements of a finite set `s` under an involution `ι`: if `g x * g (ι x) = c` on
non-fixed points, then `∏_{x ∈ s} g x` is the product over fixed points times `c ^ k`, where
`s.card = fix.card + 2 * k`. -/
theorem prod_involution (s : Finset α) (ι : α → α) (hinv : ∀ x ∈ s, ι (ι x) = x)
    (hmem : ∀ x ∈ s, ι x ∈ s) (g : α → ℂ) (c : ℂ)
    (hpair : ∀ x ∈ s, ι x ≠ x → g x * g (ι x) = c) :
    ∃ k : ℕ, s.card = (s.filter fun x ↦ ι x = x).card + 2 * k ∧
      ∏ x ∈ s, g x = (∏ x ∈ s.filter fun x ↦ ι x = x, g x) * c ^ k := by
  classical
  let e : {x // x ∈ s} ≃ Fin s.card := s.equivFin
  let rk : α → ℕ := fun x ↦ if hx : x ∈ s then (e ⟨x, hx⟩).val else 0
  have hrk_inj : ∀ {x y : α}, x ∈ s → y ∈ s → rk x = rk y → x = y := by
    intro x y hx hy hxy
    simp only [rk, dite_eq_left hx, dite_eq_left hy] at hxy
    exact congrArg Subtype.val (e.injective (Fin.ext hxy))
  let F := s.filter fun x ↦ ι x = x
  let A := s.filter fun x ↦ rk x < rk (ι x)
  let B := s.filter fun x ↦ rk (ι x) < rk x
  have hB : B = A.image ι := by
    ext y
    simp only [B, A, mem_filter, mem_image]
    constructor
    · rintro ⟨hy, hlt⟩
      refine ⟨ι y, ⟨hmem y hy, ?_⟩, hinv y hy⟩
      rwa [hinv y hy]
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      refine ⟨hmem x hx, ?_⟩
      rwa [hinv x hx]
  have hι_inj : Set.InjOn ι A := by
    intro x hx y hy hxy
    have hxs := (mem_filter.mp hx).1
    have hys := (mem_filter.mp hy).1
    rw [← hinv x hxs, ← hinv y hys, hxy]
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (mem_filter.mp hxA).2
    have h2 := (mem_filter.mp hxB).2
    omega
  have hFA : Disjoint F A := by
    rw [Finset.disjoint_left]
    intro x hxF hxA
    have h1 := (mem_filter.mp hxF).2
    have h2 := (mem_filter.mp hxA).2
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hFB : Disjoint F B := by
    rw [Finset.disjoint_left]
    intro x hxF hxB
    have h1 := (mem_filter.mp hxF).2
    have h2 := (mem_filter.mp hxB).2
    rw [h1] at h2
    exact lt_irrefl _ h2
  have hunion : s = F ∪ (A ∪ B) := by
    ext x
    simp only [F, A, B, mem_union, mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy (rk x) (rk (ι x)) with hlt | heq | hgt
      · exact Or.inr (Or.inl ⟨hx, hlt⟩)
      · exact Or.inl ⟨hx, (hrk_inj hx (hmem x hx) heq).symm⟩
      · exact Or.inr (Or.inr ⟨hx, hgt⟩)
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hF_AB : Disjoint F (A ∪ B) := Finset.disjoint_union_right.mpr ⟨hFA, hFB⟩
  refine ⟨A.card, ?_, ?_⟩
  · conv_lhs => rw [hunion]
    rw [card_union_of_disjoint hF_AB, card_union_of_disjoint hAB, hB, card_image_of_injOn hι_inj]
    dsimp only [F]
    omega
  · conv_lhs => rw [hunion]
    rw [prod_union hF_AB, prod_union hAB, hB, prod_image hι_inj, ← prod_mul_distrib]
    congr 1
    rw [← prod_const]
    refine prod_congr rfl fun x hx ↦ ?_
    have hxs := (mem_filter.mp hx).1
    have hlt := (mem_filter.mp hx).2
    refine hpair x hxs fun hfix ↦ ?_
    rw [hfix] at hlt
    exact lt_irrefl _ hlt

end Involution

/-! ### Characters and Gauss sums modulo an odd prime `p` -/

section PrimeChars

variable {p : ℕ} [hp : Fact p.Prime]

theorem two_lt_of_ne_two (hodd : p ≠ 2) : 2 < p :=
  lt_of_le_of_ne hp.out.two_le (Ne.symm hodd)

theorem odd_of_ne_two (hodd : p ≠ 2) : Odd p :=
  hp.out.odd_of_ne_two hodd

/-- Every nontrivial Dirichlet character modulo a prime `p` is primitive. -/
theorem isPrimitive_of_prime_ne_one {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    χ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.out.eq_one_or_self_of_dvd χ.conductor χ.conductor_dvd_level with h1 | hp'
  · exfalso
    have hft : χ.FactorsThrough 1 := h1 ▸ χ.factorsThrough_conductor
    have heq := hft.eq_changeLevel
    rw [hft.χ₀.level_one, DirichletCharacter.changeLevel_one] at heq
    exact hχ heq
  · exact hp'

theorem conductor_of_prime_ne_one {χ : DirichletCharacter ℂ p} (hχ : χ ≠ 1) :
    χ.conductor = p :=
  (DirichletCharacter.isPrimitive_def χ).mp (isPrimitive_of_prime_ne_one hχ)

/-- For a nontrivial character modulo a prime `p`, its `L`-function at `1` equals the `L`-function
of its primitive character. -/
theorem LFunction_primitiveCharacter_one_of_prime [NeZero p] {χ : DirichletCharacter ℂ p}
    (hχ : χ ≠ 1) :
    χ.primitiveCharacter.LFunction 1 = χ.LFunction 1 := by
  have hprim : χ.primitiveCharacter ≠ 1 := by
    intro h1
    have hc := χ.changeLevel_primitiveCharacter
    rw [h1, DirichletCharacter.changeLevel_one] at hc
    exact hχ hc.symm
  have hcl := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter
    (s := 1) (.inl hprim)
  rw [χ.changeLevel_primitiveCharacter, hp.out.primeFactors, prod_singleton] at hcl
  have h0 : χ.primitiveCharacter p = 0 := by
    apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime, conductor_of_prime_ne_one hχ, Nat.coprime_self]
    exact hp.out.ne_one
  rw [h0, zero_mul, sub_zero, mul_one] at hcl
  exact hcl.symm

/-- The number of even characters mod an odd prime `p` is `(p - 1) / 2`. -/
theorem card_even_chars (hodd : p ≠ 2) :
    (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).card = (p - 1) / 2 := by
  have h2 := two_lt_of_ne_two hodd
  have h1 := DirichletCharacter.two_mul_card_apply_neg_one_mul_apply_neg_one_eq
    (R := ℂ) (a := p) (b := 1) (.inl h2) (.inl rfl)
  rw [Nat.totient_prime hp.out, Nat.totient_one, mul_one] at h1
  have hcard : Nat.card {q : DirichletCharacter ℂ p × DirichletCharacter ℂ 1 //
      q.1 (-1) * q.2 (-1) = 1} =
      (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun q ↦ ⟨q.1.1, by
          have hq2 : q.1.2 (-1) = 1 := by
            rw [q.1.2.level_one]; exact MulChar.one_apply isUnit_one.neg
          have h := q.2
          rw [hq2, mul_one] at h
          exact h⟩
        invFun := fun χ ↦ ⟨(χ.1, 1), by
          show χ.1 (-1) * (1 : DirichletCharacter ℂ 1) (-1) = 1
          rw [MulChar.one_apply isUnit_one.neg, mul_one]
          exact χ.2⟩
        left_inv := fun ⟨⟨χ, ψ⟩, _⟩ ↦ by
          apply Subtype.ext; apply Prod.ext <;> [rfl; exact ψ.level_one.symm]
        right_inv := fun _ ↦ rfl }
  rw [hcard] at h1
  omega

/-- The number of odd characters mod an odd prime `p` is `(p - 1) / 2`. -/
theorem card_odd_chars (hodd : p ≠ 2) :
    (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd)).card = (p - 1) / 2 := by
  have htot : (univ : Finset (DirichletCharacter ℂ p)).card = p - 1 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p, Nat.totient_prime hp.out]
  have hdisj : Disjoint (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even))
      (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd)) := by
    rw [Finset.disjoint_left]
    intro χ he ho
    have h1 : χ (-1) = 1 := (mem_filter.mp he).2
    have h2 : χ (-1) = -1 := (mem_filter.mp ho).2
    rw [h1] at h2
    norm_num at h2
  have hunion : univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even) ∪
      univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd) = univ := by
    ext χ
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
    exact χ.even_or_odd
  have hsum := card_union_of_disjoint hdisj
  rw [hunion, htot, card_even_chars hodd] at hsum
  have := Nat.odd_iff.mp (odd_of_ne_two hodd)
  omega

/-- The Legendre character modulo an odd prime `p`, with values in `ℂ`. -/
noncomputable def legendreChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem legendreChar_apply (a : ZMod p) :
    legendreChar p a = (legendreSym p (a.val : ℤ) : ℂ) := by
  rw [legendreChar, MulChar.ringHomComp_apply, legendreSym]
  simp only [eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem legendreChar_apply_neg_one (hodd : p ≠ 2) :
    legendreChar p (-1) = if p % 4 = 1 then 1 else -1 := by
  rw [legendreChar, MulChar.ringHomComp_apply]
  have h : quadraticChar (ZMod p) (-1) = legendreSym p (-1) := by
    rw [legendreSym, Int.cast_neg, Int.cast_one]
  rw [h, legendreSym.at_neg_one hodd, ZMod.χ₄_nat_eq_if_mod_four]
  have h2 : p % 2 ≠ 0 := by have := Nat.odd_iff.mp (odd_of_ne_two hodd); omega
  simp only [eq_intCast, h2, ↓reduceIte]
  split_ifs <;> simp

theorem legendreChar_inv : (legendreChar p)⁻¹ = legendreChar p := by
  ext u
  rw [MulChar.inv_apply_eq_inv', legendreChar_apply]
  have hu0 : ((u.val.val : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact u.ne_zero
  rcases legendreSym.eq_one_or_neg_one p hu0 with h | h <;> rw [h] <;> simp

theorem legendreChar_ne_one (hodd : p ≠ 2) : legendreChar p ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]; exact hodd)
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ ⟨0, by simp⟩)
  have hua : IsUnit a := isUnit_iff_ne_zero.mpr ha0
  have h1 : legendreChar p a = 1 := by rw [h, MulChar.one_apply hua]
  have hleg : legendreSym p (a.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff_not_one p (by simp [ha0]), legendreSym.eq_one_iff p (by simp [ha0])]
    intro hsq
    exact ha (by simpa [ZMod.natCast_zmod_val] using hsq)
  rw [legendreChar_apply, hleg] at h1
  norm_num at h1

/-- Any odd character modulo an odd prime `p` with `χ⁻¹ = χ` equals the Legendre character. -/
theorem eq_legendreChar_of_odd_of_inv_eq (hodd : p ≠ 2) {χ : DirichletCharacter ℂ p}
    (hχodd : χ.Odd) (hinv : χ⁻¹ = χ) : χ = legendreChar p := by
  have hsq (u : (ZMod p)ˣ) : (χ u) ^ 2 = 1 := by
    calc (χ u) ^ 2 = χ u * χ u := sq _
      _ = χ⁻¹ u * χ u := by rw [hinv]
      _ = (χ⁻¹ * χ) u := (MulChar.mul_apply _ _ _).symm
      _ = 1 := by rw [inv_mul_cancel, MulChar.one_apply u.isUnit]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hχne1 : χ ≠ 1 := by
    intro h1
    have : χ (-1) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
    rw [hχodd] at this
    norm_num at this
  have hval_zpow : ∀ (ψ : DirichletCharacter ℂ p) (k : ℤ), ψ ((g ^ k : (ZMod p)ˣ) : ZMod p) =
      (ψ g) ^ k := by
    intro ψ k
    have h1 := congrArg Units.val (map_zpow ψ.toUnitHom g k)
    simpa only [MulChar.coe_toUnitHom, Units.val_zpow_eq_zpow_val] using h1
  have hχg : χ g = -1 := by
    rcases sq_eq_one_iff.mp (hsq g) with h1 | hm1
    · exfalso
      apply hχne1
      ext u
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      rw [← hk, hval_zpow, h1, one_zpow, MulChar.one_apply (g ^ k).isUnit]
    · exact hm1
  have hlg : legendreChar p g = -1 := by
    have hlsq : (legendreChar p g) ^ 2 = 1 := by
      calc (legendreChar p g) ^ 2 = legendreChar p g * legendreChar p g := sq _
        _ = (legendreChar p)⁻¹ g * legendreChar p g := by rw [legendreChar_inv]
        _ = ((legendreChar p)⁻¹ * legendreChar p) g := (MulChar.mul_apply _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel, MulChar.one_apply g.isUnit]
    rcases sq_eq_one_iff.mp hlsq with h1 | hm1
    · exfalso
      apply legendreChar_ne_one hodd
      ext u
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      rw [← hk, hval_zpow, h1, one_zpow, MulChar.one_apply (g ^ k).isUnit]
    · exact hm1
  ext u
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
  rw [← hk, hval_zpow, hval_zpow, hχg, hlg]

/-- The Gauss sum of the Legendre character equals `Aux.hard_gauss.G p 1`. -/
theorem gaussSum_legendreChar :
    gaussSum (legendreChar p) ZMod.stdAddChar = Aux.hard_gauss.G p 1 := by
  rw [gaussSum, Aux.hard_gauss.G]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [legendreChar_apply, Aux.hard_gauss.jac, jacobiSym.legendreSym.to_jacobiSym,
    Int.cast_one, one_mul]

/-- **Product of odd Gauss sums**: for an odd prime `p`,
`∏_{χ odd} (-i τ(χ)) = (√p)^{(p-1)/2}`. -/
theorem prod_neg_I_mul_gaussSum_odd (hodd : p ≠ 2) :
    ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
        (-I * gaussSum χ ZMod.stdAddChar) =
      (Real.sqrt p : ℂ) ^ ((p - 1) / 2) := by
  let O := univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd)
  have hinv_mem : ∀ χ ∈ O, χ⁻¹ ∈ O := by
    intro χ hχ
    rw [mem_filter] at hχ ⊢
    refine ⟨mem_univ _, ?_⟩
    rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hχ.2, inv_neg, inv_one]
  have hpair : ∀ χ ∈ O, χ⁻¹ ≠ χ →
      (-I * gaussSum χ ZMod.stdAddChar) * (-I * gaussSum χ⁻¹ ZMod.stdAddChar) = (p : ℂ) := by
    intro χ hχ _
    have hχodd : χ.Odd := (mem_filter.mp hχ).2
    have hχne1 : χ ≠ 1 := by
      intro h1
      have : χ (-1) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
      rw [hχodd] at this; norm_num at this
    have hprod := DirichletCharacter.gaussSum_mul_gaussSum_inv_eq_neg_one_mul_card_of_isPrimitive
      (isPrimitive_of_prime_ne_one hχne1) (ZMod.isPrimitive_stdAddChar p)
    rw [hχodd, ZMod.card] at hprod
    calc (-I * gaussSum χ ZMod.stdAddChar) * (-I * gaussSum χ⁻¹ ZMod.stdAddChar)
        = I ^ 2 * (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) := by ring
      _ = (-1) * (-1 * (p : ℂ)) := by rw [I_sq, hprod]
      _ = (p : ℂ) := by ring
  obtain ⟨k, hcard, hprod⟩ := prod_involution O Inv.inv (fun χ _ ↦ inv_inv χ) hinv_mem
    (fun χ ↦ -I * gaussSum χ ZMod.stdAddChar) (p : ℂ) hpair
  rw [card_odd_chars hodd] at hcard
  have hsq : ((Real.sqrt p : ℂ)) ^ 2 = (p : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), ofReal_natCast]
  have hpmod : p % 4 = 1 ∨ p % 4 = 3 := by
    have := Nat.odd_iff.mp (odd_of_ne_two hodd)
    omega
  rcases hpmod with hp1 | hp3
  · have hfix : O.filter (fun χ ↦ χ⁻¹ = χ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro χ hχ
      rw [mem_filter, mem_filter] at hχ
      have heq := eq_legendreChar_of_odd_of_inv_eq hodd hχ.1.2 hχ.2
      have h1 : χ (-1) = 1 := by rw [heq, legendreChar_apply_neg_one hodd, ite_eq_left hp1]
      rw [hχ.1.2] at h1
      norm_num at h1
    rw [hfix, card_empty, zero_add] at hcard
    rw [hfix, prod_empty, one_mul] at hprod
    rw [hprod, hcard, pow_mul, hsq]
  · have hleg_mem : legendreChar p ∈ O.filter (fun χ ↦ χ⁻¹ = χ) := by
      rw [mem_filter, mem_filter]
      refine ⟨⟨mem_univ _, ?_⟩, legendreChar_inv⟩
      rw [DirichletCharacter.Odd, legendreChar_apply_neg_one hodd, ite_eq_right (by omega)]
    have hfix : O.filter (fun χ ↦ χ⁻¹ = χ) = {legendreChar p} := by
      ext χ
      rw [mem_singleton]
      constructor
      · intro hχ
        rw [mem_filter, mem_filter] at hχ
        exact eq_legendreChar_of_odd_of_inv_eq hodd hχ.1.2 hχ.2
      · rintro rfl; exact hleg_mem
    rw [hfix, card_singleton] at hcard
    rw [hfix, prod_singleton] at hprod
    have hG := Aux.hard_gauss.G_one p (odd_of_ne_two hodd) hp.out.squarefree
    rw [ite_eq_right (by omega)] at hG
    have hval : -I * gaussSum (legendreChar p) ZMod.stdAddChar = (Real.sqrt p : ℂ) := by
      rw [gaussSum_legendreChar, hG]
      linear_combination (-(Real.sqrt p : ℂ)) * I_sq
    rw [hprod, hval, hcard, pow_add, pow_one, pow_mul, hsq]

end PrimeChars

/-! ### Invariance of Dedekind zeta and its residue under ring isomorphisms -/

section ZetaEquiv

/-- Isomorphic number fields have the same Dedekind zeta function. -/
theorem dedekindZeta_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) (s : ℂ) :
    dedekindZeta K s = dedekindZeta L s := by
  unfold dedekindZeta
  congr 1
  funext n
  congr 1
  let eO : 𝓞 K ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv e
  have habs : ∀ I : Ideal (𝓞 K), Ideal.absNorm (I.map (eO : 𝓞 K →+* 𝓞 L)) = Ideal.absNorm I := by
    intro I
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv I (I.map (eO : 𝓞 K →+* 𝓞 L)) eO rfl).toEquiv).symm
  have hmap_symm : ∀ J : Ideal (𝓞 L),
      (J.map (eO.symm : 𝓞 L →+* 𝓞 K)).map (eO : 𝓞 K →+* 𝓞 L) = J := fun J ↦ by
    rw [Ideal.map_map, show (eO : 𝓞 K →+* 𝓞 L).comp (eO.symm : 𝓞 L →+* 𝓞 K) = RingHom.id _ from
      RingHom.ext fun x ↦ eO.apply_symm_apply x, Ideal.map_id]
  have hsymm_map : ∀ I : Ideal (𝓞 K),
      (I.map (eO : 𝓞 K →+* 𝓞 L)).map (eO.symm : 𝓞 L →+* 𝓞 K) = I := fun I ↦ by
    rw [Ideal.map_map, show (eO.symm : 𝓞 L →+* 𝓞 K).comp (eO : 𝓞 K →+* 𝓞 L) = RingHom.id _ from
      RingHom.ext fun x ↦ eO.symm_apply_apply x, Ideal.map_id]
  refine Nat.card_congr
    { toFun := fun ⟨I, hI⟩ ↦ ⟨I.map (eO : 𝓞 K →+* 𝓞 L), (habs I).trans hI⟩
      invFun := fun ⟨J, hJ⟩ ↦ ⟨J.map (eO.symm : 𝓞 L →+* 𝓞 K), by rw [← habs, hmap_symm, hJ]⟩
      left_inv := fun ⟨I, _⟩ ↦ Subtype.ext (hsymm_map I)
      right_inv := fun ⟨J, _⟩ ↦ Subtype.ext (hmap_symm J) }

/-- Isomorphic number fields have the same Dedekind zeta residue at `s = 1`. -/
theorem dedekindZeta_residue_eq_of_ringEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃+* L) :
    dedekindZeta_residue K = dedekindZeta_residue L := by
  have hK := tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hL := tendsto_sub_one_mul_dedekindZeta_nhdsGT L
  have heq : (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta K s) =
      (fun s : ℝ ↦ ((s : ℂ) - 1) * dedekindZeta L s) := by
    funext s; rw [dedekindZeta_eq_of_ringEquiv e]
  rw [heq] at hK
  exact Complex.ofReal_injective (tendsto_nhds_unique hK hL)

end ZetaEquiv

/-! ### Discriminants, places and analytic class number formulas for `ℚ(ζ_p)` and `ℚ(ζ_p)⁺` -/

section CyclotomicInvariants

variable (p : ℕ) [hp : Fact p.Prime]

/-- The maximal real subfield of `K = ℚ(ζ_p)` as an `IntermediateField ℚ K`, cut out by complex
conjugation `(galEquivZMod p K).symm (-1)`. -/
noncomputable def maxRealIF (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] : IntermediateField ℚ K :=
  IntermediateField.fixedField
    (Subgroup.zpowers ((IsCyclotomicExtension.Rat.galEquivZMod p K).symm (-1)))

/-- `maxRealIF p K` has the exact same carrier as `maximalRealSubfield K`. -/
theorem maxRealIF_toSubfield (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    (maxRealIF p K).toSubfield = maximalRealSubfield K :=
  TauCeti.IsCyclotomicExtension.Rat.toSubfield_fixedField_zpowers_galEquivZMod_symm_neg_one p K

/-- Ring isomorphism between `maxRealIF p K` and `maximalRealSubfield K`. -/
noncomputable def maxRealIFEquiv (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    ↥(maxRealIF p K) ≃+* ↥(maximalRealSubfield K) :=
  RingEquiv.subringCongr (congrArg Subfield.toSubring (maxRealIF_toSubfield p K))

/-- A `ℚ`-algebra isomorphism between cyclotomic fields restricts to their maximal real
subfields. -/
noncomputable def maximalRealSubfieldEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) :
    ↥(maximalRealSubfield K) ≃+* ↥(maximalRealSubfield L) where
  toFun x := ⟨e x.1, fun φ ↦ by
    have hx := x.2 (φ.comp (e : K →+* L))
    simpa using hx⟩
  invFun y := ⟨e.symm y.1, fun φ ↦ by
    have hy := y.2 (φ.comp (e.symm : L →+* K))
    simpa using hy⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_mul' _ _ := Subtype.ext (map_mul e _ _)
  map_add' _ _ := Subtype.ext (map_add e _ _)

/-- The characters trivial on `Gal(K / K⁺)` are precisely the even characters mod `p`. -/
theorem filter_maxRealIF_eq_even (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦
        ∀ σ ∈ (maxRealIF p K).fixingSubgroup,
          χ (IsCyclotomicExtension.Rat.galEquivZMod p K σ) = 1) =
      Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even) := by
  have : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {p} ℚ K
  ext χ
  rw [Aux.hard_zeta.mem_filter_fixingSubgroup_iff, maxRealIF,
    TauCeti.IsCyclotomicExtension.Rat.mem_intermediateFieldEquivSubgroupChar_fixedField_zpowers_iff,
    MulEquiv.apply_symm_apply, mem_filter]
  simp [DirichletCharacter.Even]

/-- The characters trivial on `Gal(K / K)` are all characters mod `p`. -/
theorem filter_top_eq_univ (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    Finset.univ.filter (fun χ : DirichletCharacter ℂ p ↦
        ∀ σ ∈ (⊤ : IntermediateField ℚ K).fixingSubgroup,
          χ (IsCyclotomicExtension.Rat.galEquivZMod p K σ) = 1) = Finset.univ := by
  ext χ
  simp only [mem_filter, mem_univ, true_and, iff_true]
  intro σ hσ
  have hσ1 : σ = 1 := by
    ext x
    exact hσ ⟨x, trivial⟩
  rw [hσ1, map_one, Units.val_one, map_one]

/-- `|disc ℚ(ζ_p)| = p ^ (p - 2)` for any prime `p`. -/
theorem discr_natAbs_cyclotomic_prime (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    (NumberField.discr K).natAbs = p ^ (p - 2) := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let e : CyclotomicField p ℚ ≃ₐ[ℚ] K := IsCyclotomicExtension.algEquiv {p} ℚ _ _
  rw [← NumberField.discr_eq_discr_of_algEquiv (CyclotomicField p ℚ) e]
  have hC3 := Marcus.T44.C3 p (⊤ : IntermediateField ℚ (CyclotomicField p ℚ))
  have hetop : ↥(⊤ : IntermediateField ℚ (CyclotomicField p ℚ)) ≃ₐ[ℚ] CyclotomicField p ℚ :=
    IntermediateField.topEquiv
  rw [NumberField.discr_eq_discr_of_algEquiv _ hetop] at hC3
  rw [← hC3]
  have hall : ∀ χ : DirichletCharacter ℂ p, χ ∈ Aux.ch7.charGroupX p
      (⊤ : IntermediateField ℚ (CyclotomicField p ℚ)) := by
    intro χ u hu
    obtain ⟨σ, hσ, rfl⟩ := hu
    have hσ1 : σ = 1 := by ext x; exact hσ ⟨x, trivial⟩
    rw [hσ1, map_one, Units.val_one, map_one]
  let eX : Aux.ch7.charGroupX p (⊤ : IntermediateField ℚ (CyclotomicField p ℚ)) ≃
      DirichletCharacter ℂ p :=
    { toFun := Subtype.val
      invFun := fun χ ↦ ⟨χ, hall χ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← finprod_comp_equiv eX.symm]
  simp only [eX, Equiv.coe_fn_symm_mk]
  rw [finprod_eq_prod_of_fintype, ← mul_prod_erase univ _ (mem_univ (1 : DirichletCharacter ℂ p)),
    DirichletCharacter.conductor_one, one_mul]
  have hterm : ∀ χ ∈ univ.erase (1 : DirichletCharacter ℂ p), χ.conductor = p :=
    fun χ hχ ↦ conductor_of_prime_ne_one (ne_of_mem_erase hχ)
  rw [prod_congr rfl hterm, prod_const, card_erase_of_mem (mem_univ _), card_univ,
    ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ p, Nat.totient_prime hp.out]
  congr 1

/-- `|disc ℚ(ζ_p)⁺| = p ^ ((p - 3) / 2)` for any odd prime `p`. -/
theorem discr_natAbs_maximalReal_prime (hodd : p ≠ 2) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    (NumberField.discr ↥(maximalRealSubfield K)).natAbs = p ^ ((p - 3) / 2) := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  have : IsAbelianGalois ℚ (CyclotomicField p ℚ) :=
    IsCyclotomicExtension.isAbelianGalois {p} ℚ _
  let e : CyclotomicField p ℚ ≃ₐ[ℚ] K := IsCyclotomicExtension.algEquiv {p} ℚ _ _
  rw [← NumberField.discr_eq_discr_of_ringEquiv _ (maximalRealSubfieldEquiv e),
    ← NumberField.discr_eq_discr_of_ringEquiv _ (maxRealIFEquiv p (CyclotomicField p ℚ))]
  rw [← Marcus.T44.C3 p (maxRealIF p (CyclotomicField p ℚ))]
  have hmem : ∀ χ : DirichletCharacter ℂ p,
      χ ∈ Aux.ch7.charGroupX p (maxRealIF p (CyclotomicField p ℚ)) ↔ χ.Even := by
    intro χ
    have h := Finset.ext_iff.mp (filter_maxRealIF_eq_even p (CyclotomicField p ℚ)) χ
    simp only [mem_filter, mem_univ, true_and] at h
    rw [← h]
    constructor
    · intro hχ σ hσ; exact hχ _ ⟨σ, hσ, rfl⟩
    · rintro hχ _ ⟨σ, hσ, rfl⟩; exact hχ σ hσ
  rw [finprod_eq_prod_of_fintype,
    ← prod_subtype (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even))
      (fun χ ↦ by simp [hmem])]
  have h1 : (1 : DirichletCharacter ℂ p) ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even) :=
    mem_filter.mpr ⟨mem_univ _, MulChar.one_apply isUnit_one.neg⟩
  rw [← mul_prod_erase _ _ h1, DirichletCharacter.conductor_one, one_mul]
  have hterm : ∀ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).erase 1,
      χ.conductor = p :=
    fun χ hχ ↦ conductor_of_prime_ne_one (ne_of_mem_erase hχ)
  rw [prod_congr rfl hterm, prod_const, card_erase_of_mem h1, card_even_chars hodd]
  have h2 := two_lt_of_ne_two hodd
  congr 1; omega

/-- Basic place and torsion invariants of `K = ℚ(ζ_p)` and `K⁺` for an odd prime `p`. -/
theorem cyclotomic_invariants (hodd : p ≠ 2) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    nrRealPlaces K = 0 ∧
    nrComplexPlaces K = (p - 1) / 2 ∧
    torsionOrder K = 2 * p ∧
    nrRealPlaces ↥(maximalRealSubfield K) = (p - 1) / 2 ∧
    nrComplexPlaces ↥(maximalRealSubfield K) = 0 ∧
    torsionOrder ↥(maximalRealSubfield K) = 2 := by
  have h2 := two_lt_of_ne_two hodd
  let _ := Aux.hard_fermat_unitindex.isCMField (K := K) hodd
  have hrK : nrRealPlaces K = 0 := IsCyclotomicExtension.Rat.nrRealPlaces_eq_zero K h2
  have hcK : nrComplexPlaces K = (p - 1) / 2 := by
    rw [IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two p, Nat.totient_prime hp.out]
  have hwK : torsionOrder K = 2 * p := by
    rw [IsCyclotomicExtension.Rat.torsionOrder_eq (n := p) (K := K),
      ite_eq_right (Nat.not_even_iff_odd.mpr (odd_of_ne_two hodd))]
  have hcKp : nrComplexPlaces ↥(maximalRealSubfield K) = 0 :=
    (nrComplexPlaces_eq_zero_iff (K := ↥(maximalRealSubfield K))).mpr inferInstance
  have hdegKp : Module.finrank ℚ ↥(maximalRealSubfield K) = (p - 1) / 2 := by
    have hmul := Module.finrank_mul_finrank ℚ ↥(maximalRealSubfield K) K
    rw [IsCyclotomicExtension.Rat.finrank p K, Nat.totient_prime hp.out,
      Algebra.IsQuadraticExtension.finrank_eq_two ↥(maximalRealSubfield K) K] at hmul
    omega
  have hrKp : nrRealPlaces ↥(maximalRealSubfield K) = (p - 1) / 2 := by
    have h := card_add_two_mul_card_eq_rank ↥(maximalRealSubfield K)
    rw [hcKp, hdegKp] at h
    omega
  have hwKp : torsionOrder ↥(maximalRealSubfield K) = 2 :=
    TauCeti.NumberField.Units.torsionOrder_eq_two_of_isReal
      (IsTotallyReal.isReal (Classical.arbitrary (InfinitePlace ↥(maximalRealSubfield K))))
  exact ⟨hrK, hcK, hwK, hrKp, hcKp, hwKp⟩

/-- The analytic class number formula for `K = ℚ(ζ_p)` specialized from `T44.C2.c`. -/
theorem acnf_cyclotomic_prime (hodd : p ≠ 2) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    ((((2 * Real.pi) ^ ((p - 1) / 2) * regulator K * classNumber K) /
        ((2 * p : ℕ) * Real.sqrt ((p : ℝ) ^ (p - 2))) : ℝ) : ℂ) =
      ∏ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ.LFunction 1 := by
  have hC2 := Marcus.T44.C2.c p K (⊤ : IntermediateField ℚ K)
  rw [← dedekindZeta_residue_def,
    dedekindZeta_residue_eq_of_ringEquiv (IntermediateField.topEquiv (F := ℚ) (E := K)).toRingEquiv,
    dedekindZeta_residue_def, filter_top_eq_univ p K] at hC2
  obtain ⟨hrK, hcK, hwK, -, -, -⟩ := cyclotomic_invariants p hodd K
  have habs : |(discr K : ℝ)| = (p : ℝ) ^ (p - 2) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, discr_natAbs_cyclotomic_prime p K]
    push_cast; rfl
  rw [hrK, hcK, hwK, habs, pow_zero, one_mul] at hC2
  rw [hC2]
  refine prod_congr (by ext; simp) fun χ hχ ↦ ?_
  exact LFunction_primitiveCharacter_one_of_prime (ne_of_mem_erase hχ)

/-- The analytic class number formula for `K⁺ = ℚ(ζ_p)⁺` specialized from `T44.C2.c`. -/
theorem acnf_maximalReal_prime (hodd : p ≠ 2) (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    (((2 ^ ((p - 1) / 2) * regulator ↥(maximalRealSubfield K) *
        classNumber ↥(maximalRealSubfield K)) /
        (2 * Real.sqrt ((p : ℝ) ^ ((p - 3) / 2))) : ℝ) : ℂ) =
      ∏ χ ∈ (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).erase 1, χ.LFunction 1 := by
  have hC2 := Marcus.T44.C2.c p K (maxRealIF p K)
  rw [← dedekindZeta_residue_def,
    dedekindZeta_residue_eq_of_ringEquiv (maxRealIFEquiv p K),
    dedekindZeta_residue_def, filter_maxRealIF_eq_even p K] at hC2
  obtain ⟨-, -, -, hrKp, hcKp, hwKp⟩ := cyclotomic_invariants p hodd K
  have habs : |(discr ↥(maximalRealSubfield K) : ℝ)| = (p : ℝ) ^ ((p - 3) / 2) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, discr_natAbs_maximalReal_prime p hodd K]
    push_cast; rfl
  rw [hrKp, hcKp, hwKp, habs, pow_zero, mul_one] at hC2
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) from by norm_num] at hC2
  rw [hC2]
  refine prod_congr (by ext; simp) fun χ hχ ↦ ?_
  exact LFunction_primitiveCharacter_one_of_prime (ne_of_mem_erase hχ)

/-- The ratio of the two analytic class number formulas isolates the product over odd characters. -/
theorem ratio_acnf_eq_prod_odd (hodd : p ≠ 2) (K : Type) [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] :
    ((Real.pi ^ ((p - 1) / 2) * (2 : ℝ) ^ ((p - 3) / 2) *
        ((classNumber K / classNumber ↥(maximalRealSubfield K) : ℕ) : ℝ)) /
        ((p : ℝ) * (Real.sqrt p) ^ ((p - 1) / 2)) : ℂ) =
      ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd), χ.LFunction 1 := by
  have hK := acnf_cyclotomic_prime p hodd K
  have hKp := acnf_maximalReal_prime p hodd K
  obtain ⟨hcm, -, -, hreg⟩ := Marcus.X50.unitIndex p hodd K
  have hdvd := Marcus.X50.classNumber_dvd p hodd K
  -- Split `univ.erase 1` into even (`≠ 1`) and odd characters.
  have hsplit : (univ : Finset (DirichletCharacter ℂ p)).erase 1 =
      (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).erase 1 ∪
        univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd) := by
    ext χ
    simp only [mem_erase, mem_union, mem_filter, mem_univ, and_true, true_and]
    constructor
    · intro hne
      rcases χ.even_or_odd with he | ho
      · exact Or.inl ⟨hne, he⟩
      · exact Or.inr ho
    · rintro (⟨hne, _⟩ | ho)
      · exact hne
      · intro h1
        have : χ (-1) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
        rw [ho] at this; norm_num at this
  have hdisj : Disjoint ((univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Even)).erase 1)
      (univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd)) := by
    rw [Finset.disjoint_left]
    intro χ he ho
    have h1 : χ (-1) = 1 := (mem_filter.mp (mem_of_mem_erase he)).2
    have h2 : χ (-1) = -1 := (mem_filter.mp ho).2
    rw [h1] at h2; norm_num at h2
  rw [hsplit, prod_union hdisj, ← hKp] at hK
  -- Cancel the nonzero real LHS of `hKp`.
  have h2 := two_lt_of_ne_two hodd
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hsqrtp_pos : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hregKp_pos : 0 < regulator ↥(maximalRealSubfield K) := regulator_pos _
  have hclKp_pos : (0 : ℝ) < classNumber ↥(maximalRealSubfield K) :=
    Nat.cast_pos.mpr (classNumber_pos _)
  have hs1 : Real.sqrt ((p : ℝ) ^ ((p - 3) / 2)) ≠ 0 :=
    (Real.sqrt_pos.mpr (pow_pos hp_pos _)).ne'
  have hs2 : (Real.sqrt p) ^ ((p - 1) / 2) ≠ 0 := pow_ne_zero _ hsqrtp_pos.ne'
  have hLHS_ne : ((((2 ^ ((p - 1) / 2) * regulator ↥(maximalRealSubfield K) *
      classNumber ↥(maximalRealSubfield K)) /
      (2 * Real.sqrt ((p : ℝ) ^ ((p - 3) / 2))) : ℝ) : ℂ)) ≠ 0 := by
    rw [ne_eq, ofReal_eq_zero]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) hregKp_pos.ne') hclKp_pos.ne')
      (mul_ne_zero two_ne_zero hs1)
  apply mul_left_cancel₀ hLHS_ne
  rw [← hK]
  -- Simplify the real identity before casting to `ℂ`.
  have hrel : (classNumber K : ℝ) =
      (classNumber ↥(maximalRealSubfield K) : ℝ) *
        ((classNumber K / classNumber ↥(maximalRealSubfield K) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
  have hregK : regulator K = (2 : ℝ) ^ ((p - 3) / 2) * regulator ↥(maximalRealSubfield K) := by
    have := (div_eq_iff hregKp_pos.ne').mp hreg
    linarith
  have hexp : (p - 3) / 2 + (p - 1) / 2 = p - 2 := by
    have := Nat.odd_iff.mp (odd_of_ne_two hodd); omega
  have hsqrt_pow_nat : ∀ k : ℕ, Real.sqrt ((p : ℝ) ^ k) = (Real.sqrt p) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hp_pos.le _), ih, pow_succ]
  have hsqrt_pow : Real.sqrt ((p : ℝ) ^ ((p - 3) / 2)) * (Real.sqrt p) ^ ((p - 1) / 2) =
      Real.sqrt ((p : ℝ) ^ (p - 2)) := by
    rw [hsqrt_pow_nat, hsqrt_pow_nat, ← pow_add, hexp]
  have h2pi : (2 * Real.pi) ^ ((p - 1) / 2) = 2 ^ ((p - 1) / 2) * Real.pi ^ ((p - 1) / 2) :=
    mul_pow _ _ _
  have hLHS_real :
      (2 ^ ((p - 1) / 2) * regulator ↥(maximalRealSubfield K) *
        classNumber ↥(maximalRealSubfield K)) /
        (2 * Real.sqrt ((p : ℝ) ^ ((p - 3) / 2))) *
      ((Real.pi ^ ((p - 1) / 2) * (2 : ℝ) ^ ((p - 3) / 2) *
        ((classNumber K / classNumber ↥(maximalRealSubfield K) : ℕ) : ℝ)) /
        ((p : ℝ) * (Real.sqrt p) ^ ((p - 1) / 2))) =
      ((2 * Real.pi) ^ ((p - 1) / 2) * regulator K * classNumber K) /
        ((2 * p : ℕ) * Real.sqrt ((p : ℝ) ^ (p - 2))) := by
    rw [h2pi, hregK, hrel, ← hsqrt_pow]
    push_cast
    field_simp
  rw [← hLHS_real]
  push_cast
  rfl

/-- Evaluating `∏_{χ odd} L(1, χ)` via Theorem 46(b) and the product of odd Gauss sums. -/
theorem prod_odd_LFunction_one (hodd : p ≠ 2) :
    ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd), χ.LFunction 1 =
      (Real.pi : ℂ) ^ ((p - 1) / 2) / (Real.sqrt p : ℂ) ^ ((p - 1) / 2) *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
          (-(χ.generalizedBernoulli 1)) := by
  have h1lt : 1 < p := hp.out.one_lt
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let O := univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd)
  -- Express each `L(1, χ)` as `(π / p) * (-I * τ(χ)) * (-B_{1, χ⁻¹})`.
  have hterm : ∀ χ ∈ O, χ.LFunction 1 =
      (Real.pi : ℂ) / p * (-I * gaussSum χ ZMod.stdAddChar) *
        (-(χ⁻¹.generalizedBernoulli 1)) := by
    intro χ hχ
    have hχodd : χ.Odd := (mem_filter.mp hχ).2
    have hχne1 : χ ≠ 1 := by
      intro h1
      have : χ (-1) = 1 := by rw [h1]; exact MulChar.one_apply isUnit_one.neg
      rw [hχodd] at this; norm_num at this
    have hχinv_ne1 : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχne1
    have hT46 := Marcus.T46.b h1lt χ (isPrimitive_of_prime_ne_one hχne1) hχodd
    rw [← Aux.hard_zeta.gaussSum_eq_sum_Icc χ h1lt] at hT46
    have hB : ∑ x ∈ Icc 1 (p - 1), conj (χ x) * (x : ℂ) =
        (p : ℂ) * χ⁻¹.generalizedBernoulli 1 := by
      rw [DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hχinv_ne1]
      rw [Aux.hard_zeta.sum_zmod_eq_sum_Icc _ (by rw [MulChar.map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      rw [starRingEnd_apply, MulChar.star_apply', ZMod.val_natCast_of_lt (by omega)]
    rw [hT46, hB]
    field_simp
  rw [prod_congr rfl hterm, prod_mul_distrib, prod_mul_distrib, prod_const, card_odd_chars hodd,
    prod_neg_I_mul_gaussSum_odd hodd]
  -- Reindex `χ ↦ χ⁻¹` in the final product over `O`.
  have hreindex : ∏ χ ∈ O, -(χ⁻¹.generalizedBernoulli 1) =
      ∏ χ ∈ O, -(χ.generalizedBernoulli 1) := by
    refine Finset.prod_nbij' Inv.inv Inv.inv ?_ ?_ ?_ ?_ ?_
    · intro χ hχ; rw [mem_filter] at hχ ⊢
      exact ⟨mem_univ _, by rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hχ.2, inv_neg, inv_one]⟩
    · intro χ hχ; rw [mem_filter] at hχ ⊢
      exact ⟨mem_univ _, by rw [DirichletCharacter.Odd, MulChar.inv_apply_eq_inv', hχ.2, inv_neg, inv_one]⟩
    · intro χ _; exact inv_inv χ
    · intro χ _; exact inv_inv χ
    · intro _ _; rfl
  rw [hreindex]
  have hsq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), ofReal_natCast]
  have hsp : (Real.sqrt p : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos)).ne'
  rw [div_pow]
  congr 1
  rw [show (p : ℂ) ^ ((p - 1) / 2) = (Real.sqrt p : ℂ) ^ ((p - 1) / 2) *
      (Real.sqrt p : ℂ) ^ ((p - 1) / 2) by rw [← mul_pow, hsq]]
  field_simp

end CyclotomicInvariants

end Aux.hard_x50

open Aux.hard_x50 in
/-- **`X50` (ii)** — Marcus, Exercise 7.35 (p. 155): Kummer's relative class number formula.
For an odd prime `p` and `K = ℚ(ζ_p)` with maximal real subfield `K⁺`, let `h⁻ = h(K) / h(K⁺)`.
Then `h(K) = h(K⁺) · h⁻`, and
`h⁻ = Q w ∏_{χ odd} (-½ B_{1,χ}) = 2p ∏_{χ odd} (-1/(2p) ∑_{x=1}^{p-1} χ(x) x)`,
where `Q = 1` is the unit index and `w = 2p` is the number of roots of unity in `K`. -/
theorem X50.relativeClassNumber (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2)
    (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {p} ℚ K] :
    letI := Aux.hard_fermat_unitindex.isCMField (K := K) hodd
    NumberField.classNumber K =
      NumberField.classNumber ↥(maximalRealSubfield K) *
        (NumberField.classNumber K / NumberField.classNumber ↥(maximalRealSubfield K)) ∧
    ((NumberField.classNumber K / NumberField.classNumber ↥(maximalRealSubfield K) : ℕ) : ℂ) =
      (NumberField.IsCMField.indexRealUnits K : ℂ) * (NumberField.Units.torsionOrder K : ℂ) *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
          (-(1 / 2 : ℂ) * χ.generalizedBernoulli 1) ∧
    ((NumberField.classNumber K / NumberField.classNumber ↥(maximalRealSubfield K) : ℕ) : ℂ) =
      (2 * p : ℂ) *
        ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
          (-(1 / (2 * p : ℂ)) * ∑ x ∈ Icc 1 (p - 1), χ x * (x : ℂ)) := by
  let _ := Aux.hard_fermat_unitindex.isCMField (K := K) hodd
  have hdvd := Marcus.X50.classNumber_dvd p hodd K
  obtain ⟨_, _, hQ, _⟩ := Marcus.X50.unitIndex p hodd K
  obtain ⟨-, -, hwK, -, -, -⟩ := cyclotomic_invariants p hodd K
  have h1 := ratio_acnf_eq_prod_odd p hodd K
  rw [prod_odd_LFunction_one p hodd] at h1
  -- Cancel `(π / √p)^{(p-1)/2}`.
  have h2 := two_lt_of_ne_two hodd
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsp : (Real.sqrt p : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos)).ne'
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmain : ((classNumber K / classNumber ↥(maximalRealSubfield K) : ℕ) : ℂ) =
      (2 * p : ℂ) * ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
        (-(1 / 2 : ℂ) * χ.generalizedBernoulli 1) := by
    have hprod_half : ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
        (-(1 / 2 : ℂ) * χ.generalizedBernoulli 1) =
        (1 / 2 : ℂ) ^ ((p - 1) / 2) *
          ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
            (-(χ.generalizedBernoulli 1)) := by
      rw [← card_odd_chars (p := p) hodd, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun χ _ ↦ by ring
    rw [hprod_half]
    have hpow2 : (2 : ℂ) ^ ((p - 1) / 2) = 2 * (2 : ℂ) ^ ((p - 3) / 2) := by
      rw [← pow_succ']
      congr 1
      have := Nat.odd_iff.mp (odd_of_ne_two hodd)
      omega
    have h1' : (Real.pi : ℂ) ^ ((p - 1) / 2) / (Real.sqrt p : ℂ) ^ ((p - 1) / 2) *
        ((2 : ℂ) ^ ((p - 3) / 2) *
          ((classNumber K / classNumber ↥(maximalRealSubfield K) : ℕ) : ℂ) / (p : ℂ)) =
        (Real.pi : ℂ) ^ ((p - 1) / 2) / (Real.sqrt p : ℂ) ^ ((p - 1) / 2) *
          ∏ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ p ↦ χ.Odd),
            (-(χ.generalizedBernoulli 1)) := by
      rw [← h1]
      push_cast
      ring
    have hcancel := mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ hpi) (pow_ne_zero _ hsp)) h1'
    rw [← hcancel, one_div, inv_pow, hpow2]
    have h2p0 : (2 : ℂ) ^ ((p - 3) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp
  refine ⟨(Nat.mul_div_cancel' hdvd).symm, ?_, ?_⟩
  · rw [hmain, hQ, hwK]
    push_cast; ring
  · rw [hmain]
    congr 1
    refine prod_congr rfl fun χ hχ ↦ ?_
    have hχodd : χ.Odd := (mem_filter.mp hχ).2
    have hχne1 : χ ≠ 1 := by
      intro h1'
      have : χ (-1) = 1 := by rw [h1']; exact MulChar.one_apply isUnit_one.neg
      rw [hχodd] at this; norm_num at this
    have hB : ∑ x ∈ Icc 1 (p - 1), χ x * (x : ℂ) = (p : ℂ) * χ.generalizedBernoulli 1 := by
      rw [DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hχne1,
        Aux.hard_zeta.sum_zmod_eq_sum_Icc _ (by rw [MulChar.map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Icc] at hx
      rw [ZMod.val_natCast_of_lt (by omega)]
    rw [hB]
    field_simp

end Marcus
