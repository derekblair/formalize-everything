import Mathlib
import TauCeti.NumberTheory.RamificationInertia.HilbertTheory.Compositum
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Marcus, Chapter 4 — subfields of `ℚ(ζ_p)` and quadratic reciprocity

Theorem 30 (splitting of `q` in the degree-`d` subfield of `ℚ(ζ_p)`), its corollary (the
quadratic reciprocity law with both supplementary laws) and Exercise 4.4 (Jacobi reciprocity).

"`q` splits completely in `F`" is Marcus's definition (Chapter 3): `q` has `[F : ℚ]` distinct
primes above it in `𝓞 F`.
-/

open NumberField
open scoped Pointwise

namespace Marcus

namespace Aux.ch4

/-- The premise of Theorem 30 is satisfiable: for `d ∣ p - 1` the cyclotomic field `ℚ(ζ_p)`
has exactly one subfield of degree `d` over `ℚ`. -/
theorem existsUnique_finrank_eq_of_dvd (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K]
    [NumberField K] [IsCyclotomicExtension {p} ℚ K] {d : ℕ} (hd : d ∣ p - 1) :
    ∃! F : IntermediateField ℚ K, Module.finrank ℚ F = d := by
  classical
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set e := IsCyclotomicExtension.Rat.galEquivZMod p K
  have hcyc : IsCyclic (K ≃ₐ[ℚ] K) := e.symm.isCyclic.mp inferInstance
  have hcardU : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  -- the subgroup of `d`-th powers of `(ℤ/p)ˣ` has index `d`
  let R : Subgroup (ZMod p)ˣ := (powMonoidHom d : (ZMod p)ˣ →* (ZMod p)ˣ).range
  have hRcard : Nat.card R = (p - 1) / d := by
    rw [IsCyclic.card_powMonoidHom_range, hcardU, Nat.gcd_eq_right hd]
  have hRindex : R.index = d := by
    have h := R.card_mul_index
    rw [hRcard, hcardU] at h
    have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
    have hd0 : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd hp1 hd)
      (Nat.pos_of_dvd_of_pos hd hp1)
    have hdd : (p - 1) / d * d = p - 1 := Nat.div_mul_cancel hd
    exact Nat.eq_of_mul_eq_mul_left hd0 (h.trans hdd.symm)
  have hfin : ∀ F : IntermediateField ℚ K, Module.finrank ℚ F = F.fixingSubgroup.index :=
    fun F => IntermediateField.finrank_eq_fixingSubgroup_index K F
  refine ⟨IntermediateField.fixedField (R.comap (e : (K ≃ₐ[ℚ] K) →* (ZMod p)ˣ)), ?_, ?_⟩
  · dsimp only
    rw [hfin, IntermediateField.fixingSubgroup_fixedField,
      Subgroup.index_comap_of_surjective (f := (e : (K ≃ₐ[ℚ] K) →* (ZMod p)ˣ)) _ e.surjective,
      hRindex]
  · intro F hF
    rw [← IsGalois.fixedField_fixingSubgroup F]
    congr 1
    rw [IsCyclic.subgroup_eq_iff_index_eq, ← hfin, hF,
      Subgroup.index_comap_of_surjective (f := (e : (K ≃ₐ[ℚ] K) →* (ZMod p)ˣ)) _ e.surjective,
      hRindex]

end Aux.ch4

/-- **`T30`** — Marcus, Theorem 30 (p. 72).
Let `K = ℚ(ζ_p)` with `p` prime, `d ∣ p - 1`, and `F ⊆ K` a subfield of degree `d` over `ℚ`.
A prime `q ≠ p` splits completely in `F` (it has `[F : ℚ]` primes above it in `𝓞 F`) exactly
when `q` is a `d`-th power modulo `p`. -/
theorem T30 (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {d : ℕ} (hd : d ∣ p - 1) (F : IntermediateField ℚ K)
    (hF : Module.finrank ℚ F = d) (q : ℕ) [hq : Fact q.Prime] (hqp : q ≠ p) :
    (Ideal.primesOver (Ideal.span {(q : ℤ)}) (𝓞 F)).ncard = Module.finrank ℚ F ↔
      ∃ x : ZMod p, x ^ d = q := by
  classical
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  have : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨H, rfl⟩ : ∃ H : Subgroup (K ≃ₐ[ℚ] K), IntermediateField.fixedField H = F :=
    ⟨F.fixingSubgroup, IsGalois.fixedField_fixingSubgroup F⟩
  have : (Ideal.span {(q : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime q
  -- complete splitting in `F = K ^ H` means every decomposition group above `q` lies in `H`
  rw [← NumberField.RingOfIntegers.rank (IntermediateField.fixedField H),
    Ideal.ncard_primesOver_eq_finrank_iff_forall_stabilizer_le_of_isIntegralClosure
      (A := ℤ) (K := ℚ) (M := K) (B := 𝓞 K) H (𝓞 (IntermediateField.fixedField H))
      (Ideal.span {(q : ℤ)})]
  have hcop : q.Coprime p := (Nat.coprime_primes hq.out hp.out).mpr hqp
  set e := IsCyclotomicExtension.Rat.galEquivZMod p K
  set u := ZMod.unitOfCoprime q hcop
  -- each decomposition group above `q` corresponds to `⟨q⟩ ≤ (ℤ/p)ˣ`
  have hD : ∀ Q ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K),
      (MulAction.stabilizer (K ≃ₐ[ℚ] K) Q ≤ H ↔ Subgroup.zpowers u ≤ e.mapSubgroup H) := by
    rintro Q ⟨hQp, hQo⟩
    have : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {(q : ℤ)})
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_stabilizer p K q Q hcop]
    exact (e.mapSubgroup.le_iff_le).symm
  have step1 : (∀ Q ∈ (Ideal.span {(q : ℤ)}).primesOver (𝓞 K),
      MulAction.stabilizer (K ≃ₐ[ℚ] K) Q ≤ H) ↔ Subgroup.zpowers u ≤ e.mapSubgroup H := by
    refine ⟨fun h => ?_, fun h Q hQ => (hD Q hQ).mpr h⟩
    obtain ⟨⟨Q, hQ1, hQ2⟩⟩ := (Ideal.span {(q : ℤ)}).nonempty_primesOver (S := 𝓞 K)
    exact (hD Q ⟨hQ1, hQ2⟩).mp (h Q ⟨hQ1, hQ2⟩)
  -- in the cyclic group `(ℤ/p)ˣ`, compare orders
  rw [step1, IsCyclic.subgroup_le_iff_card_dvd, Nat.card_zpowers]
  have hcardG : Nat.card (K ≃ₐ[ℚ] K) = p - 1 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, ZMod.card_units]
  have hindex : H.index = d := by
    rw [← hF, IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField]
  have hcardH : Nat.card (e.mapSubgroup H) = (p - 1) / d := by
    rw [MulEquiv.mapSubgroup_apply,
      Subgroup.card_map_of_injective (f := (e : (K ≃ₐ[ℚ] K) →* (ZMod p)ˣ)) e.injective, ← hcardG,
      ← H.card_mul_index, hindex]
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h
        have := hp.out.two_le
        rw [zero_dvd_iff] at hd
        omega
      · exact h
    exact (Nat.mul_div_cancel _ hd0).symm
  rw [hcardH, orderOf_dvd_iff_pow_eq_one, Units.ext_iff, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, Units.val_one]
  -- Euler's criterion in `ℤ/p`
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp h).symm
  have hcardZ : Nat.card (ZMod p) = p := Nat.card_zmod p
  rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one (by rwa [hcardZ]) hq0,
    hcardZ]

namespace Aux.ch4

/-- For odd `n`, `χ₈ n = (-1) ^ ((n ^ 2 - 1) / 8)`. -/
theorem χ₈_nat_eq_neg_one_pow {n : ℕ} (hn : n % 2 = 1) :
    ZMod.χ₈ n = (-1) ^ ((n ^ 2 - 1) / 8) := by
  have hr : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  obtain ⟨k, r, hk, rfl⟩ : ∃ k r, r = n % 8 ∧ n = 8 * k + r := ⟨n / 8, n % 8, rfl, by omega⟩
  have hsq : (8 * k + r) ^ 2 - 1 = 8 * (8 * k ^ 2 + 2 * k * r) + (r ^ 2 - 1) := by
    have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ (by omega)
    zify [this, Nat.one_le_pow 2 (8 * k + r) (by omega)]
    ring
  have hev : Even (8 * k ^ 2 + 2 * k * r) := ⟨4 * k ^ 2 + k * r, by ring⟩
  rw [ZMod.χ₈_nat_eq_if_mod_eight, hsq, Nat.mul_add_div (by norm_num), pow_add,
    hev.neg_one_pow, one_mul]
  have hr' : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by omega
  rcases hr' with rfl | rfl | rfl | rfl <;> simp <;> omega

end Aux.ch4

/-- **`T30.C`** — Marcus, Corollary to Theorem 30 (p. 73): the quadratic reciprocity law.
For odd primes `p, q`: `(p*/q) = (q/p)` with `p* = (-1)^((p-1)/2) p` (for `p = q` both
sides vanish, so distinctness is not needed). -/
theorem T30.C.a (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q ((-1) ^ ((p - 1) / 2) * p) = legendreSym p q := by
  have hp1 : (p - 1) / 2 = p / 2 := by
    have := (Fact.out : p.Prime).eq_one_or_self_of_dvd 2
    have : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
    omega
  have hq1 : q % 2 = 1 := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two hq)
  rw [legendreSym.mul, show legendreSym q ((-1) ^ ((p - 1) / 2)) =
      legendreSym q (-1) ^ ((p - 1) / 2) from map_pow (legendreSym.hom q) _ _,
    legendreSym.at_neg_one hq, ZMod.χ₄_eq_neg_one_pow hq1,
    legendreSym.quadratic_reciprocity' hp hq, hp1, ← pow_mul, ← mul_assoc, ← pow_add,
    mul_comm (q / 2) (p / 2), ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **`T30.C`** — Marcus, Corollary to Theorem 30 (p. 73), product form:
`(p/q)(q/p) = (-1)^(((p-1)/2)((q-1)/2))` for distinct odd primes `p, q`. -/
theorem T30.C.b (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hp : p ≠ 2) (hq : q ≠ 2)
    (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1) ^ ((p - 1) / 2 * ((q - 1) / 2)) := by
  have hp1 : (p - 1) / 2 = p / 2 := by
    have : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
    omega
  have hq1 : (q - 1) / 2 = q / 2 := by
    have : q % 2 = 1 := Nat.odd_iff.mp ((Fact.out : q.Prime).odd_of_ne_two hq)
    omega
  rw [hp1, hq1]
  exact legendreSym.quadratic_reciprocity hp hq hpq

/-- **`T30.C`** — Marcus, Corollary to Theorem 30 (p. 73), first supplementary law:
`(-1/p) = (-1)^((p-1)/2)` for an odd prime `p`. -/
theorem T30.C.c (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = (-1) ^ ((p - 1) / 2) := by
  have hp1 : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow hp1]
  congr 1
  omega

/-- **`T30.C`** — Marcus, Corollary to Theorem 30 (p. 73), second supplementary law:
`(2/p) = (-1)^((p^2-1)/8)` for an odd prime `p`. -/
theorem T30.C.d (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1) ^ ((p ^ 2 - 1) / 8) := by
  have hp1 : p % 2 = 1 := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp)
  rw [legendreSym.at_two hp, Aux.ch4.χ₈_nat_eq_neg_one_pow hp1]

/-- **`X26`** — Marcus, Exercise 4.4 (pp. 80–81).
Jacobi reciprocity: for odd positive coprime `m, n`,
`(m/n)(n/m) = (-1)^(((m-1)/2)((n-1)/2))` (Jacobi symbols). -/
theorem X26 (m n : ℕ) (hm : Odd m) (hn : Odd n) (hmn : Nat.Coprime m n) :
    jacobiSym m n * jacobiSym n m = (-1) ^ ((m - 1) / 2 * ((n - 1) / 2)) := by
  have hm1 : (m - 1) / 2 = m / 2 := by have := Nat.odd_iff.mp hm; omega
  have hn1 : (n - 1) / 2 = n / 2 := by have := Nat.odd_iff.mp hn; omega
  have hsq : jacobiSym n m ^ 2 = 1 := by
    apply jacobiSym.sq_one
    rw [Int.gcd_natCast_natCast]
    exact hmn.symm
  rw [jacobiSym.quadratic_reciprocity hm hn, mul_assoc, ← sq, hsq, mul_one, hm1, hn1]

end Marcus
