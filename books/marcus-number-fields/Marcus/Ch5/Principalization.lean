import Mathlib

/-!
# Marcus, Chapter 5 — powers of ideals and a principalizing extension (`T35.C2`)

For a nonzero ideal `I` of `𝓞 K`, the power `I ^ h` (`h` the class number) is principal.
Adjoining to `K` an `h`-th root `βᵢ` of a generator `aᵢ` of `Iᵢ ^ h`, for one representative `Iᵢ`
of each ideal class, gives a finite extension `L` in which `Iᵢ 𝓞 L = (βᵢ)` (two ideals with equal
`h`-th powers are equal in a Dedekind domain), hence every extended ideal is principal.
-/

open NumberField Module Polynomial
open scoped nonZeroDivisors

namespace Marcus

namespace Aux.ch5

/-- In a Dedekind domain, an ideal is determined by its `n`-th power (`n ≠ 0`). -/
theorem ideal_eq_of_pow_eq {S : Type*} [CommRing S] [IsDedekindDomain S] {J J' : Ideal S}
    {n : ℕ} (hn : n ≠ 0) (h : J ^ n = J' ^ n) : J = J' := by
  apply le_antisymm
  · rw [← Ideal.dvd_iff_le]
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn).mp (by rw [h])
  · rw [← Ideal.dvd_iff_le]
    exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hn).mp (by rw [h])

/-- In a Dedekind domain, if `(x) J` is principal for some `x ≠ 0`, then `J` is principal. -/
theorem isPrincipal_of_span_singleton_mul {S : Type*} [CommRing S] [IsDedekindDomain S]
    {x : S} (hx : x ≠ 0) {J : Ideal S} (h : (Ideal.span {x} * J).IsPrincipal) :
    J.IsPrincipal := by
  obtain ⟨z, hz⟩ := (Submodule.isPrincipal_iff _).mp h
  have hzmem : z ∈ Ideal.span {x} * J := by
    rw [hz]; exact Submodule.mem_span_singleton_self z
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp (Ideal.mul_le_left hzmem)
  refine (Submodule.isPrincipal_iff _).mpr ⟨w, ?_⟩
  change J = Ideal.span {w}
  have hx' : Ideal.span {x} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  apply mul_left_cancel₀ hx'
  rw [Ideal.span_singleton_mul_span_singleton, mul_comm x w]
  exact hz

end Aux.ch5

universe u

variable (K : Type u) [Field K] [NumberField K]

/-- **`T35.C2`** — Marcus, Theorem 35, Corollary 2 (p. 92).
For every nonzero ideal `I` of `𝓞 K`, some power `I ^ k` with `1 ≤ k ≤ h` (`h` the class number)
is principal; and there is a finite extension `L` of `K` (a number field) such that `I 𝓞 L` is
principal for every ideal `I` of `𝓞 K`. -/
theorem T35.C2 :
    (∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ classNumber K ∧ (I ^ k).IsPrincipal) ∧
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (_ : FiniteDimensional K L),
      ∀ I : Ideal (𝓞 K), (I.map (algebraMap (𝓞 K) (𝓞 L))).IsPrincipal := by
  classical
  have hpow : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → (I ^ classNumber K).IsPrincipal := by
    intro I hI
    have hI' := mem_nonZeroDivisors_of_ne_zero hI
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _)]
    have : ClassGroup.mk0 (⟨I, hI'⟩ ^ classNumber K) = 1 := by
      rw [map_pow, classNumber, pow_card_eq_one]
    rwa [SubmonoidClass.mk_pow] at this
  refine ⟨fun I hI => ⟨classNumber K, classNumber_pos K, le_rfl, hpow I hI⟩, ?_⟩
  have hh : 0 < classNumber K := classNumber_pos K
  -- a representative of each ideal class, and a generator of its `h`-th power
  choose I hI using fun c : ClassGroup (𝓞 K) => ClassGroup.mk0_surjective c
  choose a ha using fun c : ClassGroup (𝓞 K) =>
    (Submodule.isPrincipal_iff _).mp (hpow _ (nonZeroDivisors.coe_ne_zero (I c)))
  -- `h`-th roots of the generators, in an algebraic closure of `K`
  choose β hβ using fun c : ClassGroup (𝓞 K) =>
    IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (a c)) hh
  let F : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K (Set.range β)
  have : FiniteDimensional K F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField F := NumberField.of_module_finite K F
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  let βF : ClassGroup (𝓞 K) → F := fun c => ⟨β c, IntermediateField.subset_adjoin K _ ⟨c, rfl⟩⟩
  have hβF : ∀ c, βF c ^ classNumber K = algebraMap K F (a c) := by
    intro c
    apply Subtype.ext
    simp [βF, hβ c]
  have hβint : ∀ c, IsIntegral ℤ (βF c) := by
    intro c
    refine IsIntegral.of_pow hh ?_
    rw [hβF]
    exact (RingOfIntegers.isIntegral_coe (a c)).algebraMap
  let b : ClassGroup (𝓞 K) → 𝓞 F := fun c => ⟨βF c, hβint c⟩
  have hb_pow : ∀ c, b c ^ classNumber K = algebraMap (𝓞 K) (𝓞 F) (a c) := by
    intro c
    apply RingOfIntegers.coe_injective
    rw [map_pow]
    exact hβF c
  have hmapspan : ∀ x : 𝓞 K, (Ideal.span {x}).map (algebraMap (𝓞 K) (𝓞 F)) =
      Ideal.span {algebraMap (𝓞 K) (𝓞 F) x} := by
    intro x
    rw [Ideal.map_span, Set.image_singleton]
  have hIc : ∀ c, (I c : Ideal (𝓞 K)).map (algebraMap (𝓞 K) (𝓞 F)) = Ideal.span {b c} := by
    intro c
    apply Aux.ch5.ideal_eq_of_pow_eq hh.ne'
    rw [← Ideal.map_pow, ha c, hmapspan, Ideal.span_singleton_pow, hb_pow]
  intro J
  by_cases hJ : J = ⊥
  · rw [hJ, Ideal.map_bot]
    exact bot_isPrincipal
  have hJ' := mem_nonZeroDivisors_of_ne_zero hJ
  obtain ⟨x, y, hx, -, hxy⟩ :=
    ClassGroup.mk0_eq_mk0_iff.mp (hI (ClassGroup.mk0 ⟨J, hJ'⟩)).symm
  have hmap := congrArg (Ideal.map (algebraMap (𝓞 K) (𝓞 F))) hxy
  simp only [Ideal.map_mul, hmapspan, hIc, Ideal.span_singleton_mul_span_singleton] at hmap
  have hx' : algebraMap (𝓞 K) (𝓞 F) x ≠ 0 :=
    (map_ne_zero_iff _ (RingOfIntegers.algebraMap.injective K F)).mpr hx
  exact Aux.ch5.isPrincipal_of_span_singleton_mul hx'
    ((Submodule.isPrincipal_iff _).mpr ⟨_, hmap⟩)

end Marcus
