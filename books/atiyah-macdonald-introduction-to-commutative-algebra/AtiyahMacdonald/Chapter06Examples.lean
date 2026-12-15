module

public import AtiyahMacdonald.Chapter06Exercises
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.LinearAlgebra.Dimension.Finite

public section

namespace AtiyahMacdonald.Chapter06

open TopologicalSpace PrimeSpectrum TrivSqZeroExt

/-- Exercise 8. A square-zero ideal of infinite dimension is invisible on the spectrum. -/
theorem exercise08Converse :
    NoetherianSpace (PrimeSpectrum (TrivSqZeroExt ℚ (ℕ →₀ ℚ))) ∧
      ¬IsNoetherianRing (TrivSqZeroExt ℚ (ℕ →₀ ℚ)) := by
  let V := ℕ →₀ ℚ
  let R := TrivSqZeroExt ℚ V
  let f : R →+* ℚ := (fstHom ℚ ℚ V).toRingHom
  have hf : Function.Surjective f := fun x ↦ ⟨inl x, rfl⟩
  constructor
  · apply noetherianSpace_of_surjective (comap f) (continuous_comap f)
    rw [← Set.range_eq_univ, range_comap_of_surjective _ _ hf, zeroLocus_eq_univ_iff]
    intro x hx
    have he := (mem_kerIdeal_iff_inr ℚ V x).mp hx
    rw [he]
    exact mem_nilradical.mpr ⟨2, by rw [pow_two, inr_mul_inr]⟩
  · intro h
    have : RingHomSurjective f := ⟨hf⟩
    let g : (kerIdeal ℚ V) →ₛₗ[f] V :=
      { toFun := fun x ↦ x.val.snd
        map_add' := fun _ _ ↦ rfl
        map_smul' := by
          intro r x
          change (r * x.val).snd = r.fst • x.val.snd
          have hx : x.val.fst = 0 := x.property
          rw [snd_mul, hx, MulOpposite.op_zero, zero_smul, add_zero] }
    have hg : Function.Surjective g := fun v ↦ ⟨⟨inr v, rfl⟩, rfl⟩
    have := isNoetherian_of_surjective g (LinearMap.range_eq_top.mpr hg)
    have hv : Module.Finite ℚ (ℕ →₀ ℚ) := inferInstance
    rcases Module.finite_finsupp_self_iff.mp hv with hq | hn
    · exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)
    · exact Infinite.not_finite hn

/-- In a product of fields, x times its pointwise pseudoinverse acts as
the identity on x. Comparable primes therefore coincide. -/
private theorem productPrimes {p q : PrimeSpectrum (ℕ → ℚ)} (h : p ≤ q) : p = q := by
  apply le_antisymm h
  intro x hx
  have he : x * (1 - x * x⁻¹) = 0 := by
    ext i
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, Pi.inv_apply, Pi.zero_apply]
    by_cases hi : x i = 0 <;> simp [hi]
  rcases p.isPrime.mem_or_mem (he.symm ▸ p.asIdeal.zero_mem : x * (1 - x * x⁻¹) ∈ p.asIdeal)
    with hx' | hy
  · exact hx'
  · have hone := q.asIdeal.add_mem (h hy) (q.asIdeal.mul_mem_right x⁻¹ hx)
    rw [sub_add_cancel] at hone
    exact (q.isPrime.ne_top (q.asIdeal.eq_top_iff_one.mpr hone)).elim

/-- Exercise 12. Evaluation gives infinitely many distinct primes, whereas
every irreducible closed set is a singleton. -/
theorem exercise12Converse :
    WellFoundedGT (PrimeSpectrum (ℕ → ℚ)) ∧ ¬NoetherianSpace (PrimeSpectrum (ℕ → ℚ)) := by
  constructor
  · exact wellFoundedGT_iff_monotone_chain_condition.mpr fun c ↦
      ⟨0, fun _ h ↦ productPrimes (c.monotone h)⟩
  intro h
  obtain ⟨⟨S, hs, hc, hi, he⟩, _⟩ := exercise07 (PrimeSpectrum (ℕ → ℚ))
  have hf : (Set.univ : Set (PrimeSpectrum (ℕ → ℚ))).Finite := by
    rw [he]
    apply hs.sUnion
    intro t ht
    rw [← (hi t ht).closure_genericPoint (hc t ht)]
    apply (Set.finite_singleton _).subset
    exact fun x hx ↦ (productPrimes ((le_iff_mem_closure _ x).mpr hx)).symm
  let e : ℕ → PrimeSpectrum (ℕ → ℚ) :=
    fun n ↦ ⟨RingHom.ker (Pi.evalRingHom (fun _ : ℕ ↦ ℚ) n), RingHom.ker_isPrime _⟩
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra ne
    let x : ℕ → ℚ := fun k ↦ if k = j then 1 else 0
    have hx : x ∈ (e i).asIdeal := show x i = 0 by simp [x, ne]
    rw [hij] at hx
    exact one_ne_zero (by simpa [x] using (show x j = 0 from hx) : (1 : ℚ) = 0)
  have := Set.finite_univ_iff.mp hf
  exact Infinite.not_finite (Finite.of_injective e hinj)

end AtiyahMacdonald.Chapter06
