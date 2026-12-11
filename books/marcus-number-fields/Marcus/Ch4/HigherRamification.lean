import Mathlib
import TauCeti.RingTheory.Ideal.RamificationGroup
import TauCeti.RingTheory.DedekindDomain.Different
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Exponent
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Tame
import TauCeti.NumberTheory.NumberField.LocalGlobal.Different.Wild
import TauCeti.NumberTheory.NumberField.LocalGlobal.RamificationGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.LocalField.Solvable

/-!
# Marcus, Chapter 4 — higher ramification groups and the different

The ramification groups `V_m(Q|P)` (`C4.D5`) are TauCeti's `Ideal.ramificationGroup`. Hilbert's
formula for the exponent of `Q` in the different (`X30`), the solvability of the inertia group
(part of `X31`) and the bounds for the different exponent (`X32`) are derived from TauCeti's
global and local-global results.

Marcus writes `Q^k ∥ diff(S|R)`; here `diff(S|R)` is Mathlib's `differentIdeal (𝓞 K) (𝓞 L)` and
the exact exponent is `multiplicity Q (differentIdeal (𝓞 K) (𝓞 L))`.
-/

open NumberField IsDedekindDomain
open scoped AdicCompletionExtension

namespace Marcus.Aux.ch4

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] in
/-- A natural number is zero in `𝓞 K ⧸ P` exactly when the rational prime under `P` divides
it. -/
theorem natCast_quot_eq_zero_iff (p : ℕ) (P : Ideal (𝓞 K)) [P.LiesOver (Ideal.span {(p : ℤ)})]
    (n : ℕ) : ((n : 𝓞 K ⧸ P) = 0 ↔ p ∣ n) := by
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
  have hn : (n : 𝓞 K) = algebraMap ℤ (𝓞 K) (n : ℤ) := by simp
  rw [hn, ← Ideal.mem_comap, ← Ideal.under_def,
    ← Ideal.LiesOver.over (P := P) (p := Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton,
    Int.natCast_dvd_natCast]

/-- In an extension of Dedekind domains, the exponent of `w` in the principal ideal of a nonzero
element of the base is `e(w|v)` times the exponent of `v`. -/
theorem multiplicity_span_algebraMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [IsDedekindDomain S] [FaithfulSMul R S]
    (v : HeightOneSpectrum R) (w : HeightOneSpectrum S) [w.asIdeal.LiesOver v.asIdeal]
    {x : R} (hx : x ≠ 0) :
    multiplicity w.asIdeal (Ideal.span {algebraMap R S x}) =
      w.asIdeal.ramificationIdx R * multiplicity v.asIdeal (Ideal.span {x}) := by
  replace hx : Ideal.span {x} ≠ ⊥ := by simp [hx]
  refine multiplicity_eq_of_emultiplicity_eq_some ?_
  rw [← Set.image_singleton, ← Ideal.map_span,
    ← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
    Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul hx v.irreducible w.irreducible w.ne_bot,
    Nat.cast_mul, (FiniteMultiplicity.of_prime_left v.prime hx).emultiplicity_eq_multiplicity]

end Marcus.Aux.ch4

namespace Marcus

open Marcus.Aux.ch4

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

omit [NumberField K] [NumberField L] in
/-- **`C4.D5`** — Marcus, Chapter 4, higher ramification groups (p. 83).
`σ ∈ V_m(Q|P)` exactly when `σ(α) ≡ α (mod Q^(m+1))` for every `α ∈ 𝓞 L`, and `V_0 = E(Q|P)`. -/
theorem C4.D5 (Q : Ideal (𝓞 L)) (m : ℕ) :
    (∀ σ : L ≃ₐ[K] L, σ ∈ Q.ramificationGroup (L ≃ₐ[K] L) m ↔
        ∀ α : 𝓞 L, Ideal.Quotient.mk (Q ^ (m + 1)) (σ • α) =
          Ideal.Quotient.mk (Q ^ (m + 1)) α) ∧
      Q.ramificationGroup (L ≃ₐ[K] L) 0 = Q.inertia (L ≃ₐ[K] L) := by
  refine ⟨fun σ => ?_, Ideal.ramificationGroup_zero Q⟩
  simp only [Ideal.mem_ramificationGroup_iff, Ideal.Quotient.eq]

attribute [local instance] FractionRing.liftAlgebra in
/-- **`X30`** (Hilbert's formula) — Marcus, Exercises 4.18–4.22 (pp. 83–85).
For `L/K` Galois and a nonzero prime `Q` of `𝓞 L`, the exact power of `Q` dividing the different
`diff(𝓞 L | 𝓞 K)` is `k = Σ_{m ≥ 0} (|V_m| - 1)`. -/
theorem X30.a [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Q ^ (∑ᶠ m : ℕ, (Nat.card (Q.ramificationGroup (L ≃ₐ[K] L) m) - 1)) ∣
        differentIdeal (𝓞 K) (𝓞 L) ∧
      ¬ Q ^ (∑ᶠ m : ℕ, (Nat.card (Q.ramificationGroup (L ≃ₐ[K] L) m) - 1) + 1) ∣
        differentIdeal (𝓞 K) (𝓞 L) := by
  have h := HeightOneSpectrum.multiplicity_differentIdeal_eq_finsum_card_ramificationGroup_sub_one
    (K := K) (w := (⟨Q, inferInstance, hQ⟩ : HeightOneSpectrum (𝓞 L)))
  rw [← h]
  refine ⟨pow_multiplicity_dvd _ _, ?_⟩
  exact (FiniteMultiplicity.of_not_isUnit (mt Ideal.isUnit_iff.mp (Ideal.IsPrime.ne_top ‹_›))
    differentIdeal_ne_bot).not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)

attribute [local instance] FractionRing.liftAlgebra in
/-- **`X30`** (tame and wild criteria) — Marcus, Exercises 4.18–4.22 (pp. 83–85).
Let `Q | P | p` with `e = e(Q|P)` and `k` the exponent of `Q` in the different. Then `p ∤ e` iff
`V_1 = 1`, and `V_1 = 1` iff `k = e - 1`; if `p ∣ e` then `k ≥ e`. -/
theorem X30.b [IsGalois K L] (p : ℕ) [hp : Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P] :
    (¬ p ∣ Q.ramificationIdx (𝓞 K) ↔ Q.ramificationGroup (L ≃ₐ[K] L) 1 = ⊥) ∧
      (Q.ramificationGroup (L ≃ₐ[K] L) 1 = ⊥ ↔
        multiplicity Q (differentIdeal (𝓞 K) (𝓞 L)) = Q.ramificationIdx (𝓞 K) - 1) ∧
      (p ∣ Q.ramificationIdx (𝓞 K) →
        Q.ramificationIdx (𝓞 K) ≤ multiplicity Q (differentIdeal (𝓞 K) (𝓞 L))) := by
  have hspan : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan P
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP⟩
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, inferInstance, hQ⟩
  have : w.asIdeal.LiesOver v.asIdeal := ‹Q.LiesOver P›
  have h1 := HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_natCast_ramificationIdx_ne_zero v w
  have h2 := HeightOneSpectrum.ramificationGroup_one_eq_bot_iff_multiplicity_differentIdeal_eq v w
  refine ⟨(natCast_quot_eq_zero_iff p P _).not.symm.trans h1.symm, h2, fun hpe => ?_⟩
  exact (TauCeti.ramificationIdx_le_multiplicity_differentIdeal_iff (𝓞 K) hP Q).mpr
    (Or.inr ((natCast_quot_eq_zero_iff p P _).mpr hpe))

/-- **`X31`** (solvability part) — Marcus, Exercises 4.23–4.25 (pp. 84–85).
For `L/K` Galois, the inertia group `E = V_0` of a nonzero prime `Q` of `𝓞 L` is solvable. -/
theorem X31 [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    Group.IsSolvable (Q.inertia (L ≃ₐ[K] L)) := by
  have hQ : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField L)
  have hP : Q.under (𝓞 K) ≠ ⊥ := by
    intro h
    exact hQ (Ideal.eq_bot_of_under_eq_bot h)
  let v : HeightOneSpectrum (𝓞 K) := ⟨Q.under (𝓞 K), inferInstance, hP⟩
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, inferInstance, hQ⟩
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let f := (HeightOneSpectrum.decompositionHom v w).comp
    (Subgroup.inclusion (Ideal.inertia_le_stabilizer Q))
  have hf : Function.Injective f :=
    (HeightOneSpectrum.decompositionHom_injective v w).comp (Subgroup.inclusion_injective _)
  exact Group.isSolvable_of_isSolvable_injective hf

attribute [local instance] FractionRing.liftAlgebra in
/-- **`X32`** (general form) — Marcus, Exercises 4.26–4.28 (pp. 85–86).
For a nonzero prime `Q | P` with `e = e(Q|P)`, the exponent `k` of `Q` in the different satisfies
`e - 1 ≤ k ≤ e - 1 + e · v_P(e)`, where `v_P(e)` is the exponent of `P` in `e 𝓞 K`. -/
theorem X32.a (P : Ideal (𝓞 K)) [P.IsMaximal] (hP : P ≠ ⊥) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver P] :
    Q.ramificationIdx (𝓞 K) - 1 ≤ multiplicity Q (differentIdeal (𝓞 K) (𝓞 L)) ∧
      multiplicity Q (differentIdeal (𝓞 K) (𝓞 L)) ≤
        Q.ramificationIdx (𝓞 K) - 1 +
          Q.ramificationIdx (𝓞 K) *
            multiplicity P (Ideal.span {((Q.ramificationIdx (𝓞 K) : ℕ) : 𝓞 K)}) := by
  have hQ : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hP Q
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP⟩
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, inferInstance, hQ⟩
  have : w.asIdeal.LiesOver v.asIdeal := ‹Q.LiesOver P›
  refine ⟨TauCeti.ramificationIdx_sub_one_le_multiplicity_differentIdeal (𝓞 K) Q, ?_⟩
  have hup :=
    HeightOneSpectrum.multiplicity_differentIdeal_le_ramificationIdx_sub_one_add_multiplicity_span
      v w
  have he : ((Q.ramificationIdx (𝓞 K) : ℕ) : 𝓞 K) ≠ 0 := by
    exact_mod_cast (Ideal.ramificationIdx_pos (𝓞 K) Q).ne'
  have hmul := multiplicity_span_algebraMap v w he
  rw [map_natCast] at hmul
  exact hup.trans_eq (by rw [← hmul])

attribute [local instance] FractionRing.liftAlgebra in
/-- **`X32`** (Marcus's bound) — Marcus, Exercises 4.26–4.28 (pp. 85–86).
If `Q | P | p` and `P` is unramified over `p` (e.g. `K = ℚ`), the exponent `k` of `Q` in the
different satisfies `e - 1 ≤ k ≤ e - 1 + e · v_p(e)` for `e = e(Q|P)`. -/
theorem X32.b (p : ℕ) [hp : Fact p.Prime] (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] (hPp : P.ramificationIdx ℤ = 1) (Q : Ideal (𝓞 L))
    [Q.IsMaximal] [Q.LiesOver P] :
    Q.ramificationIdx (𝓞 K) - 1 ≤ multiplicity Q (differentIdeal (𝓞 K) (𝓞 L)) ∧
      multiplicity Q (differentIdeal (𝓞 K) (𝓞 L)) ≤
        Q.ramificationIdx (𝓞 K) - 1 +
          Q.ramificationIdx (𝓞 K) * multiplicity p (Q.ramificationIdx (𝓞 K)) := by
  have hspan : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.out.ne_zero
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hspan P
  obtain ⟨hlow, hup⟩ := X32.a P hP Q
  refine ⟨hlow, hup.trans_eq ?_⟩
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out))
  let u : HeightOneSpectrum ℤ := ⟨Ideal.span {(p : ℤ)}, hprime, hspan⟩
  let v : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hP⟩
  have : v.asIdeal.LiesOver u.asIdeal := ‹P.LiesOver (Ideal.span {(p : ℤ)})›
  have he : ((Q.ramificationIdx (𝓞 K) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (Ideal.ramificationIdx_pos (𝓞 K) Q).ne'
  have hmul := multiplicity_span_algebraMap u v he
  rw [map_natCast] at hmul
  change multiplicity P _ = P.ramificationIdx ℤ * multiplicity (Ideal.span {(p : ℤ)}) _ at hmul
  rw [hmul, hPp, one_mul, Ideal.multiplicity_span_eq_multiplicity, Int.natCast_multiplicity]

end Marcus
