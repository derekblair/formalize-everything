module
public import AtiyahMacdonald.CompletionsIdeals
@[expose] public section
noncomputable section
namespace AtiyahMacdonald.Completions
open Polynomial
variable {R : Type*} [CommRing R] (I : Ideal R)
local notation "S" => AdicCompletion I R
local notation "ι" => algebraMap R S
local notation "J" => I.map ι

abbrev relations := I.map (algebraMap R (reesAlgebra I))
abbrev Gr := reesAlgebra I ⧸ relations I

def reesMap : reesAlgebra I →+* reesAlgebra J where
  toFun p := ⟨p.val.map ι, fun n => by
    rw [coeff_map, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (p.property n)⟩
  map_zero' := Subtype.ext (Polynomial.map_zero _)
  map_one' := Subtype.ext (Polynomial.map_one _)
  map_add' p q := Subtype.ext (Polynomial.map_add ι)
  map_mul' p q := Subtype.ext (Polynomial.map_mul ι)

theorem proposition10_22_i [IsNoetherianRing R] : IsNoetherianRing (Gr I) :=
  isNoetherianRing_of_surjective _ _ (Ideal.Quotient.mk (relations I)) Ideal.Quotient.mk_surjective

/-- The comparison is coefficientwise, hence preserves each homogeneous degree. -/
theorem proposition10_22_ii [IsNoetherianRing R] :
    ∃ e : Gr I ≃+* Gr J, ∀ p : reesAlgebra I,
      e (Ideal.Quotient.mk (relations I) p) = Ideal.Quotient.mk (relations J) (reesMap I p) := by
  let f := (Ideal.Quotient.mk (relations J)).comp (reesMap I)
  have ker : relations I = RingHom.ker f := by
    ext p
    rw [RingHom.mem_ker, show f p = _ from rfl, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    rw [mem_map_algebraMap_reesAlgebra_iff, mem_map_algebraMap_reesAlgebra_iff]
    exact forall_congr' fun n => by
      change _ ↔ (p.val.map ι).coeff n ∈ J ^ (n+1)
      rw [coeff_map, reflectPower]
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk _ p ∈ f.range
    rw [reesAlgebra.as_sum_support p, map_sum]
    apply f.range.sum_mem
    intro n _
    obtain ⟨x, hx, e⟩ := (proposition10_15 I n).2.2.2.2.1 _ (p.property n)
    refine ⟨⟨monomial n x, reesAlgebra.monomial_mem.mpr hx⟩, ?_⟩
    symm
    apply Ideal.Quotient.eq.mpr
    rw [mem_map_algebraMap_reesAlgebra_iff]
    intro k
    change (monomial n (p.val.coeff n) - (monomial n x).map ι).coeff k ∈ J ^ (k+1)
    rw [Polynomial.map_monomial, ← map_sub, coeff_monomial]
    split
    · subst k; exact e
    · exact zero_mem _
  exact ⟨(Ideal.quotEquivOfEq ker).trans (f.quotientKerEquivOfSurjective surj),
    fun p => RingHom.quotientKerEquivOfSurjective_apply_mk surj p⟩

end AtiyahMacdonald.Completions
