import Mathlib
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.KroneckerWeber

/-!
# Marcus, Chapter 4 — the Kronecker–Weber theorem (Exercises 4.29–4.38)

TauCeti proves the theorem for number fields in `Type`. We first move an arbitrary number field
to a `ℚ`-isomorphic copy in `Type` (a simple extension `AdjoinRoot (minpoly ℚ α)` given by a
primitive element), so that the statement below holds in every universe.
-/

namespace Marcus

namespace Aux.ch4

/-- A number field is `ℚ`-isomorphic to a field living in `Type`, namely the simple extension
of `ℚ` cut out by the minimal polynomial of a primitive element. -/
theorem exists_algEquiv_type (K : Type*) [Field K] [NumberField K] :
    ∃ α : K, ∃ _ : Fact (Irreducible (minpoly ℚ α)),
      Nonempty (AdjoinRoot (minpoly ℚ α) ≃ₐ[ℚ] K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
  refine ⟨α, ⟨minpoly.irreducible hint⟩, ⟨?_⟩⟩
  exact (IntermediateField.adjoinRootEquivAdjoin ℚ hint).trans
    ((IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv)

end Aux.ch4

/-- **`X33`** — Marcus, Exercises 4.29–4.38 (pp. 86–90).
Kronecker–Weber: a number field `K` that is Galois over `ℚ` with commutative Galois group has
a `ℚ`-algebra embedding into the cyclotomic field `ℚ(ζ_m)` for some `m ≠ 0`. -/
theorem X33 (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]
    [IsMulCommutative (K ≃ₐ[ℚ] K)] :
    ∃ m : ℕ, m ≠ 0 ∧ Nonempty (K →ₐ[ℚ] CyclotomicField m ℚ) := by
  obtain ⟨α, hirr, ⟨e⟩⟩ := Aux.ch4.exists_algEquiv_type K
  -- Transport the hypotheses to the copy `K'` of `K` living in `Type`.
  set K' := AdjoinRoot (minpoly ℚ α)
  have : FiniteDimensional ℚ K' := LinearEquiv.finiteDimensional e.symm.toLinearEquiv
  have : NumberField K' := ⟨⟩
  have : IsGalois ℚ K' := (AlgEquiv.transfer_galois e).mpr inferInstance
  have : IsMulCommutative (K' ≃ₐ[ℚ] K') :=
    ⟨⟨fun a b => (AlgEquiv.autCongr e).injective (by
      simp only [map_mul]
      exact (IsMulCommutative.is_comm (M := K ≃ₐ[ℚ] K)).comm _ _)⟩⟩
  have : IsAbelianGalois ℚ K' := ⟨⟩
  obtain ⟨m, hm, ⟨φ⟩⟩ := TauCeti.ClassFieldTheory.kroneckerWeber K'
  exact ⟨m, hm, ⟨φ.comp e.symm.toAlgHom⟩⟩

end Marcus
