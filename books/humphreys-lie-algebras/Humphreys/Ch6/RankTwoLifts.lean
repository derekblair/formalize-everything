import Humphreys.Ch6.RankTwo

/-! # Exercise 23.2. Central lifts in a chart of fundamental weights -/
namespace HumphreysCh6
open TauCeti LieAlgebra
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {L : Type*} [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem H).Base)
local notation "S" => _root_.SymmetricAlgebra K H
local notation "ι₀" => _root_.SymmetricAlgebra.ι K H
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The coordinates u, v are the Killing duals of a pair of fundamental
weights. Specify their simple reflections and use that those reflections
generate W. Both explicit polynomials lift with the indicated degree bounds. -/
theorem exercise_23_2_central {a : K} {m : ℕ} (h : RankTwoType a m)
    (s t : S →ₐ[K] S) (u v : H)
    (basis : Submodule.span K ({u,v} : Set H) = ⊤)
    (su : s (ι₀ u) = -ι₀ u + a • ι₀ v) (sv : s (ι₀ v) = ι₀ v)
    (tu : t (ι₀ u) = ι₀ u) (tv : t (ι₀ v) = ι₀ u - ι₀ v)
    (simple : ∀ f : S, f ∈ linearInvariants H ↔ s f = f ∧ t f = f) :
    ∃ (z : K) (p q : Subalgebra.center K U), IsPrimitiveRoot z m ∧
      p.val ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L 2 ∧
      q.val ∈ TauCeti.UniversalEnvelopingAlgebra.pbwFiltration K L m ∧
      hcProjectionLinear b p = (ι₀ u - (1+z) • ι₀ v) * (-ι₀ u + (1+z⁻¹) • ι₀ v) ∧
      hcProjectionLinear b q = (ι₀ u - (1+z) • ι₀ v)^m + (-ι₀ u + (1+z⁻¹) • ι₀ v)^m := by
  let B := Algebra.adjoin K ({ι₀ u,ι₀ v} : Set S)
  have hall : ⊤ ≤ B := by
    rw [← _root_.SymmetricAlgebra.adjoin_range_ι]
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    have hx : x ∈ Submodule.span K ({u,v} : Set H) := by rw [basis]; trivial
    change ι₀ x ∈ B
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · exact Algebra.subset_adjoin (by simp)
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact Algebra.subset_adjoin (by simp)
    | zero => rw [map_zero]; exact B.zero_mem
    | add _ _ _ _ hu hv => rw [map_add]; exact B.add_mem hu hv
    | smul c _ _ hu => rw [map_smul]; exact B.smul_mem hu c
  obtain ⟨z,hz,hg⟩ := exercise_23_2 h s t (ι₀ u) (ι₀ v) su sv tu tv
  have he : linearInvariants H = Algebra.adjoin K
      ({ι₀ (u - (1+z) • v) * ι₀ (-u + (1+z⁻¹) • v),
        (ι₀ (u - (1+z) • v))^m + (ι₀ (-u + (1+z⁻¹) • v))^m} : Set S) := by
    simp only [map_add,map_sub,map_neg,map_smul]
    exact SetLike.ext fun f => (simple f).trans (hg f (hall trivial))
  obtain ⟨p,q,hp,hq,ep,eq⟩ := exercise_23_2_lifts b _ _ he
  simp only [map_add,map_sub,map_neg,map_smul] at ep eq
  exact ⟨z,p,q,hz,hp,hq,ep,eq⟩
end HumphreysCh6
