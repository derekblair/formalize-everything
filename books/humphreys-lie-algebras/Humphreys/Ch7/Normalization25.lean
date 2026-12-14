import Humphreys.Ch7.RootStrings25

/-! Exercise 25.2. Apply to the off-diagonal eigenvectors of §1.2 for the
diagonal Cartan. Use the simple coroots of Exercise 14.7 as diagonal part.
The square equation below computes the rescaling on each positive root
line. Take the negative of its involution image on the opposite line. -/
namespace HumphreysCh7
open LieAlgebra LieAlgebra.IsKilling LieModule
variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [IsTriangularizable K H L]

theorem normalize_classical (b : (rootSystem H).Base) (u : H.root → L)
    (hu : ∀ α : H.root, u α ∈ rootSpace H (α : H → K)) (hn : ∀ α, u α ≠ 0) :
    ∃ (ω : L ≃ₗ⁅K⁆ L) (x : Weight K H L → L) (hx : TauCeti.IsChevalleySystem ω x)
      (c : H.root → K),
      (∀ α : H.root, c α ≠ 0 ∧
        (hx.rootSimpleCorootBasis b (.inl α) : L) = c α • u α ∧
        x (-(α : Weight K H L)) = -(c α • ω (u α)) ∧
        c α ^ 2 • ⁅u α, -ω (u α)⁆ = (coroot (α : Weight K H L) : L)) ∧
      ∀ i : b.support, (hx.rootSimpleCorootBasis b (.inr i) : L) =
        (coroot (i : Weight K H L) : L) := by
  obtain ⟨ω,x,hx⟩ := Humphreys25_2.exists_isChevalleySystem (H := H)
  have nz (α : H.root) : (α : Weight K H L).IsNonZero := by
    exact (Finset.mem_filter.mp α.property).2
  have line (α : H.root) : ∃ c : K, c • u α = x α := by
    apply Submodule.mem_span_singleton.mp
    rw [← toSubmodule_rootSpace_eq_span _ (nz α) _ (hn α) (hu α)]
    exact hx.toIsSl2System.mem_rootSpace _
  choose c hc using line
  refine ⟨ω,x,hx,c,fun α => ⟨?_,by simp [hc],?_,?_⟩,fun i => by simp⟩
  · intro e
    exact hx.toIsSl2System.ne_zero _ (nz α) (by rw [← hc, e, zero_smul])
  · rw [← map_smul, hc, hx.map_root, neg_neg]
  · rw [sq, ← smul_smul, ← lie_smul, ← smul_lie, smul_neg, ← map_smul,
      hc, hx.map_root, neg_neg, hx.toIsSl2System.lie_neg _ (nz α)]

end HumphreysCh7
