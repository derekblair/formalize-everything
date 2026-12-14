import Humphreys.Ch7.ChevalleyBasis25_2
import TauCeti.Algebra.Lie.Weights.Root.IntegralLattice
import TauCeti.Algebra.Lie.Weights.Diagonalizable

open LieAlgebra LieAlgebra.IsKilling LieModule LieSubalgebra TauCeti
namespace HumphreysCh7

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
  {σ τ : L ≃ₗ⁅K⁆ L} {x y : Weight K H L → L}

/-- Identify two pinnings by the Serre presentation. -/
private theorem match_simple (b : (rootSystem H).Base)
    (hx : IsChevalleySystem σ x) (hy : IsChevalleySystem τ y) :
    ∃ g : L ≃ₗ⁅K⁆ L, (∀ h : H, g h = h) ∧ ∀ v, τ (g v) = g (σ v) := by
  classical
  let a (i : b.support) : Weight K H L := i.val
  have ha (i : b.support) : (a i).IsNonZero := H.isNonZero_coe_root i.val
  have pos {z : Weight K H L → L} (hz : IsSl2System z) (i : b.support) :
      z (a i) ∈ rootSpace H (a i : H → K) := hz.mem_rootSpace _
  have neg {z : Weight K H L → L} (hz : IsSl2System z) (i : b.support) :
      z (-(a i)) ∈ rootSpace H (-(a i : H → K)) := by
    simpa only [Weight.coe_neg] using hz.mem_rootSpace (-(a i))
  have triple {z : Weight K H L → L} (hz : IsSl2System z) (i : b.support) :
      IsSl2Triple (((rootSystem H).coroot i : H) : L) (z (a i)) (z (-(a i))) :=
    hz.isSl2Triple _ (ha i)
  let sx := hx.toIsSl2System
  let sy := hy.toIsSl2System
  let X := serreLiftEquiv (isSerreSystem_coroot b (triple sx) (pos sx) (neg sx))
    (lieSpan_range_union_eq_top_of_mem_rootSpace b _ _ (triple sx) (pos sx) (neg sx))
  let Y := serreLiftEquiv (isSerreSystem_coroot b (triple sy) (pos sy) (neg sy))
    (lieSpan_range_union_eq_top_of_mem_rootSpace b _ _ (triple sy) (pos sy) (neg sy))
  let g := X.symm.trans Y
  have ge (i : b.support) : g (x (a i)) = y (a i) := by simp [g,X,Y]
  have gf (i : b.support) : g (x (-a i)) = y (-a i) := by simp [g,X,Y]
  have gh (i : b.support) : g (((rootSystem H).coroot i : H) : L) =
      (((rootSystem H).coroot i : H) : L) := by simp [g,X,Y]
  refine ⟨g,?_,?_⟩
  · obtain ⟨B, -, hB⟩ := exists_basis_of_base b
    have span : H.toSubmodule =
        Submodule.span K (Set.range fun i : b.support => (((rootSystem H).coroot i : H) : L)) := by
      simpa [funext hB] using B.coe_cartan_eq_span
    intro h
    have hh : (h : L) ∈ H.toSubmodule := h.property
    rw [span] at hh
    generalize (h : L) = v at *
    induction hh using Submodule.span_induction with
    | mem _ he => obtain ⟨i,rfl⟩ := he; exact gh i
    | zero => simp
    | add _ _ _ _ hu hv => rw [map_add,hu,hv]
    | smul _ _ _ hu => rw [map_smul,hu]
  · have eq : (g.trans τ).trans g.symm = σ := by
      apply Humphreys14_3.chevalleyInvolution_unique_of_base b _ _ (pos sx) (neg sx)
        (fun i => sx.lie_neg _ (ha i))
      · intro i
        simp only [LieEquiv.trans_apply, ge, hy.map_root, map_neg, ← gf, LieEquiv.symm_apply_apply]
      · intro i
        simp only [LieEquiv.trans_apply, gf, hy.map_root, neg_neg, map_neg, ← ge,
          LieEquiv.symm_apply_apply]
      · exact fun i => hx.map_root _
      · intro i
        rw [hx.map_root,neg_neg]
    intro v
    rw [← eq]
    simp

/-- Exercise 25.5. For a fixed splitting Cartan the integral forms are
isomorphic. The two root systems need not use the same pinning or involution. -/
theorem integral_form_independent (hx : IsChevalleySystem σ x) (hy : IsChevalleySystem τ y) :
    Nonempty (hx.chevalleyLieLattice ≃ₗ⁅ℤ⁆ hy.chevalleyLieLattice) := by
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  obtain ⟨g,gh,gi⟩ := match_simple b hx hy
  have hz : IsChevalleySystem τ (fun α => g (x α)) := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro α
      apply (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul (L := L)).mpr
      intro h
      have e := congrArg g (lie_eq_smul_of_mem_rootSpace (hx.toIsSl2System.mem_rootSpace α) h)
      rw [LieSubalgebra.coe_bracket_of_module,g.map_lie,gh,map_smul] at e
      exact e
    · intro α ha
      rw [← g.map_lie,hx.toIsSl2System.lie_neg α ha,gh]
    · intro α ha
      rw [hx.toIsSl2System.eq_zero_of_isZero α ha,map_zero]
    · intro α
      rw [gi,hx.map_root,map_neg]
  let G := g.toLinearEquiv.restrictScalars ℤ
  have eq : Submodule.map G.toLinearMap hx.chevalleyLieLattice.toSubmodule =
      hy.chevalleyLieLattice.toSubmodule := by
    rw [hx.chevalleyLieLattice_toSubmodule,hy.chevalleyLieLattice_toSubmodule]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap,rootCorootSpan_le_iff]
      constructor
      · intro α
        change g (x α) ∈ rootCorootSpan y
        rcases hy.eq_or_eq_neg hz α with e|e
        · rw [e]; exact rootVector_mem_rootCorootSpan _ _
        · rw [e]; exact Submodule.neg_mem _ (rootVector_mem_rootCorootSpan _ _)
      · intro α
        change g (coroot α : L) ∈ rootCorootSpan y
        rw [gh]
        exact coroot_mem_rootCorootSpan _ _
    · rw [rootCorootSpan_le_iff]
      constructor
      · intro α
        rcases hy.eq_or_eq_neg hz α with e|e
        · exact ⟨x α,rootVector_mem_rootCorootSpan _ _,e⟩
        · exact ⟨-x α, Submodule.neg_mem _ (rootVector_mem_rootCorootSpan _ _),
            (map_neg g _).trans (by rw [e,neg_neg])⟩
      · exact fun α => ⟨_, coroot_mem_rootCorootSpan x α,gh _⟩
  refine ⟨{ G.ofSubmodules _ _ eq with map_lie' := ?_ }⟩
  intro a c
  apply Subtype.ext
  exact g.map_lie (a : L) (c : L)

end HumphreysCh7
