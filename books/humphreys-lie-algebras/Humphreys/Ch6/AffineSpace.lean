module
public import Mathlib.Algebra.MvPolynomial.Funext
public section

/-! # Appendix to §23. The Zariski topology on affine space

Use the closed-set definitions on p. 133. Arbitrary systems of equations
are allowed, including the empty system. -/

namespace HumphreysCh6
open MvPolynomial
variable {σ K : Type*} [Field K] [Infinite K]

def vanishingSet (S : Set (MvPolynomial σ K)) : Set (σ → K) :=
  {x | ∀ p ∈ S, eval x p = 0}

theorem appendix_23_lemma (S T : Set (MvPolynomial σ K))
    (h : vanishingSet S ∪ vanishingSet T = Set.univ) :
    vanishingSet S = Set.univ ∨ vanishingSet T = Set.univ := by
  by_contra! hn
  obtain ⟨x, hx⟩ := show ∃ x, x ∉ vanishingSet S from not_forall.mp (mt Set.eq_univ_of_forall hn.1)
  obtain ⟨y, hy⟩ := show ∃ y, y ∉ vanishingSet T from not_forall.mp (mt Set.eq_univ_of_forall hn.2)
  simp only [vanishingSet, Set.mem_ofPred_eq, not_forall] at hx hy
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  have hz : p * q = 0 := by
    apply MvPolynomial.funext
    intro z
    have hm : z ∈ vanishingSet S ∪ vanishingSet T := h.symm ▸ Set.mem_univ z
    rw [map_mul, map_zero]
    exact mul_eq_zero.mpr (hm.imp (fun hs => hs p hp) (fun ht => ht q hq))
  rcases mul_eq_zero.mp hz with rfl | rfl
  · exact hpx (map_zero _)
  · exact hqy (map_zero _)

/-- Every closed set containing a nonempty open set is the entire space. -/
theorem appendix_23_corollary (S T : Set (MvPolynomial σ K))
    (hne : ((vanishingSet S)ᶜ).Nonempty) (h : (vanishingSet S)ᶜ ⊆ vanishingSet T) :
    vanishingSet T = Set.univ := by
  have cover : vanishingSet S ∪ vanishingSet T = Set.univ :=
    Set.eq_univ_of_forall fun x => or_iff_not_imp_left.mpr fun hx => h hx
  exact (appendix_23_lemma S T cover).resolve_left fun he =>
    hne.elim fun x hx => hx (he.symm ▸ Set.mem_univ x)

end HumphreysCh6
