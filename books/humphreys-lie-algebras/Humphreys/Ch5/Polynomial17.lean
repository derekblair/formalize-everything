import Humphreys.Ch5.Enveloping17
import TauCeti.Data.Finsupp.Order

/-! # Lemma 17.4A. The truncated PBW recursion

Use curried maps. Operators on all polynomials represent their restrictions
to degree ≤ m. The three conditions inspect only these restrictions because
the second bounds the degree of each inner evaluation in the third.
-/
noncomputable section
namespace HumphreysCh5
open MvPolynomial
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F L I : Type*} [Field F] [LieRing L] [LieAlgebra F L] [LinearOrder I]
variable (b : Module.Basis I F L)
local notation "S" => MvPolynomial I F
local notation "P" => restrictTotalDegree I F
local notation "Op" => L →ₗ[F] S →ₗ[F] S

structure Truncated (m : ℕ) (g : Op) : Prop where
  ordered : ∀ i (σ : I →₀ ℕ), σ.degree ≤ m → (∀ j ∈ σ.support, i ≤ j) →
    g (b i) (monomial σ 1) = X i * monomial σ 1
  leading : ∀ d, d ≤ m → ∀ x p, p ∈ P d → g x p - b.constr F X x * p ∈ P d
  comm : ∀ d, d < m → ∀ x y p, p ∈ P d →
    g x (g y p) = g y (g x p) + g ⁅x,y⁆ p

private theorem canonical (m : ℕ) : Truncated b m b.pbwPolynomialRep.toLinearMap where
  ordered _ _ _ h := b.pbwPolynomialRep_basis_monomial_of_le 1 h
  leading _ _ x _ hp := b.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree x hp
  comm d hd x y p hp := by
    have h := DFunLike.congr_fun (b.pbwPolynomialRep.map_lie x y) p
    change b.pbwPolynomialRep ⁅x,y⁆ p = b.pbwPolynomialRep x (b.pbwPolynomialRep y p) -
      b.pbwPolynomialRep y (b.pbwPolynomialRep x p) at h
    exact (sub_eq_iff_eq_add'.mp h.symm)

private theorem agree {m n : ℕ} {g f : Op} (hg : Truncated b m g) (hf : Truncated b n f)
    (d : ℕ) (hm : d ≤ m) (hn : d ≤ n) (x : L) (p : S) (hp : p ∈ P d) :
    g x p = f x p := by
  induction d generalizing x p with
  | zero =>
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← Submodule.mem_bot F]
    refine b.apply_mem_of_monomial_degree_le (g-f) ⊥ 0 (fun i σ hσ => ?_) x hp
    have hs : σ = 0 := (Finsupp.degree_eq_zero_iff σ).mp (Nat.eq_zero_of_le_zero hσ)
    subst σ
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.mem_bot, sub_eq_zero,
      hg.ordered i 0 (by simp) (by simp), hf.ordered i 0 (by simp) (by simp)]
  | succ d ih =>
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← LinearMap.sub_apply, ← Submodule.mem_bot F]
    refine b.apply_mem_of_monomial_degree_le (g-f) ⊥ (d+1) (fun i σ hσ => ?_) x hp
    rw [LinearMap.sub_apply, LinearMap.sub_apply, Submodule.mem_bot, sub_eq_zero]
    by_cases h : ∀ j ∈ σ.support, i ≤ j
    · rw [hg.ordered i σ (hσ.trans hm) h,hf.ordered i σ (hσ.trans hn) h]
    obtain ⟨j,τ,hji,hj,rfl⟩ := σ.exists_eq_single_add_of_not_forall_le h
    have hτ : τ.degree ≤ d := by simpa [Nat.one_add] using hσ
    have ht : (monomial τ 1 : S) ∈ P d := monomial_mem_restrictTotalDegree hτ 1
    have hq := hg.leading d (by omega) (b i) _ ht
    rw [Module.Basis.constr_basis] at hq
    have hj' : ∀ k ∈ (Finsupp.single i 1 + τ).support, j ≤ k := by
      simpa [Finsupp.support_add_eq_union] using And.intro hji.le hj
    have he : (Finsupp.single i 1 + τ).degree ≤ d+1 := by simpa [Nat.one_add] using hτ
    have eq := ih (by omega) (by omega)
    have aux := eq (b j) _ hq
    have ag := hg.ordered j _ (he.trans hm) hj'
    have af := hf.ordered j _ (he.trans hn) hj'
    simp only [monomial_single_add, pow_one] at ag af ⊢
    rw [map_sub,map_sub,ag,af,sub_left_inj] at aux
    rw [← hg.ordered j τ (by omega) hj, hg.comm d hm _ _ _ ht, eq (b j) _ ht,
      hf.comm d hn _ _ _ ht, aux, eq _ _ ht, eq _ _ ht]

theorem lemma_17_4A (m : ℕ) :
    ∃! a : L →ₗ[F] P m →ₗ[F] S,
      (∃ g : Op, Truncated b m g ∧ ∀ x (p : P m), a x p = g x p) ∧
      ∀ n, n ≤ m → ∀ f : Op, Truncated b n f → ∀ x (p : P m), p.val ∈ P n → a x p = f x p := by
  let g := b.pbwPolynomialRep.toLinearMap
  let a : L →ₗ[F] P m →ₗ[F] S := LinearMap.llcomp F (P m) S S |>.flip (P m).subtype |>.comp g
  refine ⟨a, ⟨⟨g, canonical b m, fun _ _ => rfl⟩, ?_⟩, ?_⟩
  · intro n hn f hf x p hp
    exact agree b (canonical b m) hf n hn le_rfl x p hp
  · rintro a' ⟨⟨f,hf,he⟩,_⟩
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro p
    exact (he x p).trans (agree b hf (canonical b m) m le_rfl le_rfl x p p.property)

end HumphreysCh5
