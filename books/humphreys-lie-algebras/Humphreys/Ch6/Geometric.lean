import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Inverse
import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-! # Humphreys §24.1. Products of geometric series -/

noncomputable section
namespace HumphreysCh6
open TauCeti AddMonoidAlgebra
variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) (b : P.Base)

/-- The coefficient of a product of indicator functions counts the choices
of one exponent from each support with prescribed sum. -/
def indicatorProduct (S : Set ι) (s : Finset ι) (f : ι → Set M) (μ : M) :=
  Nat.card {x : ι → M // Function.support x ⊆ S ∧
    (∀ i, x i ∈ f i) ∧ ∑ i ∈ s, x i = μ}

def ray (a : M) : Set M := Set.range fun n : ℕ => -(n • a)

theorem lemma_24_1Aa [IsAddTorsionFree M] (μ : M) :
    kostantPartition P b (-μ) =
      indicatorProduct (posRoots P b) (posRootsFinset P b) (fun i => ray (P.root i)) μ := by
  let F (c : ι → ℕ) (i : ι) := -(c i • P.root i)
  have hs (c : ι → ℕ) : Function.support (F c) = Function.support c := by
    ext i
    simp [F, Function.mem_support, P.ne_zero i]
  have ht (c : ι → ℕ) : ∑ i ∈ posRootsFinset P b, F c i = μ ↔
      ∑ i ∈ posRootsFinset P b, c i • P.root i = -μ := by
    simp only [F, Finset.sum_neg_distrib, neg_eq_iff_eq_neg]
  apply Nat.card_congr
  refine Equiv.ofBijective (fun c => ⟨F c.val, by rw [hs]; exact c.property.1,
    fun i => ⟨c.val i, rfl⟩, (ht _).mpr c.property.2⟩) ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    funext i
    exact IsAddTorsionFree.nsmul_left_injective (P.ne_zero i)
      (neg_injective (congrFun (congrArg Subtype.val h) i))
  · rintro ⟨x, hx, hr, hμ⟩
    have hrcopy := hr
    choose c hc using hrcopy
    have he : F c = x := funext hc
    exact ⟨⟨c, by rwa [← hs, he], (ht c).mp (by rwa [he])⟩, Subtype.ext he⟩

open scoped Classical in
theorem lemma_24_1Ab [IsAddTorsionFree M] (a μ : M) (ha : a ≠ 0) :
    (if μ ∈ ray a then (1 : ℤ) else 0) - (if μ+a ∈ ray a then 1 else 0) =
      if μ = 0 then 1 else 0 := by
  have h : μ+a ∈ ray a ↔ μ ∈ ray a ∧ μ ≠ 0 := by
    constructor
    · rintro ⟨n, hn⟩
      change -(n • a) = μ + a at hn
      have he : -((n+1) • a) = μ := by rw [succ_nsmul, neg_add, hn]; abel
      exact ⟨⟨_, he⟩, by rw [← he]; simp [ha]⟩
    · rintro ⟨⟨_ | n, rfl⟩, hn⟩
      · simp at hn
      · exact ⟨n, by dsimp; rw [succ_nsmul, neg_add]; abel⟩
  rw [h]
  by_cases hm : μ = 0
  · have hz : (0 : M) ∈ ray a := ⟨0, by simp⟩
    simp [hm, hz]
  · simp [hm]

theorem lemma_24_1Ac [Invertible (2 : K)] :
    ∏ i ∈ posRootsFinset P b, (single (⅟(2 : K) • P.root i) (1 : ℤ) -
      single (-(⅟(2 : K) • P.root i)) 1) =
      single (weylVector P b) 1 * weylDenominator P b := by
  rw [weylVector_def, twoWeylVector_def, Finset.smul_sum, weylDenominator_def]
  have he : single (∑ i ∈ posRootsFinset P b, ⅟(2 : K) • P.root i) (1 : ℤ) =
      ∏ i ∈ posRootsFinset P b, single (⅟(2 : K) • P.root i) 1 := by
    simp [AddMonoidAlgebra.prod_single]
  rw [he, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hh : ⅟(2 : K) • P.root i + -P.root i = -(⅟(2 : K) • P.root i) := by
    rw [← add_eq_zero_iff_eq_neg, add_right_comm, ← add_smul, ← two_mul, mul_invOf_self,
      one_smul, add_neg_cancel]
  rw [mul_sub, mul_one, single_mul_single, hh, one_mul]

end HumphreysCh6
