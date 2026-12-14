import TauCeti.Algebra.Lie.UniversalEnveloping.Basic
import TauCeti.Algebra.Lie.Sl2.RangeKer
import Mathlib.Algebra.Lie.Basis.Basic

/-! # Lemma 23.2. Fixed points of the elementary group

A vector fixed by a locally nilpotent exponential can be specified by a
cutoff beyond which all powers vanish and the exponential sum equals
the original vector. This avoids choosing a common nilpotence index
on the infinite-dimensional enveloping algebra. -/
namespace HumphreysCh6
open LieAlgebra Module Finset
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

def FixedExp (D : V →ₗ[K] V) (v : V) : Prop :=
  ∃ n : ℕ, (D ^ (n+1)) v = 0 ∧
    ∑ i ∈ range (n+1), (i.factorial : K)⁻¹ • (D ^ i) v = v

omit [CharZero K] in
theorem fixedExp_iff (D : V →ₗ[K] V) (v : V) : FixedExp D v ↔ D v = 0 := by
  constructor
  · rintro ⟨n,hn,hs⟩
    induction n generalizing v with
    | zero => simpa using hn
    | succ n ih =>
      have hh : D (D v) = 0 := by
        apply ih
        · rwa [← mul_apply_eq_comp, ← pow_succ]
        · have he := congrArg D hs
          rw [map_sum, sum_range_succ] at he
          simp only [map_smul, ← mul_apply_eq_comp, ← pow_succ', hn, smul_zero, add_zero] at he
          simpa only [← mul_apply_eq_comp, ← pow_succ] using he
      rw [sum_range_succ', sum_range_succ'] at hs
      have ht (i : ℕ) : (D ^ (i+1+1)) v = 0 := by
        rw [pow_succ, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp, hh, map_zero]
      simpa [ht] using hs
  · intro h
    exact ⟨0, by simpa, by simp⟩

variable {L I : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [Finite I]
local notation "U" => UniversalEnvelopingAlgebra K L
local notation "ι₀" => UniversalEnvelopingAlgebra.ι K

/-- It suffices to test all generating exponentials of G. A system
of simple triples supplies nilpotent generators in the converse. -/
theorem lemma_23_2 (B : LieAlgebra.Basis I H) (z : U) :
    z ∈ Subalgebra.center K U ↔
      ∀ x : L, IsNilpotent (ad K L x) → FixedExp (ad K U (ι₀ x)) z := by
  rw [TauCeti.UniversalEnvelopingAlgebra.mem_center_iff_forall_lie_ι]
  have flip (x : U) : ⁅z,x⁆ = 0 ↔ ⁅x,z⁆ = 0 := by
    rw [Ring.lie_def, Ring.lie_def, sub_eq_zero, sub_eq_zero, eq_comm]
  simp only [fixedExp_iff, ad_apply]
  conv_lhs => intro x; rw [flip]
  constructor
  · intro h x _; exact h x
  intro h x
  have hx : x ∈ LieSubalgebra.lieSpan K L (Set.range B.e ∪ Set.range B.f) := by
    rw [B.span_ef]; trivial
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    apply h
    rcases hx with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact (B.sl2 i).isNilpotent_toEnd_e (K := K) (M := L)
    · exact (B.sl2 i).isNilpotent_toEnd_f (K := K) (M := L)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_lie, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, smul_lie, hx, smul_zero]
  | lie x y _ _ hx hy => rw [LieHom.map_lie, lie_lie, hx, hy, lie_zero, lie_zero, sub_zero]

end HumphreysCh6
