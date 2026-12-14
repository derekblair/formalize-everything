import Humphreys.Ch7.WeightLattice27
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.Submodule

/-! Exercise 26.2. Compute in the simple quotient. The top line survives
the quotient, so the coefficients on it are unchanged. -/
namespace HumphreysCh7
open Module LieAlgebra LieModule Humphreys27_1 Humphreys26_4
open TauCeti.UniversalEnvelopingAlgebra
variable {K L V ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
  [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L}
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [FiniteDimensional K V] [Fintype ι]

local notation "ρ" => representation K L V
local notation "S" => kostantSubring H x
local notation "U" => UniversalEnvelopingAlgebra K L

/-- The two inputs from PBW and Exercise 20.9 are spanning by the lowering
columns and separation by the raising rows. Integral entries follow by
applying the Kostant operators to a primitive generator of the top line. -/
theorem multiplicity_matrix (hx : TauCeti.IsChevalleySystem ω x)
    (lam : Weight K H V) (μ : H → K)
    (ht : finrank K (weightSpace V (lam : H → K)) = 1)
    (e f : ι → U) (he : ∀ i, e i ∈ S) (hf : ∀ i, f i ∈ S)
    (hl : ∀ v ∈ weightSpace V (lam : H → K), v ≠ (0 : V) →
      Submodule.span K (Set.range fun j => ρ (f j) v) = (weightSpace V μ).toSubmodule)
    (hu : ∀ i, ∀ w ∈ weightSpace V μ, ρ (e i) w ∈ weightSpace V (lam : H → K))
    (hs : ∀ w ∈ weightSpace V μ, (∀ i, ρ (e i) w = 0) → w = (0 : V)) :
    ∃ N : Matrix ι ι ℤ, (N.map (Int.cast : ℤ → K)).rank = finrank K (weightSpace V μ) ∧
      ∀ i j, ∀ v ∈ weightSpace V (lam : H → K), ρ (e i) (ρ (f j) v) = (N i j : K) • v := by
  classical
  let T := (weightSpace V (lam : H → K)).toSubmodule
  let W := (weightSpace V μ).toSubmodule
  obtain ⟨M,hM⟩ := exists_isAdmissibleLattice (V := V) hx
  obtain ⟨b,hb⟩ := weight_lattice hx hM lam
  let k : Fin (finrank K T) := ⟨0,by change finrank K T = 1 at ht; omega⟩
  let v : T := b k
  have hv : v.val ≠ 0 := fun h => b.ne_zero k (Subtype.ext h)
  have hm : v.val ∈ M := by
    change v ∈ M.comap (T.subtype.restrictScalars ℤ)
    rw [hb]
    exact Submodule.subset_span (Set.mem_range_self k)
  have line (w : T) : b.coord k w • v = w := by
    obtain ⟨c,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v (b.ne_zero k)).mp ht w
    simp [v]
  have span := hl _ v.property hv
  let col (j : ι) : W := ⟨ρ (f j) v.val, by
    change _ ∈ (weightSpace V μ).toSubmodule
    rw [← span]
    exact Submodule.subset_span (Set.mem_range_self j)⟩
  let row (i : ι) : W →ₗ[K] T := ((ρ (e i)).comp W.subtype).codRestrict T
    (fun w => hu i _ w.property)
  let test : W →ₗ[K] (ι → K) := LinearMap.pi fun i => (b.coord k).comp (row i)
  have inj : Function.Injective test := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    apply Subtype.ext
    apply hs _ w.property
    intro i
    have h : b.coord k (row i w) = 0 := congrFun hw i
    have r := line (row i w)
    rw [h,zero_smul] at r
    exact congrArg Subtype.val r.symm
  have int (i j : ι) : ∃ z : ℤ, (z : K) = test (col j) i := by
    have h : row i (col j) ∈ M.comap (T.subtype.restrictScalars ℤ) :=
      hM.2 _ (he i) _ (hM.2 _ (hf j) _ hm)
    rw [hb] at h
    obtain ⟨z,hz⟩ := (b.mem_span_iff_repr_mem ℤ _).mp h k
    exact ⟨z,by simpa only [algebraMap_int_eq, Int.coe_castRingHom] using! hz⟩
  choose N hN using int
  refine ⟨Matrix.of N,?_,?_⟩
  · have sc : Submodule.span K (Set.range col) = ⊤ := by
      apply Submodule.map_injective_of_injective W.subtype_injective
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
      exact span
    have eq : ((Matrix.of N).map (Int.cast : ℤ → K)).col = test ∘ col := by
      funext j i
      exact hN i j
    rw [Matrix.rank_eq_finrank_span_cols, eq, Set.range_comp, ← Submodule.map_span, sc,
      Submodule.map_top, LinearMap.finrank_range_of_inj inj]
    rfl
  · intro i j w hw
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' v (b.ne_zero k)).mp ht (⟨w,hw⟩ : T)
    have hw' : w = c • v.val := congrArg Subtype.val hc.symm
    have h : test (col j) i • v.val = ρ (e i) (ρ (f j) v.val) :=
      congrArg Subtype.val (line (row i (col j)))
    rw [hw', map_smul, map_smul, ← h, smul_comm]
    simp [hN]


open TauCeti.Associative

private noncomputable local instance multiplicityRatUEA : Algebra ℚ (UniversalEnvelopingAlgebra K L) :=
  Algebra.compHom _ (algebraMap ℚ K)

/-- Each pair specifies a root (of either sign) and its divided exponent. -/
noncomputable def word (x : Weight K H L → L) (l : List (Weight K H L × ℕ)) :=
  (l.map fun p => dividedPower p.2 (UniversalEnvelopingAlgebra.ι K (x p.1))).prod

def shift (l : List (Weight K H L × ℕ)) : H → K :=
  (l.map fun p => p.2 • (p.1 : H → K)).sum

theorem word_mem (hx : TauCeti.IsChevalleySystem ω x) (l : List (Weight K H L × ℕ)) :
    word x l ∈ S := by
  refine Subring.list_prod_mem _ fun y hy => ?_
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
  exact GapA.dividedPower_weight_mem_rootSubring hx _ _

theorem word_shift (hx : TauCeti.IsChevalleySystem ω x) (l : List (Weight K H L × ℕ))
    (μ : H → K) {v : V} (hv : v ∈ weightSpace V μ) :
    ρ (word x l) v ∈ weightSpace V (μ + shift l) := by
  induction l with
  | nil => simpa [word,shift] using hv
  | cons p l ih =>
    have power (k : ℕ) :
        (ρ (UniversalEnvelopingAlgebra.ι K (x p.1)) ^ k) (ρ (word x l) v) ∈
        weightSpace V (μ + shift l + k • (p.1 : H → K)) := by
      induction k with
      | zero => simpa using ih
      | succ k hk =>
        rw [pow_succ',mul_apply_eq_comp,representation_ι_apply]
        rw [← TauCeti.genWeightSpace_eq_weightSpace] at hk ⊢
        have a := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace
          (hx.toIsSl2System.mem_rootSpace p.1) hk
        rw [succ_nsmul,← add_assoc,add_comm _ (p.1 : H → K)]
        exact a
    have e : word x (p::l) = dividedPower p.2 (UniversalEnvelopingAlgebra.ι K (x p.1)) *
        word x l := rfl
    have d : shift (p::l) = p.2 • (p.1 : H → K) + shift l := by simp [shift]
    rw [e,d,add_comm _ (shift l),← add_assoc,map_mul,mul_apply_eq_comp,dividedPower_def,
      Algebra.smul_def ((p.2.factorial : ℚ)⁻¹) _,map_mul,map_pow,mul_apply_eq_comp]
    change ρ (algebraMap K _ (algebraMap ℚ K (p.2.factorial : ℚ)⁻¹)) _ ∈ _
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,one_apply_eq_self]
    exact (weightSpace V _).toSubmodule.smul_mem _ (power p.2)

/-- In particular this covers e_C f_A whenever the two root sums agree.
The proof uses the integral top line of the minimal lattice, so it does
not require the spanning or separation tests for the rank formula. -/
theorem integral_word [IsIrreducible K L V] (hx : TauCeti.IsChevalleySystem ω x)
    (b : (LieAlgebra.IsKilling.rootSystem H).Base) {lam : Dual K H} {v : V}
    (hv : TauCeti.IsHighestWeightVector b lam v)
    (l : List (Weight K H L × ℕ)) (h : shift l = 0) :
    ∃ n : ℤ, ρ (word x l) v = n • v := by
  have hw : v ∈ weightSpace V (lam : H → K) := by
    rw [← TauCeti.genWeightSpace_eq_weightSpace]
    exact hv.mem_genWeightSpace
  have e := word_shift hx l _ hw
  rw [h,add_zero] at e
  have top := (isAdmissibleLattice_minAdmissibleLattice hx b hv).2.2
  have hm : ρ (word x l) v ∈ Submodule.span ℤ {v} := by
    rw [← top]
    exact ⟨Subring.apply_mem_orbitOfRep _ _ _ (word_mem hx l) (Set.mem_singleton v),e⟩
  obtain ⟨n,hn⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨n,hn.symm⟩

namespace A2
open Matrix
private abbrev E (i j : Fin 3) := single i j (1 : ℤ)

/-- Adjoint A₂, highest root down to zero. Columns are f₁ f₂ and f₁₂,
rows e₁ e₂ and e₁₂, on the highest vector E₁₃. -/
theorem zero_weight :
    let v := E 0 2
    let u := ⁅E 1 0, ⁅E 2 1, v⁆⁆
    let w := ⁅E 2 0, v⁆
    ⁅E 0 1, ⁅E 1 2, u⁆⁆ = v ∧ ⁅E 0 1, ⁅E 1 2, w⁆⁆ = v ∧
    ⁅v,u⁆ = -v ∧ ⁅v,w⁆ = 2 • v ∧
    (!![1, 1; -1, 2] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
  have r : (!![1, 1; -1, 2] : Matrix (Fin 2) (Fin 2) ℚ).rank = 2 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (by
      norm_num [Matrix.det_fin_two]))]
    rfl
  refine ⟨?_,?_,?_,?_,r⟩ <;>
    simp [LieRing.of_associative_ring_bracket, E, sub_mul, mul_sub, add_mul, mul_add, neg_mul, mul_neg,
      single_mul_single_of_ne, single_mul_single_same, two_smul]
end A2
end HumphreysCh7
