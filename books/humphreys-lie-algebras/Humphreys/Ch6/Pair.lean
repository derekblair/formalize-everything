import Humphreys.Ch6.RankOneVerma
import Humphreys.Ch6.Minimum
import TauCeti.Algebra.Lie.Killing.Prod
/-! # The two simple factors in Exercise 24.2

Write A₁ × A₁ in standard triples. The coordinates of the highest
weight are the two eigenvalues for the diagonal generators.
The witness is Hom(K²,K²) with the action by post- and precomposition. -/
noncomputable section
namespace HumphreysCh6
open LieAlgebra LieModule HumphreysCh1 HumphreysCh2 Matrix
variable (K : Type) [Field K] [CharZero K]
local notation "S" => Sl2 K
local notation "G" => Sl2 K × Sl2 K
local notation "V" => Matrix (Fin 2) (Fin 2) K

attribute [local instance 100] LieRing.ofAssociativeRing
private def pairAction : (G) →ₗ⁅K⁆ Module.End K V where
  toFun a :=
    { toFun := fun v => a.1.val * v - v * a.2.val
      map_add' := by intros; simp only [mul_add,add_mul]; abel
      map_smul' := by intros; simp [smul_sub] }
  map_add' := by
    intro a b; apply LinearMap.ext; intro v
    change (a.1.val + b.1.val) * v - v * (a.2.val + b.2.val) =
      a.1.val * v - v * a.2.val + (b.1.val * v - v * b.2.val)
    simp only [add_mul,mul_add]; abel
  map_smul' := by
    intro c a; apply LinearMap.ext; intro v
    change (c • a.1.val) * v - v * (c • a.2.val) = c • (a.1.val * v - v * a.2.val)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]
  map_lie' := by
    intro a b; apply LinearMap.ext; intro v
    change (a.1.val * b.1.val - b.1.val * a.1.val) * v -
      v * (a.2.val * b.2.val - b.2.val * a.2.val) =
      (a.1.val * (b.1.val * v - v * b.2.val) - (b.1.val * v - v * b.2.val) * a.2.val) -
      (b.1.val * (a.1.val * v - v * a.2.val) - (a.1.val * v - v * a.2.val) * b.2.val)
    noncomm_ring

local instance pairRing : LieRingModule (G) V := LieRingModule.compLieHom V (pairAction K)
local instance pairModule : LieModule K (G) V := LieModule.compLieHom V (pairAction K)

private theorem pair_faithful : IsFaithful K (G) V := by
  apply (isFaithful_iff' K (G) V).mpr
  rintro ⟨a,b⟩ h
  change ∀ m : V, a.val * m - m * b.val = 0 at h
  have hab : a = b := Subtype.ext (by simpa using sub_eq_zero.mp (h 1))
  subst b
  have hx := sub_eq_zero.mp (h (sl2X K).val)
  have hy := sub_eq_zero.mp (h (sl2Y K).val)
  have tr : a.val.trace = 0 := a.property
  have he := congrArg (fun m : V => m 0 1) hx
  have hf := congrArg (fun m : V => m 0 0) hx
  have hg := congrArg (fun m : V => m 0 0) hy
  simp [Matrix.trace, sl2X, sl2Y, Matrix.mul_apply, Fin.sum_univ_two] at tr he hf hg
  have ha : a = 0 := by
    apply Subtype.ext
    change a.val = 0
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination he / 2
    · exact hg
    · exact hf.symm
    · linear_combination he / 2
  simp [ha]

private theorem pair_simple : LieModule.IsIrreducible K (G) V := by
  apply LieModule.IsIrreducible.mk
  intro N hn
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((LieSubmodule.toSubmodule_eq_bot N).not.mpr hn)
  obtain ⟨i,j,hij⟩ : ∃ i j, v i j ≠ 0 := by
    by_contra! h
    exact hv0 (Matrix.ext h)
  have stable (m x : V) (hx : x ∈ N) : m * x ∈ N ∧ x * m ∈ N := by
    let c := m.trace / 2
    let a : S := ⟨m - c • (1 : V), by
      change (m - c • (1 : V)).trace = 0
      simp [trace_sub,trace_smul, c]⟩
    have hl : (m - c • (1 : V)) * x - x * 0 ∈ N :=
      N.lie_mem (x := (a,(0 : S))) hx
    have hr : 0 * x - x * (m - c • (1 : V)) ∈ N :=
      N.lie_mem (x := ((0 : S),a)) hx
    simp only [mul_zero, zero_mul, sub_zero, zero_sub, sub_mul, mul_sub, mul_smul_comm,
      smul_mul_assoc, one_mul, mul_one] at hl hr
    exact ⟨by simpa using N.add_mem hl (N.smul_mem c hx),
      by simpa using N.add_mem (N.neg_mem hr) (N.smul_mem c hx)⟩
  apply top_unique
  intro y _
  rw [matrix_eq_sum_single y]
  refine sum_mem fun p _ => sum_mem fun q _ => ?_
  let c := y p q / v i j
  have h := (stable (single j q 1) _ (stable (single p i c) v hv).1).2
  convert h using 1
  ext r s
  by_cases hr : p = r
  · subst r
    by_cases hs : q = s
    · subst s
      simp [mul_single_apply_same, single_mul_apply_same, c, hij]
    rw [single_apply_of_col_ne _ _ hs, mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hs)]
  · rw [single_apply_of_row_ne hr]
    by_cases hs : q = s
    · subst s
      rw [mul_single_apply_same, single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hr), zero_mul]
    rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm hs)]

variable {M : Type} [AddCommGroup M] [Module K M] [LieRingModule (Sl2 K × Sl2 K) M]
  [LieModule K (Sl2 K × Sl2 K) M] [FiniteDimensional K M] [LieModule.IsIrreducible K (Sl2 K × Sl2 K) M]
  [IsFaithful K (Sl2 K × Sl2 K) M]

private theorem factor_nonzero (f : S →ₗ⁅K⁆ (G)) (hf : f (sl2H K) ≠ 0)
    (ideal : ∀ x y, ∃ z, ⁅f x,y⁆ = f z)
    {v : M} (hv : v ≠ 0) (he : ⁅f (sl2X K),v⁆ = 0) : ⁅f (sl2H K),v⁆ ≠ 0 := by
  intro hh
  have hp : ((isSl2Triple_sl2 (F := K)).map f hf).HasPrimitiveVectorWith v (0 : K) :=
    ⟨hv, by simpa using hh, he⟩
  have hy : ⁅f (sl2Y K),v⁆ = 0 := by
    simpa using hp.pow_toEnd_f_eq_zero_of_eq_nat (n := 0) (by simp)
  have all (m : M) : ∀ x, ⁅f x,m⁆ = 0 := by
    have hm : m ∈ LieSubmodule.lieSpan K (G) {v} := by
      rw [TauCeti.lieSpan_singleton_eq_top_of_ne_zero hv]; trivial
    induction hm using LieSubmodule.lieSpan_induction with
    | mem y h =>
      obtain rfl := Set.mem_singleton_iff.mp h
      intro x
      rw [← (sl2OrderedBasis K).sum_repr x,map_sum,sum_lie]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul,smul_lie]
      fin_cases i <;> simp [sl2OrderedBasis_zero,sl2OrderedBasis_one,sl2OrderedBasis_two,he,hh,hy]
    | zero => simp
    | add _ _ _ _ ha hb => intro x; rw [lie_add,ha,hb,add_zero]
    | smul _ _ _ ha => intro x; rw [lie_smul,ha,smul_zero]
    | lie y _ _ ha =>
      intro x
      obtain ⟨z,hz⟩ := ideal x y
      rw [leibniz_lie,hz,ha,ha,lie_zero,add_zero]
  exact hf (LieModule.ext_of_isFaithful (R := K) M fun m => by rw [all,zero_lie])

def PairDegree (d : ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module K W) (_ : LieRingModule (G) W)
    (_ : LieModule K (G) W) (_ : FiniteDimensional K W),
    LieModule.IsIrreducible K (G) W ∧ IsFaithful K (G) W ∧ Module.finrank K W = d

/-- A least faithful simple degree exists. No faithful simple of any degree
can have either fundamental highest weight, since each has a zero coordinate. -/
theorem exercise_24_2_counterexample :
    IsKilling K (G) ∧ (∃ d, PairDegree K d ∧ ∀ e, PairDegree K e → d ≤ e) ∧
    ∀ (W : Type) [AddCommGroup W] [Module K W] [LieRingModule (G) W]
      [LieModule K (G) W] [FiniteDimensional K W] [LieModule.IsIrreducible K (G) W]
      [IsFaithful K (G) W] (v : W), v ≠ 0 →
      ⁅(sl2X K, (0 : S)),v⁆ = 0 → ⁅((0 : S),sl2X K),v⁆ = 0 →
      ⁅(sl2H K, (0 : S)),v⁆ ≠ 0 ∧ ⁅((0 : S),sl2H K),v⁆ ≠ 0 := by
  classical
  have hex : ∃ d, PairDegree K d :=
    ⟨_, V, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      pair_simple K, pair_faithful K, rfl⟩
  refine ⟨inferInstance, ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min' hex⟩, ?_⟩
  intro W _ _ _ _ _ _ _ v hv hx hy
  have hn := (isSl2Triple_sl2 (F := K)).h_ne_zero
  constructor
  · exact factor_nonzero K (LieHom.inl K S S) (fun h => hn (congrArg Prod.fst h))
      (fun x y => ⟨⁅x,y.1⁆, Prod.ext rfl (zero_lie _)⟩) hv hx
  · exact factor_nonzero K (LieHom.inr K S S) (fun h => hn (congrArg Prod.snd h))
      (fun x y => ⟨⁅x,y.2⁆, Prod.ext (zero_lie _) rfl⟩) hv hy

end HumphreysCh6
