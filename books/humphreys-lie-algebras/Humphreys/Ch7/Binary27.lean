import Humphreys.Ch7.Projective25
import Mathlib.Algebra.MvPolynomial.Monad

/-! Exercise 27.6. The monomial lattice realizes the reduction as binary forms.
Formal polynomials keep all weight vectors distinct even over a finite field. -/
noncomputable section
namespace HumphreysCh7.Binary
open Matrix MvPolynomial
variable {K : Type*} [Field K]
abbrev SL (K : Type*) [Field K] := SpecialLinearGroup (Fin 2) K
abbrev P (K : Type*) [Field K] := MvPolynomial (Fin 2) K
def lines (K : Type*) [Field K] := Submodule.span K (Set.range (X : Fin 2 → P K))

def sub (g : SL K) : P K →ₐ[K] P K :=
  bind₁ fun i => C (g 0 i) * X 0 + C (g 1 i) * X 1

theorem sub_X (g : SL K) (i : Fin 2) :
    sub g (X i) = C (g 0 i) * X 0 + C (g 1 i) * X 1 := bind₁_X_right _ _

theorem sub_one : sub (1 : SL K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [sub_X]

theorem sub_mul (g h : SL K) : sub (g*h) = (sub g).comp (sub h) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, sub_X, SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, map_add, map_mul, algHom_C, algebraMap_eq]
  ring

private theorem X_mem (i : Fin 2) : (X i : P K) ∈ lines K :=
  Submodule.subset_span (Set.mem_range_self i)

private theorem stable (g : SL K) (n : ℕ) {p : P K} (hp : p ∈ lines K ^ n) :
    sub g p ∈ lines K ^ n := by
  have lin {q : P K} (hq : q ∈ lines K) : sub g q ∈ lines K := by
    induction hq using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [sub_X, C_mul', C_mul']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (X_mem _)) (Submodule.smul_mem _ _ (X_mem _))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hp ⊢
    obtain ⟨r,rfl⟩ := hp
    exact ⟨r,(AlgHom.commutes _ _).symm⟩
  | succ n ih =>
    rw [pow_succ] at hp ⊢
    exact Submodule.mul_induction_on hp
      (fun a ha b hb => by rw [map_mul]; exact Submodule.mul_mem_mul (ih ha) (lin hb))
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)

def action (n : ℕ) : SL K →* Equiv.Perm ↥(lines K ^ n) where
  toFun g :=
    { toFun p := ⟨_,stable g n p.property⟩
      invFun p := ⟨_,stable g⁻¹ n p.property⟩
      left_inv p := Subtype.ext (show sub g⁻¹ (sub g p.val) = p.val by
        rw [← AlgHom.comp_apply, ← sub_mul, inv_mul_cancel, sub_one]; rfl)
      right_inv p := Subtype.ext (show sub g (sub g⁻¹ p.val) = p.val by
        rw [← AlgHom.comp_apply, ← sub_mul, mul_inv_cancel, sub_one]; rfl) }
  map_one' := Equiv.ext fun p => Subtype.ext (show sub (1 : SL K) p.val = p.val by rw [sub_one]; rfl)
  map_mul' g h := Equiv.ext fun p => Subtype.ext (show sub (g*h) p.val = sub g (sub h p.val) by
    rw [sub_mul]; rfl)

theorem scalar_action {g : SL K} {r : K} (hg : scalar (Fin 2) r = g.val)
    (n : ℕ) {p : P K} (hp : p ∈ lines K ^ n) : sub g p = C r ^ n * p := by
  have lin {q : P K} (hq : q ∈ lines K) : sub g q = C r * q := by
    induction hq using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      rw [sub_X, ← hg]
      fin_cases i <;> simp
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, mul_add]
    | smul t a _ ha => rw [map_smul, ha, mul_smul_comm]
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hp
    obtain ⟨t,rfl⟩ := hp
    rw [AlgHom.commutes, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ] at hp
    exact Submodule.mul_induction_on hp
      (fun a ha b hb => by rw [map_mul, ih ha, lin hb, pow_succ]; ring)
      (fun a b ha hb => by rw [map_add, ha, hb, mul_add])

/-- The two extreme monomials kill the off-diagonal entries of a kernel
element. The adjacent monomial then detects the ratio of the diagonals. -/
theorem kernel {n : ℕ} (hn : 0 < n) (g : SL K) :
    g ∈ (action n).ker ↔ ∃ r : K, scalar (Fin 2) r = g.val ∧ r^n = 1 := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have fix (p : P K) (hp : p ∈ lines K ^ n) : sub g p = p :=
      congrArg (fun e : Equiv.Perm ↥(lines K ^ n) => (e ⟨p,hp⟩).val) h
    have ex (i : Fin 2) := fix _ ((lines K).pow_mem_pow (X_mem i) n)
    have b : g 0 1 = 0 := by
      have e := congrArg (eval ![1,0]) (ex 1)
      simp [sub_X, zero_pow hn.ne'] at e
      exact e.1
    have c : g 1 0 = 0 := by
      have e := congrArg (eval ![0,1]) (ex 0)
      simp [sub_X, zero_pow hn.ne'] at e
      exact e.1
    have a : g 0 0 ^ n = 1 := by
      simpa [sub_X] using congrArg (eval ![1,0]) (ex 0)
    have d : g 0 0 = g 1 1 := by
      have hm : (X 0 : P K) ^ (n-1) * X 1 ∈ lines K ^ n := by
        have hh := Submodule.mul_mem_mul ((lines K).pow_mem_pow (X_mem 0) (n-1)) (X_mem 1)
        rwa [← pow_succ, Nat.sub_add_cancel hn] at hh
      have e := congrArg (eval ![1,1]) (fix _ hm)
      simp [sub_X, b, c] at e
      have a' := a
      rw [← Nat.sub_add_cancel hn, pow_succ] at a'
      exact mul_left_cancel₀ (left_ne_zero_of_mul (a'.trans_ne one_ne_zero)) (a'.trans e.symm)
    refine ⟨g 0 0,?_,a⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b,c,d]
  · rintro ⟨r,hr,h⟩
    apply Equiv.ext
    intro p
    apply Subtype.ext
    change sub g p.val = p.val
    rw [scalar_action hr n p.property, ← map_pow, h, map_one, one_mul]

def rootGroup (K : Type*) [Field K] (n : ℕ) : Subgroup (Equiv.Perm ↥(lines K ^ n)) :=
  Subgroup.closure (action n '' Set.range (TransvectionStruct.toSpecialLinearGroup :
    TransvectionStruct (Fin 2) K → SL K))

theorem generated (n : ℕ) : rootGroup K n = (action n).range := by
  rw [rootGroup, ← MonoidHom.map_closure,
    SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field, Subgroup.map_top]

theorem square {g : SL K} {r : K} (hr : scalar (Fin 2) r = g.val) : r^2 = 1 := by
  have d := g.property
  rw [← hr, det_fin_two] at d
  simpa [sq] using d

def universal {n : ℕ} (ho : Odd n) : SL K ≃* ↥(rootGroup K n) := by
  rw [generated]
  apply MonoidHom.ofInjective
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨r,hr,h⟩ := (kernel ho.pos g).mp hg
  obtain ⟨k,rfl⟩ := ho
  rw [pow_succ, pow_mul, square hr, one_pow, one_mul] at h
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  rw [← hr,h,map_one,SpecialLinearGroup.coe_one]

def adjoint {n : ℕ} (hn : 0 < n) (he : Even n) :
    (SL K ⧸ Subgroup.center _) ≃* ↥(rootGroup K n) := by
  rw [generated]
  have e : (action (K := K) n).ker = Subgroup.center _ := by
    ext g
    rw [kernel hn, SpecialLinearGroup.mem_center_iff]
    constructor
    · rintro ⟨r,hr,_⟩
      exact ⟨r,by simpa using square hr,hr⟩
    · rintro ⟨r,_,hr⟩
      refine ⟨r,hr,?_⟩
      obtain ⟨k,hk⟩ := he
      rw [hk, ← two_mul, pow_mul, square hr, one_pow]
  exact (QuotientGroup.quotientMulEquivOfEq e.symm).trans
    (QuotientGroup.quotientKerEquivRange _)

/-- Both root subgroups in a single formula. The coefficient of t^k
is exactly the k-th divided power in the monomial basis. -/
theorem root_expansion {i j : Fin 2} (h : i ≠ j) (t : K) (a b : ℕ) :
    sub (SpecialLinearGroup.transvection h t) (X i ^ a * X j ^ b) =
      ∑ k ∈ Finset.range (b+1), C (t^k * (b.choose k : K)) *
        X i ^ (a+k) * X j ^ (b-k) := by
  have e : sub (SpecialLinearGroup.transvection h t) (X i) = X i ∧
      sub (SpecialLinearGroup.transvection h t) (X j) = C t * X i + X j := by
    fin_cases i <;> fin_cases j <;>
      simp_all [sub_X, SpecialLinearGroup.transvection_coe, add_comm] <;> exact (h rfl).elim
  rw [map_mul, map_pow, map_pow, e.1, e.2, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_pow, map_natCast, pow_add, mul_pow]
  ring

/-- In fundamental-weight coordinates the full lattice is ℤ and the
root lattice is 2ℤ. -/
def weights (n : ℕ) : Submodule ℤ ℤ :=
  Submodule.span ℤ (Set.range fun i : Fin (n+1) => (n : ℤ) - 2 * i.val)

theorem weight_parity {n : ℕ} (hn : 0 < n) :
    weights n = if Even n then Submodule.span ℤ {(2 : ℤ)} else ⊤ := by
  have w (i : Fin (n+1)) : (n : ℤ) - 2 * i.val ∈ weights n :=
    Submodule.subset_span (Set.mem_range_self i)
  have a : (n : ℤ) ∈ weights n := by simpa using w 0
  have d : (2 : ℤ) ∈ weights n := by
    simpa using (weights n).sub_mem a (w ⟨1,by omega⟩)
  split
  · next he =>
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      obtain ⟨m,hm⟩ := he
      exact Submodule.mem_span_singleton.mpr ⟨(m : ℤ) - i.val,by dsimp only; rw [smul_eq_mul]; omega⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr d)
  · next he =>
    obtain ⟨m,hm⟩ := Nat.not_even_iff_odd.mp he
    have e : (1 : ℤ) ∈ weights n := by
      have h := (weights n).sub_mem a ((weights n).smul_mem (m : ℤ) d)
      rw [smul_eq_mul,show (n : ℤ) - m * 2 = 1 by omega] at h
      exact h
    exact top_unique fun z _ => by simpa [smul_eq_mul] using (weights n).smul_mem z e

theorem groups {n : ℕ} (hn : 0 < n) :
    (weights n = ⊤ → Nonempty (SL K ≃* ↥(rootGroup K n))) ∧
    (weights n = Submodule.span ℤ {(2 : ℤ)} →
      Nonempty ((SL K ⧸ Subgroup.center _) ≃* ↥(rootGroup K n))) := by
  have ne : Submodule.span ℤ {(2 : ℤ)} ≠ ⊤ := by
    intro h
    have t : (1 : ℤ) ∈ Submodule.span ℤ {(2 : ℤ)} := by rw [h]; trivial
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp t
    rw [smul_eq_mul] at hz
    omega
  rw [weight_parity hn]
  split
  · next he => exact ⟨fun h => (ne h).elim,fun _ => ⟨adjoint hn he⟩⟩
  · next he => exact ⟨fun _ => ⟨universal (Nat.not_even_iff_odd.mp he)⟩,fun h => (ne h.symm).elim⟩

end HumphreysCh7.Binary
