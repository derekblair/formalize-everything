import Humphreys.Ch6.TypeA

/-! # Exercise 20.3. Natural modules in the split coordinates of §1.2

We write matrix actions on column vectors. In B the unpaired
coordinate is placed last. For the positive roots we use εᵢ − εⱼ
and εᵢ + εⱼ with i < j, supplemented by εᵢ in B or 2εᵢ in C.
The simultaneous kernels below include zero. -/
namespace HumphreysCh6
open TauCeti
variable {K : Type*} [Field K] {I T : Type*}

/-- The weights of any diagonal family are precisely its diagonal entries. -/
theorem diagonal_weights (d : I → T → K) (χ : T → K) :
    (∃ v : I → K, v ≠ 0 ∧ ∀ t i, d i t * v i = χ t * v i) ↔ χ ∈ Set.range d := by
  classical
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact ⟨i,funext fun t => mul_right_cancel₀ hi (h t i)⟩
  · rintro ⟨i,rfl⟩
    refine ⟨Pi.single i 1,fun h => (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h i),fun t j => ?_⟩
    by_cases he : j = i
    · subst j; rfl
    simp [Pi.single_eq_of_ne he]

variable (r : ℕ)
local notation "J" => Fin (r+1)
theorem exercise_20_3A (K : Type*) [Field K] [CharZero K] :
    ((formalCharacter K (specialLinearDiagonalCartan r K) (Fin (r+1) → K)).coeff.support : Set (Module.Dual K (specialLinearDiagonalCartan r K))) =
      Set.range (specialLinearEpsilon r K) ∧
    ∀ v : J → K, (∀ i j : J, i < j → (Matrix.single i j (1 : K)).mulVec v = 0) ↔
      v = Pi.single 0 (v 0) := by
  refine ⟨coe_support_formalCharacter_specialLinear_pi r K, fun v => ?_⟩
  constructor
  · intro h
    ext j
    by_cases hj : j = 0
    · subst j; simp
    have he := congrFun (h 0 j (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))) 0
    simpa [Matrix.single_mulVec,Pi.single_eq_of_ne hj] using he
  · intro h i j hij
    have hj := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
    rw [Matrix.single_mulVec,show v j = 0 by simpa [Pi.single_eq_of_ne hj] using congrFun h j]
    simp

inductive Family where | B | C | D

def Family.extra : Family → ℕ
  | .B => 1
  | _ => 0

abbrev Slot (r : ℕ) (f : Family) := Fin (r+1) ⊕ Fin (r+1) ⊕ Fin f.extra

def naturalEntry (f : Family) : Slot r f → (J → K) → K
  | .inl i => fun h => h i
  | .inr (.inl i) => fun h => -h i
  | .inr (.inr _) => fun _ => 0

theorem exercise_20_3_weights (f : Family) (χ : (J → K) → K) :
    (∃ v : Slot r f → K, v ≠ 0 ∧ ∀ t i, naturalEntry r f i t * v i = χ t * v i) ↔
    (∃ i : J, χ = fun h => h i) ∨ (∃ i : J, χ = fun h => -h i) ∨ (f = .B ∧ χ = 0) := by
  rw [diagonal_weights]
  constructor
  · rintro ⟨i,rfl⟩
    rcases i with i | i | i
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr (Or.inl ⟨_,rfl⟩)
    · exact Or.inr (Or.inr ⟨by cases f <;> first | rfl | exact Fin.elim0 i,rfl⟩)
  · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr (.inl i),rfl⟩
    · exact ⟨.inr (.inr ⟨0, Nat.zero_lt_one⟩),rfl⟩

/-- The two potentially nonzero output entries of each positive
root matrix, or one entry for a long root in C. -/
def killed (f : Family) (v : Slot r f → K) : Prop :=
  (∀ i j : J, i < j → (v (.inl j), -v (.inr (.inl i))) = (0,0)) ∧
  (∀ i j : J, i < j → (v (.inr (.inl j)),
    (match f with | .C => (1 : K) | _ => -1) * v (.inr (.inl i))) = (0,0)) ∧
  (∀ i : J, ∀ j : Fin f.extra, (v (.inr (.inr j)), -v (.inr (.inl i))) = (0,0)) ∧
  (f = .C → ∀ i, v (.inr (.inl i)) = 0)

theorem exercise_20_3BCD (f : Family) (hr : f = .D → 0 < r) (v : Slot r f → K) :
    killed r f v ↔ v = Pi.single (.inl 0) (v (.inl 0)) := by
  constructor
  · rintro ⟨hx,hy,hb,hc⟩
    ext p
    rcases p with i | i | j
    · by_cases hi : i = 0
      · subst i; simp
      simpa [Pi.single_apply,hi, Ne.symm hi] using
        congrArg Prod.fst (hx 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)))
    · simp only [Pi.single_apply,reduceCtorEq,ite_false]
      by_cases hi : i = 0
      · subst i
        cases f with
        | B => simpa using congrArg Prod.snd (hb 0 ⟨0,Nat.zero_lt_one⟩)
        | C => exact hc rfl _
        | D =>
          have h := hr rfl
          exact neg_eq_zero.mp (congrArg Prod.snd (hx 0 ⟨1,by omega⟩ (show 0 < (1 : ℕ) by decide)))
      exact congrArg Prod.fst (hy 0 i (lt_of_le_of_ne (Fin.zero_le i) (Ne.symm hi)))
    · simpa [Pi.single_apply] using congrArg Prod.fst (hb 0 j)
  · intro h
    rw [h]
    refine ⟨fun i j hij => ?_,fun i j _ => ?_,fun i j => ?_,fun _ i => ?_⟩
    · have hj := (lt_of_le_of_lt (Fin.zero_le i) hij).ne
      simp [Ne.symm hj]
    all_goals simp

end HumphreysCh6
