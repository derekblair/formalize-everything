module

public import AtiyahMacdonald.CompletionsLimits
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.DFinsupp

/-!
# Exercises 10.1 and 10.2 · Completion and inverse limits are not right exact

`A = ⊕ₖ ℤ/p` and `B = ⊕ₖ ℤ/pᵏ⁺¹` with `α` sending the generator of the `k`-th
summand of `A` to `pᵏ`. A&M index the summands by `n = k + 1`. Since `pA = 0`,
`A` is `p`-adically complete. The subgroups `Aₙ = α⁻¹(pⁿB)` consist of the
elements vanishing in the first `n` coordinates, so completing along them gives
`∏ ℤ/p`. The element `(1, 1, …)` of this product maps to a point of `B̂` killed
in the completion of `B/α(A)` but not coming from `Â = A`.
-/

@[expose] public section

namespace AtiyahMacdonald.Completions

open Function

noncomputable section

namespace RightExact

variable (p : ℕ) [Fact p.Prime]

/-- `A = ⊕ₖ ℤ/p`. -/
abbrev SumA : Type := Π₀ _ : ℕ, ZMod p

/-- `B = ⊕ₖ ℤ/pᵏ⁺¹`. -/
abbrev SumB : Type := Π₀ k : ℕ, ZMod (p ^ (k + 1))

/-- `αₖ : ℤ/p → ℤ/pᵏ⁺¹` with `αₖ(1) = pᵏ`. -/
def alphaK (k : ℕ) : ZMod p →+ ZMod (p ^ (k + 1)) :=
  ZMod.lift p ⟨zmultiplesHom _ ((p : ZMod (p ^ (k + 1))) ^ k), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← pow_succ', ← Nat.cast_pow,
      ZMod.natCast_self]⟩

theorem alphaK_apply (k : ℕ) (x : ZMod p) :
    alphaK p k x = ((p ^ k * x.val : ℕ) : ZMod (p ^ (k + 1))) := by
  have hx : x = ((x.val : ℤ) : ZMod p) := by simp
  conv_lhs => rw [hx]
  rw [alphaK, ZMod.lift_coe]
  simp [mul_comm]

theorem alphaK_eq_zero {k : ℕ} {x : ZMod p} : alphaK p k x = 0 ↔ x = 0 := by
  have hp := (Fact.out : p.Prime).pos
  rw [alphaK_apply, ZMod.natCast_eq_zero_iff, pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp k),
    ← ZMod.val_eq_zero]
  exact ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x), fun h ↦ h ▸ dvd_zero p⟩

/-- `α = ⊕ αₖ`. -/
def alpha : SumA p →ₗ[ℤ] SumB p :=
  (DFinsupp.mapRange.addMonoidHom (alphaK p)).toIntLinearMap

omit [Fact p.Prime] in
theorem alpha_apply (a : SumA p) (k : ℕ) : alpha p a k = alphaK p k (a k) := by
  simp [alpha, DFinsupp.mapRange.addMonoidHom_apply]

theorem alpha_injective : Injective (alpha p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a h
  ext k
  exact (alphaK_eq_zero p).mp (by rw [← alpha_apply, h]; rfl)

/-- `α(a) ∈ pⁿB` exactly when the first `n` coordinates of `a` vanish. -/
theorem alpha_mem_padic {a : SumA p} {n : ℕ} :
    alpha p a ∈ (Chain.padic p (SumB p)).N n ↔ ∀ k < n, a k = 0 := by
  rw [Chain.mem_padic]
  constructor
  · rintro ⟨c, hc⟩ k hk
    rw [← alphaK_eq_zero, ← alpha_apply, ← hc, DFinsupp.smul_apply, zsmul_eq_mul]
    convert zero_mul (c k)
    have : ((p ^ n : ℕ) : ZMod (p ^ (k + 1))) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hk)
    exact_mod_cast this
  · intro h
    refine ⟨DFinsupp.mapRange (fun k x ↦ ((p ^ (k - n) * x.val : ℕ) : ZMod (p ^ (k + 1))))
      (fun k ↦ by simp) a, ?_⟩
    ext k
    rw [DFinsupp.smul_apply, DFinsupp.mapRange_apply, alpha_apply, alphaK_apply]
    by_cases hk : k < n
    · rw [h k hk]
      simp
    · rw [zsmul_eq_mul]
      push_cast
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.mp hk)]

/-- The filtration `Aₙ = α⁻¹(pⁿB)` induced on `A`. -/
abbrev inducedChain : Chain (SumA p) := (Chain.padic p (SumB p)).pull (alpha p)

theorem mem_inducedChain {a : SumA p} {n : ℕ} : a ∈ (inducedChain p).N n ↔ ∀ k < n, a k = 0 :=
  alpha_mem_padic p

/-- The truncation of `f` to its first `n` coordinates. -/
def trunc (n : ℕ) (f : ℕ → ZMod p) : SumA p :=
  DFinsupp.mk (Finset.range n) fun k ↦ f k

omit [Fact p.Prime] in
theorem trunc_apply (n : ℕ) (f : ℕ → ZMod p) (k : ℕ) :
    trunc p n f k = if k < n then f k else 0 := by
  simp [trunc, DFinsupp.mk_apply]

theorem trunc_succ_sub (n : ℕ) (f : ℕ → ZMod p) :
    trunc p (n + 1) f - trunc p n f ∈ (inducedChain p).N n := by
  rw [mem_inducedChain]
  intro k hk
  simp [trunc_apply, hk, hk.trans n.lt_succ_self]

/-- The completion along `Aₙ`, as the limit of `A/Aₙ`. -/
abbrev InducedHat := (inducedChain p).Hat

/-- Coordinate `k` on `A/Aₖ₊₁`. -/
def coord (k : ℕ) : SumA p ⧸ (inducedChain p).N (k + 1) →ₗ[ℤ] ZMod p :=
  ((inducedChain p).N (k + 1)).liftQ (DFinsupp.lapply k) fun _ ha ↦
    (mem_inducedChain p).mp ha k k.lt_succ_self

omit [Fact p.Prime] in
theorem trunc_add (n : ℕ) (f g : ℕ → ZMod p) : trunc p n (f + g) = trunc p n f + trunc p n g := by
  ext k
  simp only [trunc_apply, DFinsupp.add_apply, Pi.add_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem trunc_smul (n : ℕ) (c : ℤ) (f : ℕ → ZMod p) : trunc p n (c • f) = c • trunc p n f := by
  ext k
  simp only [trunc_apply, DFinsupp.smul_apply, Pi.smul_apply]
  split_ifs <;> simp

/-- The point of `lim A/Aₙ` given by the truncations of `f`. -/
def ofFun : (ℕ → ZMod p) →ₗ[ℤ] InducedHat p where
  toFun f := ⟨fun n ↦ ((inducedChain p).N n).mkQ (trunc p n f), fun n ↦
    (Submodule.Quotient.eq _).mpr (trunc_succ_sub p n f)⟩
  map_add' f g := Subtype.ext <| funext fun n ↦ by
    change _ = ((inducedChain p).N n).mkQ _ + ((inducedChain p).N n).mkQ _
    rw [← map_add, ← trunc_add]
  map_smul' c f := Subtype.ext <| funext fun n ↦ by
    change _ = c • ((inducedChain p).N n).mkQ _
    rw [← map_smul, ← trunc_smul]

/-- The coordinates of a point of `lim A/Aₙ`. -/
def toFun : InducedHat p →ₗ[ℤ] ℕ → ZMod p :=
  LinearMap.pi fun k ↦ (coord p k).comp ((inducedChain p).ev (k + 1))

theorem toFun_eta (a : SumA p) : toFun p ((inducedChain p).eta a) = ⇑a :=
  rfl

theorem toFun_ofFun (f : ℕ → ZMod p) : toFun p (ofFun p f) = f := by
  funext k
  change coord p k (((inducedChain p).N (k + 1)).mkQ (trunc p (k + 1) f)) = f k
  change trunc p (k + 1) f k = f k
  simp [trunc_apply]

theorem ofFun_toFun (x : InducedHat p) : ofFun p (toFun p x) = x := by
  refine Subtype.ext (funext fun n ↦ ?_)
  obtain ⟨b, hb⟩ := ((inducedChain p).N n).mkQ_surjective ((inducedChain p).ev n x)
  change ((inducedChain p).N n).mkQ _ = (inducedChain p).ev n x
  rw [← hb]
  apply (Submodule.Quotient.eq _).mpr
  rw [mem_inducedChain]
  intro k hk
  simp only [DFinsupp.sub_apply, trunc_apply, hk, ↓reduceIte, sub_eq_zero]
  have e := (inducedChain p).factor_ev (Nat.succ_le_of_lt hk) x
  rw [← hb, Submodule.factor_mk] at e
  change coord p k ((inducedChain p).ev (k + 1) x) = b k
  rw [← e]
  rfl

omit [Fact p.Prime] in
/-- Exercise 10.1. Since `pA = 0`, the `p`-adic completion of `A` is `A`. -/
theorem exercise10_1_complete : Bijective (Chain.padic p (SumA p)).eta := by
  refine (Chain.padic (p : ℤ) (SumA p)).eta_bijective_of_eq_bot (m := 1) (eq_bot_iff.mpr ?_)
  rintro _ ⟨a, rfl⟩
  rw [Submodule.mem_bot]
  ext k
  change ((p : ℤ) ^ 1 • a) k = 0
  rw [pow_one, DFinsupp.smul_apply, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

/-- Exercise 10.1. The completion of `A` for the topology induced from the `p`-adic topology
of `B` is `∏ ℤ/p`, and `A` maps into it by inclusion. -/
theorem exercise10_1_induced :
    ∃ e : InducedHat p ≃ₗ[ℤ] (ℕ → ZMod p), ∀ a, e ((inducedChain p).eta a) = ⇑a :=
  ⟨LinearEquiv.ofLinearMap (toFun p) (ofFun p) (LinearMap.ext (toFun_ofFun p))
    (LinearMap.ext (ofFun_toFun p)), toFun_eta p⟩

/-- The point `(1, 1, …)` of `lim A/Aₙ`. -/
abbrev ones : InducedHat p := ofFun p fun _ ↦ 1

/-- `(1, 1, …)` does not come from `A`. -/
theorem eta_ne_ones (a : SumA p) : (inducedChain p).eta a ≠ ones p := by
  intro h
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset a.support
  have e := (Submodule.Quotient.eq _).mp (congrArg (fun z : InducedHat p ↦ z.val (k + 1)) h)
  have e := (mem_inducedChain p).mp e k k.lt_succ_self
  simp only [DFinsupp.sub_apply, DFinsupp.notMem_support_iff.mp hk, trunc_apply,
    k.lt_succ_self, ↓reduceIte, zero_sub, neg_eq_zero] at e
  exact one_ne_zero e

/-- Exercise 10.1. `0 → A → B → B/α(A) → 0` is exact, but `Â → B̂ → (B/α(A))^` is not exact
at `B̂`. So `p`-adic completion is not right exact. -/
theorem exercise10_1_not_exact :
    Injective (alpha p) ∧ Exact (alpha p) (LinearMap.range (alpha p)).mkQ ∧
      Surjective (LinearMap.range (alpha p)).mkQ ∧
      ¬ Exact (Chain.hatMap p (alpha p)) (Chain.hatMap p (LinearMap.range (alpha p)).mkQ) := by
  refine ⟨alpha_injective p, LinearMap.exact_map_mkQ_range _, Submodule.mkQ_surjective _,
    fun h ↦ ?_⟩
  let y := Chain.extend (F := inducedChain p) (D := Chain.padic p (SumB p)) (alpha p)
    (fun _ ↦ le_rfl) (ones p)
  obtain ⟨x, hx⟩ := (h y).mp <| Subtype.ext <| funext fun n ↦ by
    change ((Chain.padic p _).N n).mkQ ((LinearMap.range (alpha p)).mkQ
      (alpha p (trunc p n fun _ ↦ 1))) = 0
    have h0 : (LinearMap.range (alpha p)).mkQ (alpha p (trunc p n fun _ ↦ 1)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_range_self _ _)
    rw [h0, map_zero]
  obtain ⟨a, rfl⟩ := (exercise10_1_complete p).2 x
  refine eta_ne_ones p a (Subtype.ext (funext fun n ↦ (Submodule.Quotient.eq _).mpr ?_))
  have e := (Submodule.Quotient.eq _).mp (congrArg (fun z : (Chain.padic p (SumB p)).Hat ↦
    z.val n) hx)
  change alpha p a - alpha p (trunc p n fun _ ↦ 1) ∈ _ at e
  rw [← map_sub] at e
  exact e

/-- Exercise 10.2. Every `0 → Aₙ → A → A/Aₙ → 0` is exact, but `lim A → lim A/Aₙ` is not
surjective: `lim` is not right exact. -/
theorem exercise10_2_not_right_exact :
    (∀ n, Injective ((inducedChain p).N n).subtype ∧
      Exact ((inducedChain p).N n).subtype ((inducedChain p).N n).mkQ ∧
      Surjective ((inducedChain p).N n).mkQ) ∧
    ¬ Surjective (Completions.induced (A := fun _ ↦ SumA p)
      (B := fun n ↦ SumA p ⧸ (inducedChain p).N n) (a := fun _ ↦ LinearMap.id)
      (b := (inducedChain p).transition) (fun n ↦ ((inducedChain p).N n).mkQ)
      fun _ _ ↦ rfl) := by
  refine ⟨fun n ↦ ⟨Subtype.val_injective, LinearMap.exact_subtype_mkQ _,
    Submodule.mkQ_surjective _⟩, fun hs ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs (ones p)
  have hconst (n : ℕ) : x.val n = x.val 0 := by
    induction n with
    | zero => rfl
    | succ n ih => exact (x.property n).trans ih
  refine eta_ne_ones p (x.val 0) (Subtype.ext (funext fun n ↦ ?_))
  rw [← hconst n]
  have e := congrArg (fun z : InducedHat p ↦ z.val n) hx
  exact e

/-- The groups `Aₙ` of the tower. -/
abbrev Tower (n : ℕ) : Type := ↥((inducedChain p).N n)

/-- The inclusions `Aₙ₊₁ → Aₙ`. -/
abbrev towerMap (n : ℕ) : Tower p (n + 1) →ₗ[ℤ] Tower p n :=
  Submodule.inclusion ((inducedChain p).down n.le_succ)

/-- The inclusion `⊕ ℤ/p → ∏ ℤ/p`. -/
def incl : SumA p →ₗ[ℤ] ℕ → ZMod p := LinearMap.pi DFinsupp.lapply

theorem tower_apply {n : ℕ} (x : Tower p n) {k : ℕ} (hk : k < n) : (x : SumA p) k = 0 :=
  (mem_inducedChain p).mp x.2 k hk

/-- `Φ(x)ₖ = Σ_{n ≤ k} (xₙ)ₖ`, a sum that telescopes on the image of `d`. -/
def sumMap : (∀ n, Tower p n) →ₗ[ℤ] ℕ → ZMod p :=
  LinearMap.pi fun k ↦ ∑ n ∈ Finset.range (k + 1),
    (DFinsupp.lapply k).comp (((inducedChain p).N n).subtype.comp (LinearMap.proj n))

omit [Fact p.Prime] in
theorem sumMap_apply (x : ∀ n, Tower p n) (k : ℕ) :
    sumMap p x k = ∑ n ∈ Finset.range (k + 1), (x n : SumA p) k := by
  simp [sumMap]

/-- `Ψ(f)ₙ = f(n) eₙ`. -/
def singleMap : (ℕ → ZMod p) →ₗ[ℤ] ∀ n, Tower p n where
  toFun f n := ⟨DFinsupp.single n (f n), (mem_inducedChain p).mpr fun _ hk ↦
    DFinsupp.single_eq_of_ne hk.ne⟩
  map_add' f g := funext fun n ↦ Subtype.ext <| by
    change (DFinsupp.single n (f n + g n) : SumA p) =
      DFinsupp.single n (f n) + DFinsupp.single n (g n)
    exact DFinsupp.single_add (β := fun _ : ℕ ↦ ZMod p) n (f n) (g n)
  map_smul' c f := funext fun n ↦ Subtype.ext <| by
    change (DFinsupp.single n (c • f n) : SumA p) = c • DFinsupp.single n (f n)
    exact DFinsupp.single_smul (β := fun _ : ℕ ↦ ZMod p) (i := n) c (f n)

theorem sumMap_diff (x : ∀ n, Tower p n) : sumMap p (diff (towerMap p) x) = incl p (x 0) := by
  funext k
  rw [sumMap_apply]
  change ∑ n ∈ Finset.range (k + 1), ((x n : SumA p) k - (x (n + 1) : SumA p) k) = (x 0 : SumA p) k
  rw [Finset.sum_range_sub' (fun n ↦ (x n : SumA p) k), tower_apply p _ k.lt_succ_self, sub_zero]

theorem sumMap_single (f : ℕ → ZMod p) : sumMap p (singleMap p f) = f := by
  funext k
  rw [sumMap_apply]
  change ∑ n ∈ Finset.range (k + 1), (DFinsupp.single n (f n) : SumA p) k = f k
  rw [Finset.sum_eq_single_of_mem k (Finset.self_mem_range_succ k)
    fun n _ hn ↦ DFinsupp.single_eq_of_ne (Ne.symm hn)]
  exact DFinsupp.single_eq_same

/-- The tail of `g` from coordinate `n` on lies in `Aₙ`. -/
def tail (g : SumA p) (n : ℕ) : Tower p n :=
  ⟨g.filter (n ≤ ·), (mem_inducedChain p).mpr fun k hk ↦ by
    simp only [DFinsupp.filter_apply, not_le.mpr hk, ↓reduceIte]⟩

theorem tail_apply (g : SumA p) (n k : ℕ) : (tail p g n : SumA p) k = if n ≤ k then g k else 0 :=
  DFinsupp.filter_apply _ _ _

theorem singleMap_incl (g : SumA p) :
    singleMap p (incl p g) ∈ LinearMap.range (diff (towerMap p)) := by
  refine ⟨tail p g, funext fun n ↦ Subtype.ext ?_⟩
  ext k
  change (tail p g n : SumA p) k - (tail p g (n + 1) : SumA p) k =
    (DFinsupp.single n (g n) : SumA p) k
  rw [tail_apply, tail_apply]
  rcases lt_trichotomy k n with h | rfl | h
  · simp only [show ¬n ≤ k by omega, show ¬n + 1 ≤ k by omega, ↓reduceIte,
      DFinsupp.single_eq_of_ne h.ne, sub_zero]
  · simp only [le_rfl, show ¬k + 1 ≤ k by omega, ↓reduceIte, DFinsupp.single_eq_same, sub_zero]
  · simp only [h.le, show n + 1 ≤ k from h, ↓reduceIte, DFinsupp.single_eq_of_ne h.ne', sub_self]

theorem singleMap_sumMap (x : ∀ n, Tower p n) :
    singleMap p (sumMap p x) - x ∈ LinearMap.range (diff (towerMap p)) := by
  let S (n : ℕ) : SumA p := ∑ m ∈ Finset.range n, (x m : SumA p)
  have hS (n k : ℕ) : S n k = ∑ m ∈ Finset.range n, (x m : SumA p) k :=
    map_sum (DFinsupp.lapply (R := ℤ) (M := fun _ : ℕ ↦ ZMod p) k) _ _
  refine ⟨fun n ↦ tail p (S n) n, funext fun n ↦ Subtype.ext ?_⟩
  ext k
  change (tail p (S n) n : SumA p) k - (tail p (S (n + 1)) (n + 1) : SumA p) k =
    (DFinsupp.single n (sumMap p x n) : SumA p) k - (x n : SumA p) k
  rw [tail_apply, tail_apply, hS, hS, Finset.sum_range_succ, sumMap_apply, Finset.sum_range_succ]
  rcases lt_trichotomy k n with h | rfl | h
  · simp only [show ¬n ≤ k by omega, show ¬n + 1 ≤ k by omega, ↓reduceIte,
      DFinsupp.single_eq_of_ne h.ne, tower_apply p _ h, sub_zero]
  · simp only [le_rfl, show ¬k + 1 ≤ k by omega, ↓reduceIte, DFinsupp.single_eq_same, sub_zero,
      add_sub_cancel_right]
  · simp only [h.le, show n + 1 ≤ k from h, ↓reduceIte, DFinsupp.single_eq_of_ne h.ne', zero_sub,
      sub_add_cancel_left]

/-- Exercise 10.2. `lim¹ Aₙ ≅ (∏ ℤ/p)/(⊕ ℤ/p)`. -/
theorem exercise10_2_limOne :
    Nonempty (limOne (towerMap p) ≃ₗ[ℤ] (ℕ → ZMod p) ⧸ LinearMap.range (incl p)) := by
  let Φ : limOne (towerMap p) →ₗ[ℤ] (ℕ → ZMod p) ⧸ LinearMap.range (incl p) :=
    (LinearMap.range (diff (towerMap p))).liftQ ((LinearMap.range (incl p)).mkQ.comp (sumMap p))
      (by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, sumMap_diff, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self _ _)
  let Ψ : ((ℕ → ZMod p) ⧸ LinearMap.range (incl p)) →ₗ[ℤ] limOne (towerMap p) :=
    (LinearMap.range (incl p)).liftQ ((LinearMap.range (diff (towerMap p))).mkQ.comp (singleMap p))
      (by
        rintro _ ⟨g, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact singleMap_incl p g)
  refine ⟨LinearEquiv.ofLinearMap Φ Ψ ?_ ?_⟩
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun f ↦ ?_)
    change (LinearMap.range (incl p)).mkQ (sumMap p (singleMap p f)) = _
    rw [sumMap_single]
    rfl
  · refine Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)
    change (LinearMap.range (diff (towerMap p))).mkQ (singleMap p (sumMap p x)) =
      (LinearMap.range (diff (towerMap p))).mkQ x
    exact (Submodule.Quotient.eq _).mpr (singleMap_sumMap p x)

end RightExact

end

end AtiyahMacdonald.Completions
