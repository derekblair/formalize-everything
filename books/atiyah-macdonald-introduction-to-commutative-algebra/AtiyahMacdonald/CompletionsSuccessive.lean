module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Exactness

/-!
# Successive completions

Exercise 10.5 says that over a Noetherian ring, completing a finite module `M` first
`a`-adically and then `b`-adically gives its `(a + b)`-adic completion. Mathlib writes the sum
of ideals as `a ⊔ b`.

`comparison` sends a compatible family in `M̂ᵃ / bⁿ M̂ᵃ` to its images in `M / (a + b)ⁿ M`. It
needs no hypothesis on the ring or the module. Its bijectivity is proved through the two-index
quotients `M / (aⁿ M + bᵐ M)`. Since `(a + b)ⁿ⁺ᵐ ⊆ aⁿ + bᵐ` and `aⁿ + bⁿ ⊆ (a + b)ⁿ`, they
are cofinal with the `(a + b)`-adic quotients. The Noetherian hypothesis enters only in
`mem_smul_top_iff`: by exactness of completion (10.12) and its tensor description (10.13),
`bᵐ M̂ᵃ` is the kernel of `M̂ᵃ → (M / bᵐ M)^ᵃ`.
-/

@[expose] public section

noncomputable section

namespace AtiyahMacdonald.Completions.Successive

open AdicCompletion Submodule

universe u

variable {R : Type u} [CommRing R] (a b : Ideal R) (M : Type u) [AddCommGroup M] [Module R M]

section Quotients

variable {M}

/-- An element of `J` kills `M / N` whenever `J M ⊆ N`. -/
theorem smul_quot_eq_zero {J : Ideal R} {N : Submodule R M} (h : J • (⊤ : Submodule R M) ≤ N)
    {r : R} (hr : r ∈ J) (z : M ⧸ N) : r • z = 0 := by
  obtain ⟨x, rfl⟩ := N.mkQ_surjective z
  rw [mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact h (smul_mem_smul hr mem_top)

/-- The class of `x` lies in `I (M / N)` iff `x ∈ I M + N`. -/
theorem mkQ_mem_smul_top_iff (I : Ideal R) (N : Submodule R M) (x : M) :
    N.mkQ x ∈ (I • ⊤ : Submodule R (M ⧸ N)) ↔ x ∈ I • ⊤ ⊔ N := by
  have h : (I • ⊤ : Submodule R (M ⧸ N)) = (I • ⊤ : Submodule R M).map N.mkQ := by
    rw [map_smul'', Submodule.map_top, range_mkQ]
  rw [h, ← mem_comap, comap_map_mkQ, sup_comm]

end Quotients

theorem pow_smul_le_sup_pow (n : ℕ) : (a ^ n • ⊤ : Submodule R M) ≤ (a ⊔ b) ^ n • ⊤ :=
  smul_mono_left (Ideal.pow_right_mono le_sup_left n)

/-- `(a + b)ⁿ⁺ᵐ M ⊆ aⁿ M + bᵐ M`. -/
theorem sup_pow_smul_le (n m : ℕ) :
    ((a ⊔ b) ^ (n + m) • ⊤ : Submodule R M) ≤ a ^ n • ⊤ ⊔ b ^ m • ⊤ := by
  rw [← Submodule.sup_smul]
  exact smul_mono_left Ideal.sup_pow_add_le_pow_sup_pow

/-- `aⁿ M + bⁿ M ⊆ (a + b)ⁿ M`. -/
theorem pow_smul_sup_le (n : ℕ) :
    (a ^ n • ⊤ ⊔ b ^ n • ⊤ : Submodule R M) ≤ (a ⊔ b) ^ n • ⊤ := by
  rw [← Submodule.sup_smul]
  exact smul_mono_left (sup_le (Ideal.pow_right_mono le_sup_left n)
    (Ideal.pow_right_mono le_sup_right n))

/-- `M̂ᵃ / bⁿ M̂ᵃ → M / (a + b)ⁿ M`, induced by the `n`-th coordinate of `M̂ᵃ`. -/
def toQuot (n : ℕ) :
    AdicCompletion a M ⧸ (b ^ n • ⊤ : Submodule R (AdicCompletion a M)) →ₗ[R]
      M ⧸ ((a ⊔ b) ^ n • ⊤ : Submodule R M) :=
  liftQ _ ((factor (pow_smul_le_sup_pow a b M n)).comp (eval a M n)) <|
    smul_le.mpr fun r hr y _ ↦ by
      rw [LinearMap.mem_ker, map_smul]
      exact smul_quot_eq_zero le_rfl (Ideal.pow_right_mono le_sup_right n hr) _

theorem toQuot_mk (n : ℕ) (y : AdicCompletion a M) :
    toQuot a b M n (Submodule.Quotient.mk y) = factor (pow_smul_le_sup_pow a b M n) (y.val n) :=
  rfl

/-- The comparison map `(M̂ᵃ)^ᵇ → M̂^(a+b)`. -/
def comparison : AdicCompletion b (AdicCompletion a M) →ₗ[R] AdicCompletion (a ⊔ b) M :=
  lift (a ⊔ b) (fun n ↦ (toQuot a b M n).comp (eval b _ n)) fun {m n} hmn ↦
    LinearMap.ext fun z ↦ by
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
      change factorPow (a ⊔ b) M hmn (toQuot a b M n (z.val n)) = toQuot a b M m (z.val m)
      rw [← z.prop hmn, ← hy]
      change factorPow (a ⊔ b) M hmn (factor (pow_smul_le_sup_pow a b M n) (y.val n)) =
        factor (pow_smul_le_sup_pow a b M m) (y.val m)
      rw [← y.prop hmn, ← hx]
      rfl

theorem comparison_of (x : M) : comparison a b M (of b _ (of a M x)) = of (a ⊔ b) M x :=
  AdicCompletion.ext fun _ ↦ rfl

/-- `M / (a + b)ⁿ⁺ᵐ M → (M / bᵐ M) / aⁿ (M / bᵐ M)`. -/
def quotMap (n m : ℕ) :
    M ⧸ ((a ⊔ b) ^ (n + m) • ⊤ : Submodule R M) →ₗ[R]
      (M ⧸ (b ^ m • ⊤ : Submodule R M)) ⧸
        (a ^ n • ⊤ : Submodule R (M ⧸ (b ^ m • ⊤ : Submodule R M))) :=
  mapQ _ _ (b ^ m • ⊤ : Submodule R M).mkQ fun x hx ↦
    (mkQ_mem_smul_top_iff _ _ x).mpr (sup_pow_smul_le a b M n m hx)

/-- `M̂^(a+b) → (M / bᵐ M)^ᵃ`, assembled from the maps `quotMap`. -/
def toQuotCompletion (m : ℕ) :
    AdicCompletion (a ⊔ b) M →ₗ[R] AdicCompletion a (M ⧸ (b ^ m • ⊤ : Submodule R M)) :=
  lift a (fun n ↦ (quotMap a b M n m).comp (eval (a ⊔ b) M (n + m))) fun {n n'} hnn' ↦
    LinearMap.ext fun w ↦ by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (w.val (n' + m))
      change factorPow a _ hnn' (quotMap a b M n' m (w.val (n' + m))) =
        quotMap a b M n m (w.val (n + m))
      rw [← w.prop (Nat.add_le_add_right hnn' m), ← hx]
      rfl

section Noetherian

variable [IsNoetherianRing R] [Module.Finite R M]

/-- Over a Noetherian ring, `bᵐ M̂ᵃ` is the kernel of `M̂ᵃ → (M / bᵐ M)^ᵃ`. -/
theorem mem_smul_top_iff (m : ℕ) (y : AdicCompletion a M) :
    y ∈ (b ^ m • ⊤ : Submodule R (AdicCompletion a M)) ↔
      map a (b ^ m • ⊤ : Submodule R M).mkQ y = 0 := by
  set N : Submodule R M := b ^ m • ⊤
  constructor
  · intro hy
    have hkill : (b ^ m • ⊤ : Submodule R (M ⧸ N)) ≤ ⊥ := smul_le.mpr fun r hr q _ ↦ by
      rw [smul_quot_eq_zero le_rfl hr q]
      exact zero_mem _
    refine smul_induction_on hy (fun r hr y _ ↦ ?_) (fun y z hy hz ↦ ?_)
    · rw [← algebraMap_smul (AdicCompletion a R) r y, map_smul, algebraMap_smul]
      refine AdicCompletion.ext fun n ↦ ?_
      rw [val_smul_apply]
      exact smul_quot_eq_zero (hkill.trans bot_le) hr _
    · rw [map_add, hy, hz, add_zero]
  · intro hy
    obtain ⟨w, rfl⟩ := (map_exact N.injective_subtype (LinearMap.exact_subtype_mkQ N)
      N.mkQ_surjective y).mp hy
    obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite a N w
    have key (x : M) (hx : x ∈ N) (c : AdicCompletion a R) :
        c • of a M x ∈ (b ^ m • ⊤ : Submodule R (AdicCompletion a M)) := by
      refine smul_induction_on hx (fun r hr x _ ↦ ?_) (fun x x' hx hx' ↦ ?_)
      · rw [map_smul, smul_comm]
        exact smul_mem_smul hr mem_top
      · rw [map_add, smul_add]
        exact add_mem hx hx'
    have e := LinearMap.congr_fun (ofTensorProduct_naturality a N.subtype) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at e
    rw [e]
    clear e hy
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      rw [TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, ofTensorProduct_tmul]
      exact key x x.2 c
    | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht

theorem comparison_injective : Function.Injective (comparison a b M) := by
  refine (injective_iff_map_eq_zero _).mpr fun z hz ↦ AdicCompletion.ext fun m ↦ ?_
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (z.val m)
  rw [val_zero_apply, ← hy, Submodule.Quotient.mk_eq_zero, mem_smul_top_iff]
  refine AdicCompletion.ext fun n ↦ ?_
  obtain ⟨y', hy'⟩ := Submodule.Quotient.mk_surjective _ (z.val (n + m))
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y'.val (n + m))
  have e : y - y' ∈ (b ^ m • ⊤ : Submodule R (AdicCompletion a M)) := by
    rw [← Submodule.Quotient.eq, hy, ← z.prop (Nat.le_add_left m n), ← hy']
    rfl
  rw [mem_smul_top_iff, map_sub, sub_eq_zero] at e
  have h1 : toQuot a b M (n + m) (Submodule.Quotient.mk y') = 0 := by
    rw [hy']
    exact congrArg (fun v ↦ v.val (n + m)) hz
  rw [toQuot_mk, ← hx] at h1
  have h2 : x ∈ ((a ⊔ b) ^ (n + m) • ⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).mp h1
  rw [e, map_val_apply, ← y'.prop (Nat.le_add_right n m), ← hx]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((mkQ_mem_smul_top_iff _ _ x).mpr (sup_pow_smul_le a b M n m h2))

theorem comparison_surjective : Function.Surjective (comparison a b M) := by
  intro w
  choose y hy using fun m ↦
    map_surjective a (b ^ m • ⊤ : Submodule R M).mkQ_surjective (toQuotCompletion a b M m w)
  -- Representatives of `(y m)ₙ` and `w_{n+m}` agree modulo `aⁿ M + bᵐ M`.
  have K (m n : ℕ) (x x' : M) (hx : Submodule.Quotient.mk x = (y m).val n)
      (hx' : Submodule.Quotient.mk x' = w.val (n + m)) :
      x - x' ∈ (a ^ n • ⊤ ⊔ b ^ m • ⊤ : Submodule R M) := by
    have e := congrArg (fun v ↦ v.val n) (hy m)
    change (b ^ m • ⊤ : Submodule R M).mkQ.reduceModIdeal (a ^ n) ((y m).val n) =
      quotMap a b M n m (w.val (n + m)) at e
    rw [← hx, ← hx'] at e
    rw [← mkQ_mem_smul_top_iff, map_sub, ← Submodule.Quotient.eq]
    exact e
  have cauchy (m : ℕ) : y m - y (m + 1) ∈ (b ^ m • ⊤ : Submodule R (AdicCompletion a M)) := by
    rw [mem_smul_top_iff, map_sub, sub_eq_zero]
    refine AdicCompletion.ext fun n ↦ ?_
    obtain ⟨x₁, h₁⟩ := Submodule.Quotient.mk_surjective _ ((y m).val n)
    obtain ⟨x₂, h₂⟩ := Submodule.Quotient.mk_surjective _ ((y (m + 1)).val n)
    obtain ⟨x₁', h₁'⟩ := Submodule.Quotient.mk_surjective _ (w.val (n + m))
    obtain ⟨x₂', h₂'⟩ := Submodule.Quotient.mk_surjective _ (w.val (n + (m + 1)))
    have k₁ := K m n x₁ x₁' h₁ h₁'
    have k₂ := K (m + 1) n x₂ x₂' h₂ h₂'
    have k₃ : x₂' - x₁' ∈ ((a ⊔ b) ^ (n + m) • ⊤ : Submodule R M) := by
      rw [← Submodule.Quotient.eq, h₁', ← w.prop (show n + m ≤ n + (m + 1) by omega), ← h₂']
      rfl
    rw [map_val_apply, map_val_apply, ← h₁, ← h₂, LinearMap.reduceModIdeal_apply,
      LinearMap.reduceModIdeal_apply, Submodule.Quotient.eq, ← map_sub, mkQ_mem_smul_top_iff,
      show x₁ - x₂ = (x₁ - x₁') - (x₂ - x₂') - (x₂' - x₁') by abel]
    refine sub_mem (sub_mem k₁ ?_) (sup_pow_smul_le a b M n m k₃)
    exact (sup_le_sup_left (smul_mono_left (Ideal.pow_le_pow_right m.le_succ)) _ :
      (a ^ n • ⊤ ⊔ b ^ (m + 1) • ⊤ : Submodule R M) ≤ a ^ n • ⊤ ⊔ b ^ m • ⊤) k₂
  let z : AdicCompletion b (AdicCompletion a M) :=
    AdicCompletion.mk b _ (AdicCauchySequence.mk b _ y fun m ↦ SModEq.sub_mem.mpr (cauchy m))
  refine ⟨z, AdicCompletion.ext fun n ↦ ?_⟩
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ ((y n).val n)
  obtain ⟨x', hx'⟩ := Submodule.Quotient.mk_surjective _ (w.val (n + n))
  have k := pow_smul_sup_le a b M n (K n n x x' hx hx')
  change toQuot a b M n (Submodule.Quotient.mk (y n)) = w.val n
  rw [toQuot_mk, ← hx, ← w.prop (Nat.le_add_left n n), ← hx']
  exact (Submodule.Quotient.eq _).mpr k

/-- **Exercise 10.5.** For ideals `a`, `b` of a Noetherian ring and a finite module `M`,
`(M̂ᵃ)^ᵇ ≅ M̂^(a+b)`, compatibly with the canonical maps from `M`. -/
theorem exercise10_5 :
    ∃ e : AdicCompletion b (AdicCompletion a M) ≃ₗ[R] AdicCompletion (a ⊔ b) M,
      ∀ x : M, e (of b _ (of a M x)) = of (a ⊔ b) M x :=
  ⟨.ofBijective (comparison a b M) ⟨comparison_injective a b M, comparison_surjective a b M⟩,
    comparison_of a b M⟩

end Noetherian

end AtiyahMacdonald.Completions.Successive

end
