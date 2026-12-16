module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Exercise 10.11: the converse of 10.26 fails

Proposition 10.26 says that the completion of a Noetherian ring is Noetherian. The converse
fails, even for a local ring `A` whose completion `Â` is a finitely generated `A`-module.

The book's example is the ring of germs of smooth functions at `0`. Here `A = R ⊕ M` is the
trivial square-zero extension of a complete Noetherian local ring `R` by a nonzero module `M`
on which some `t ∈ 𝔪_R` acts surjectively. The same two features drive the argument.

* `𝔪_Aⁿ = 𝔪_Rⁿ ⊕ M`, so `⋂ 𝔪_Aⁿ ⊇ M ≠ 0`. Krull's intersection theorem then shows that `A`
  is not Noetherian.
* `A → Â` is onto and `Â` is a quotient of `R`. So `Â` is a cyclic `A`-module and a
  Noetherian ring.

`ℤ_[2] ⊕ ℚ_[2]` with `t = 2` is a concrete instance.
-/

@[expose] public section

noncomputable section

namespace AtiyahMacdonald.Completions.Converse

open IsLocalRing TrivSqZeroExt

theorem smul_top_eq {S : Type*} [CommRing S] (I : Ideal S) (n : ℕ) :
    (I ^ n • ⊤ : Submodule S S) = I ^ n := by
  rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]

section SquareZero

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
  [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

/-- A trivial square-zero extension of a local ring is local. Its units are the elements whose
first component is a unit. -/
theorem isLocalRing : IsLocalRing (TrivSqZeroExt R M) :=
  haveI : Nontrivial (TrivSqZeroExt R M) := inl_injective.nontrivial
  IsLocalRing.of_nonunits_add fun a b ha hb ↦ by
    simp only [mem_nonunits_iff, isUnit_iff_isUnit_fst, fst_add] at ha hb ⊢
    exact nonunits_add ha hb

attribute [local instance] isLocalRing

theorem mem_maximalIdeal_iff_fst {x : TrivSqZeroExt R M} :
    x ∈ maximalIdeal (TrivSqZeroExt R M) ↔ x.fst ∈ maximalIdeal R := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_isUnit_fst]

theorem inl_mem_pow {r : R} {n : ℕ} (hr : r ∈ maximalIdeal R ^ n) :
    (inl r : TrivSqZeroExt R M) ∈ maximalIdeal (TrivSqZeroExt R M) ^ n := by
  have hle : (maximalIdeal R).map (inlHom R M) ≤ maximalIdeal (TrivSqZeroExt R M) :=
    Ideal.map_le_iff_le_comap.mpr fun r hr ↦ mem_maximalIdeal_iff_fst.mpr hr
  have := Ideal.mem_map_of_mem (inlHom R M) hr
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle n this

theorem fst_mem_pow {n : ℕ} {x : TrivSqZeroExt R M}
    (hx : x ∈ maximalIdeal (TrivSqZeroExt R M) ^ n) :
    x.fst ∈ maximalIdeal R ^ n := by
  have hle : (maximalIdeal (TrivSqZeroExt R M)).map (fstHom R R M) ≤ maximalIdeal R :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ mem_maximalIdeal_iff_fst.mp hx
  have := Ideal.mem_map_of_mem (fstHom R R M) hx
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono hle n this

variable {t : R} (ht : t ∈ maximalIdeal R) (hdiv : ∀ y : M, ∃ z, t • z = y)
include ht hdiv

omit [IsLocalRing R] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] ht in
theorem exists_pow_smul_eq (n : ℕ) (y : M) : ∃ z : M, t ^ n • z = y := by
  induction n generalizing y with
  | zero => exact ⟨y, by rw [pow_zero, one_smul]⟩
  | succ n ih =>
    obtain ⟨z, rfl⟩ := ih y
    obtain ⟨w, rfl⟩ := hdiv z
    exact ⟨w, by rw [pow_succ, mul_smul]⟩

/-- Every element of `M` lies in every power of `𝔪_A`. -/
theorem inr_mem_pow (n : ℕ) (y : M) :
    (inr y : TrivSqZeroExt R M) ∈ maximalIdeal (TrivSqZeroExt R M) ^ n := by
  obtain ⟨z, rfl⟩ := exists_pow_smul_eq hdiv n y
  rw [← inl_mul_inr]
  exact Ideal.mul_mem_right _ _ (inl_mem_pow (Ideal.pow_mem_pow ht n))

/-- `𝔪_Aⁿ = 𝔪_Rⁿ ⊕ M`. -/
theorem mem_pow_iff {n : ℕ} {x : TrivSqZeroExt R M} :
    x ∈ maximalIdeal (TrivSqZeroExt R M) ^ n ↔ x.fst ∈ maximalIdeal R ^ n := by
  refine ⟨fst_mem_pow, fun hx ↦ ?_⟩
  rw [← inl_fst_add_inr_snd_eq x]
  exact add_mem (inl_mem_pow hx) (inr_mem_pow ht hdiv n _)

/-- Krull's intersection theorem fails for `A`, so `A` is not Noetherian. -/
theorem not_isNoetherianRing [Nontrivial M] : ¬ IsNoetherianRing (TrivSqZeroExt R M) := by
  intro _
  obtain ⟨y, hy⟩ := exists_ne (0 : M)
  have hbot := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (TrivSqZeroExt R M))
    (maximalIdeal.isMaximal _).ne_top
  have hmem : (inr y : TrivSqZeroExt R M) ∈ ⨅ n, maximalIdeal (TrivSqZeroExt R M) ^ n :=
    Submodule.mem_iInf _ |>.mpr fun n ↦ inr_mem_pow ht hdiv n y
  rw [hbot, Ideal.mem_bot] at hmem
  exact hy (inr_injective (R := R) (hmem.trans (inr_zero R).symm))

theorem isPrecomplete [IsPrecomplete (maximalIdeal R) R] :
    IsPrecomplete (maximalIdeal (TrivSqZeroExt R M)) (TrivSqZeroExt R M) := by
  have key (n : ℕ) (x y : TrivSqZeroExt R M) :
      x ≡ y [SMOD (maximalIdeal (TrivSqZeroExt R M) ^ n • ⊤ :
        Submodule (TrivSqZeroExt R M) (TrivSqZeroExt R M))] ↔
        x.fst ≡ y.fst [SMOD (maximalIdeal R ^ n • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem, SModEq.sub_mem, smul_top_eq, smul_top_eq, mem_pow_iff ht hdiv, fst_sub]
  refine ⟨fun f hf ↦ ?_⟩
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal R) (fun n ↦ (f n).fst)
    fun hmn ↦ (key _ _ _).mp (hf hmn)
  exact ⟨inl L, fun n ↦ (key _ _ _).mpr (hL n)⟩

variable [IsPrecomplete (maximalIdeal R) R]

/-- `A → Â` is onto, so `Â` is a cyclic `A`-module. -/
theorem finite_completion :
    Module.Finite (TrivSqZeroExt R M)
      (AdicCompletion (maximalIdeal (TrivSqZeroExt R M)) (TrivSqZeroExt R M)) :=
  have := isPrecomplete ht hdiv
  Module.Finite.of_surjective (AdicCompletion.of _ _) (AdicCompletion.of_surjective _ _)

/-- `R → A → Â` is onto, so `Â` is Noetherian when `R` is. -/
theorem isNoetherianRing_completion [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion (maximalIdeal (TrivSqZeroExt R M)) (TrivSqZeroExt R M)) := by
  have := isPrecomplete ht hdiv
  refine isNoetherianRing_of_surjective R _
    ((algebraMap (TrivSqZeroExt R M) _).comp (inlHom R M)) fun z ↦ ?_
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective _ _ z
  refine ⟨x.fst, AdicCompletion.ext fun n ↦ ?_⟩
  rw [RingHom.comp_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, AdicCompletion.of_apply, AdicCompletion.of_apply, Submodule.mkQ_apply,
    Submodule.mkQ_apply, Submodule.Quotient.eq, smul_top_eq, mem_pow_iff ht hdiv, fst_sub]
  rw [inlHom_apply, fst_inl, sub_self]
  exact zero_mem _

end SquareZero

section Padic

/-- `ℤ_[2]ᵐᵒᵖ` acts on `ℚ_[2]` through `ℤ_[2]`, as the square-zero extension requires. -/
@[instance_reducible]
def padicOpModule : Module ℤ_[2]ᵐᵒᵖ ℚ_[2] :=
  Module.compHom ℚ_[2] ((algebraMap ℤ_[2] ℚ_[2]).fromOpposite fun _ _ ↦ Commute.all _ _)

attribute [local instance] padicOpModule

theorem padic_isCentralScalar : IsCentralScalar ℤ_[2] ℚ_[2] :=
  ⟨fun r y ↦ (Algebra.smul_def r y).symm⟩

attribute [local instance] padic_isCentralScalar isLocalRing

theorem two_mem_maximalIdeal : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (by norm_num)

theorem two_smul_surjective (y : ℚ_[2]) : ∃ z : ℚ_[2], (2 : ℤ_[2]) • z = y :=
  ⟨y / 2, by rw [Algebra.smul_def, map_ofNat, mul_div_cancel₀ _ two_ne_zero]⟩

/-- **Exercise 10.11.** The converse of Proposition 10.26 is false, even for a local ring `A`
whose completion is a finitely generated `A`-module. The example is `ℤ_[2] ⊕ ℚ_[2]`. -/
theorem exercise10_11 : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A),
    ¬ IsNoetherianRing A ∧ IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      Module.Finite A (AdicCompletion (maximalIdeal A) A) :=
  ⟨TrivSqZeroExt ℤ_[2] ℚ_[2], inferInstance, isLocalRing,
    not_isNoetherianRing two_mem_maximalIdeal two_smul_surjective,
    isNoetherianRing_completion two_mem_maximalIdeal two_smul_surjective,
    finite_completion two_mem_maximalIdeal two_smul_surjective⟩

end Padic

end AtiyahMacdonald.Completions.Converse
