module
public import AtiyahMacdonald.Chapter10Completion
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public section

namespace AtiyahMacdonald.Completions
open AdicCompletion IsLocalRing
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
  {M N P : Type u} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

theorem lemma10_6 (F G : I.Filtration M) (f : F.N 0 = ⊤) (g : G.N 0 = ⊤)
    (hf : F.Stable) (hg : G.Stable) :
    ∃ k, ∀ n, F.N (n + k) ≤ G.N n ∧ G.N (n + k) ≤ F.N n :=
  hf.bounded_difference hg (f.trans g.symm)

/-- Equality of the zero-neighborhood systems specified by two subgroup bases. -/
private theorem sameBasis (F G : ℕ → Submodule R M)
    (h : ∃ k, ∀ n, F (n+k) ≤ G n ∧ G (n+k) ≤ F n) (U : Set M) :
    (∃ n, (F n : Set M) ⊆ U) ↔ ∃ n, (G n : Set M) ⊆ U := by
  obtain ⟨k, hk⟩ := h
  exact ⟨fun ⟨n, hn⟩ => ⟨n+k, fun _ hx => hn ((hk n).2 hx)⟩,
    fun ⟨n, hn⟩ => ⟨n+k, fun _ hx => hn ((hk n).1 hx)⟩⟩

theorem lemma10_6_topology (F : I.Filtration M) (f : F.N 0 = ⊤)
    (hf : F.Stable) (U : Set M) :
    (∃ n, (F.N n : Set M) ⊆ U) ↔
    ∃ n : ℕ, ((I ^ n • ⊤ : Submodule R M) : Set M) ⊆ U :=
  sameBasis F.N (I.stableFiltration ⊤).N
    (lemma10_6 I _ _ f (by change I ^ 0 • (⊤ : Submodule R M) = ⊤; simp)
      hf (I.stableFiltration_stable ⊤)) U

variable [Module.Finite R M]

theorem proposition10_13 :
    Function.Surjective (ofTensorProduct I M) ∧
    (IsNoetherianRing R → Function.Bijective (ofTensorProduct I M)) :=
  ⟨ofTensorProduct_surjective_of_finite I M, fun _ =>
    ofTensorProduct_bijective_of_finite_of_isNoetherian I M⟩

variable [IsNoetherianRing R]

theorem lemma10_8 (F : I.Filtration M) (_start : F.N 0 = ⊤) : F.submodule.FG ↔ F.Stable :=
  F.submodule_fg_iff_stable fun _ => IsNoetherian.noetherian _

theorem proposition10_9 (F : I.Filtration M) (_start : F.N 0 = ⊤)
    (h : F.Stable) (L : Submodule R M) :
    (F ⊓ I.trivialFiltration L).Stable :=
  h.inter_right _

theorem corollary10_10 (L : Submodule R M) :
    ∃ k : ℕ, ∀ n ≥ k, I ^ n • ⊤ ⊓ L = I ^ (n - k) • (I ^ k • ⊤ ⊓ L) :=
  I.exists_pow_inf_eq_pow_smul L

theorem theorem10_11 (L : Submodule R M) :
    ∃ k : ℕ, ∀ n : ℕ, I ^ (n + k) • L ≤ I ^ n • ⊤ ⊓ L ∧
      I ^ (n + k) • ⊤ ⊓ L ≤ I ^ n • L := by
  apply (I.stableFiltration_stable L).bounded_difference
    ((I.stableFiltration_stable ⊤).inter_right (I.trivialFiltration L))
  change I ^ 0 • L = I ^ 0 • ⊤ ⊓ L
  simp

theorem theorem10_11_topology (L : Submodule R M) (U : Set M) :
    (∃ n : ℕ, ((I ^ n • L : Submodule R M) : Set M) ⊆ U) ↔
    ∃ n : ℕ, ((I ^ n • ⊤ ⊓ L : Submodule R M) : Set M) ⊆ U :=
  sameBasis (fun n => I ^ n • L) (fun n => I ^ n • ⊤ ⊓ L) (theorem10_11 I L) U

set_option linter.unusedSectionVars false in
theorem proposition10_12 [Module.Finite R N] [Module.Finite R P]
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hf : Function.Injective f)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (map I f) ∧ Function.Exact (map I f) (map I g) ∧
      Function.Surjective (map I g) :=
  ⟨map_injective I hf, map_exact hf he hg, map_surjective I hg⟩

theorem proposition10_14 : Module.Flat R (AdicCompletion I R) := inferInstance

theorem proposition10_16 [IsLocalRing R] :
    IsLocalRing (AdicCompletion (maximalIdeal R) R) ∧
    maximalIdeal (AdicCompletion (maximalIdeal R) R) =
      (maximalIdeal R).map (algebraMap R _) :=
  ⟨inferInstance, maximalIdeal_eq_map⟩

theorem theorem10_17 (x : M) :
    (of I M x = 0 ↔ x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M)) ∧
    (x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) ↔ ∃ a ∈ I, (1 + a) • x = 0) := by
  constructor
  · rw [Submodule.mem_iInf]
    constructor
    · intro h n
      have e := congrArg (fun z : AdicCompletion I M => z.val n) h
      exact (Submodule.Quotient.mk_eq_zero _).mp e
    · intro h
      ext n
      exact (Submodule.Quotient.mk_eq_zero _).mpr (h n)
  · rw [I.mem_iInf_smul_pow_eq_bot_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨-a.val, I.neg_mem a.property, by simp [add_smul, ha]⟩
    · rintro ⟨a, ha, e⟩
      rw [add_smul, one_smul, add_comm] at e
      exact ⟨⟨-a, I.neg_mem ha⟩, by simpa using congrArg Neg.neg (eq_neg_of_add_eq_zero_left e)⟩

theorem corollary10_18 [IsDomain R] (h : I ≠ ⊤) : ⨅ n : ℕ, I ^ n = ⊥ :=
  I.iInf_pow_eq_bot_of_isDomain h

theorem corollary10_19 (h : I ≤ Ring.jacobson R) :
    (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) = ⊥ :=
  I.iInf_pow_smul_eq_bot_of_le_jacobson h

theorem corollary10_20 [IsLocalRing R] :
    (⨅ n : ℕ, maximalIdeal R ^ n • ⊤ : Submodule R M) = ⊥ :=
  corollary10_19 _ (ringJacobson_eq_maximalIdeal R).ge

theorem corollary10_20_ring [IsLocalRing R] : ⨅ n : ℕ, maximalIdeal R ^ n = ⊥ :=
  Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top'

theorem theorem10_26 : IsNoetherianRing (AdicCompletion I R) := by
  have fg := I.fg_of_isNoetherianRing
  have := isAdicComplete_self I fg
  apply Chapter10.completeQuotient (algebraMap R (AdicCompletion I R)) _ (fg.map (algebraMap R (AdicCompletion I R)))
  intro y
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (evalOneₐ I z)
  refine ⟨x, Ideal.Quotient.eq.mpr ?_⟩
  rw [← ker_evalOneₐ_eq_map I fg, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (DFunLike.congr_fun (evalOneₐ_comp_algebraMap_eq_mk I) x).trans hx

theorem corollary10_27 (σ : Type*) [Finite σ] : IsNoetherianRing (MvPowerSeries σ R) :=
  inferInstance

end AtiyahMacdonald.Completions
