module

public import AtiyahMacdonald.Chapter10Filtration
public import AtiyahMacdonald.Chapter10Hilbert
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.SpanRankOperations

@[expose] public section
namespace AtiyahMacdonald.Chapter10

open IsLocalRing PowerSeries
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

noncomputable def colength (U : Submodule A M) : ℤ :=
  (Module.length A (M ⧸ U)).toNat

private theorem splitLength (U V : Submodule A M) (f : M →ₗ[A] M)
    (hv : IsFiniteLength A (M ⧸ V)) :
    colength V = (Module.length A (U ⧸ (V.comap f).comap U.subtype)).toNat +
      colength (V ⊔ U.map f) := by
  let g := V.mkQ.comp (f.comp U.subtype)
  have e := Module.length_eq_add_of_exact g.range.subtype g.range.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [← g.quotKerEquivRange.length_eq] at e
  have hk : g.ker = (V.comap f).comap U.subtype := by
    ext x; simp [g, Submodule.Quotient.mk_eq_zero]
  have hr : g.range = (U.map f).map V.mkQ := by
    unfold g; rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  rw [hk, hr] at e
  rw [(Submodule.quotientQuotientEquivQuotientSup V (U.map f)).length_eq] at e
  have ht := Module.length_ne_top_iff.mpr hv
  rw [e] at ht
  unfold colength
  rw [e, ENat.toNat_add (fun h => ht (by rw [h, top_add])) (fun h => ht (by rw [h, add_top]))]
  simp

theorem colengthDifference (U V : Submodule A M) (f : M →ₗ[A] M)
    (hv : IsFiniteLength A (M ⧸ V))
    (hk : IsFiniteLength A (M ⧸ (U ⊓ V.comap f))) :
    colength (U ⊓ V.comap f) - colength U = colength V - colength (V ⊔ U.map f) := by
  have e := splitLength U _ LinearMap.id hk
  have he : ((U ⊓ V.comap f).comap LinearMap.id).comap U.subtype = (V.comap f).comap U.subtype := by
    ext x; simp
  rw [he, Submodule.map_id, sup_of_le_right inf_le_left] at e
  rw [e, splitLength U V f hv]
  omega

variable {q : Ideal A} [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A M]

omit [IsNoetherianRing A] [IsLocalRing A] [Module.Finite A M] in
private theorem spanAction {s : Set A} (gen : Ideal.span s = q)
    {U V : Submodule A M} (h : ∀ i : s, U.map (i.val • LinearMap.id) ≤ V) : q • U ≤ V := by
  rw [← gen, Submodule.smul_le]
  intro r hr x hx
  induction hr using Submodule.span_induction with
  | mem a ha => exact h ⟨a, ha⟩ ⟨x, hx, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [add_smul]; exact V.add_mem ha hb
  | smul a b _ hb => rw [smul_assoc]; exact V.smul_mem a hb

private def layers (F : q.Filtration M) : GradedData A M q.generators where
  part := F.N
  finite _ := IsNoetherian.noetherian _
  wt _ := 1
  pos _ := one_pos
  op i := i.val • LinearMap.id
  comm i j x := smul_comm i.val j.val x
  action i n := by
    rintro _ ⟨x, hx, rfl⟩
    exact F.smul_le n (Submodule.smul_mem_smul
      (show i.val ∈ q from q.span_generators.le (Submodule.subset_span i.property)) hx)

private theorem layerLaw (hq : q.radical = maximalIdeal A) (F : q.Filtration M)
    (hF : F.N 0 = ⊤) (stable : F.Stable) :
    (layers F).IntervalLaw (fun U => -colength U) (fun n => F.N (n + 1)) := by
  constructor
  · intro P Q hp _ le bl kill
    let G : q.Filtration M :=
      { N := P
        mono := fun n => (hp.1 (n+1)).trans ((bl n).trans (le n))
        smul_le := fun n => spanAction q.span_generators (fun i => hp.2 i n) }
    obtain ⟨b, hb⟩ := stable.of_le (F' := G) hp.1
    let H := GradedData.series (fun U => -colength U) P Q
    refine ⟨trunc (b+1) H, ?_⟩
    ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split
    · rfl
    · next hn =>
      obtain _ | n := n
      · omega
      have eq : P (n+1) = Q (n+1) := by
        refine le_antisymm ?_ (le _)
        change G.N (n+1) ≤ _
        rw [← hb n (by omega)]
        exact spanAction q.span_generators (fun i => kill i n)
      simp [GradedData.series, eq]
  · intro P Q hp hQ le bl i n
    have fin (k : ℕ) := filtrationLength hq F hF (k+1)
    have e := colengthDifference (P n) (Q (n+1)) ((layers F).op i)
      ((fin _).of_surjective (Submodule.factor_surjective (bl (n+1))))
      ((fin n).of_surjective (Submodule.factor_surjective
        ((bl n).trans (le_inf (le n) (Submodule.map_le_iff_le_comap.mp (hQ.2 i n))))))
    change -colength (P n) - -colength (P n ⊓ (Q (n+1)).comap ((layers F).op i)) =
      -colength (Q (n+1) ⊔ (P n).map ((layers F).op i)) - -colength (Q (n+1))
    omega

open Filter

/-- A polynomial representing eventual quotient lengths. -/
def Represents (F : q.Filtration M) (p : Polynomial ℚ) : Prop :=
  ∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = (colength (F.N n) : ℚ)

/-- 11.4(ii). Summation of the lengths of the successive layers adds one
factor of 1-t to the denominator. -/
theorem filtrationPolynomial (hq : q.radical = maximalIdeal A) (F : q.Filtration M)
    (hF : F.N 0 = ⊤) (stable : F.Stable) :
    ∃ p : Polynomial ℚ, Represents F p ∧ p.natDegree ≤ q.spanFinrank := by
  classical
  let := (IsNoetherian.noetherian q).finite_generators.fintype
  have hc : Fintype.card q.generators = q.spanFinrank := by
    rw [← (IsNoetherian.noetherian q).generators_ncard, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let D := layers F
  have hb : D.Stable (fun n => F.N (n+1)) :=
    ⟨F.mono, fun i n => D.action i (n+1)⟩
  obtain ⟨p, hp⟩ := D.rational _ (layerLaw hq F hF stable) Finset.univ
    (P := F.N) ⟨le_rfl, D.action⟩ hb F.mono le_rfl (by simp)
  let L := PowerSeries.mk fun n => colength (F.N n)
  let H := GradedData.series (fun U => -colength U) F.N (fun n => F.N (n+1))
  have he : L * (1 - X) = H * X := by
    ext n
    rw [mul_sub, mul_one, map_sub, ← pow_one (X : PowerSeries ℤ), coeff_mul_X_pow',
      coeff_mul_X_pow']
    cases n with
    | zero => simp [L, hF, colength]
    | succ n => simp [L, H, GradedData.series]; omega
  have h : L * (1 - X) ^ (q.spanFinrank + 1) = ((p * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) := by
    have hprod : H * (1 - X : PowerSeries ℤ) ^ q.spanFinrank = p := by
      simpa only [show D.wt = fun _ => 1 from rfl, pow_one, Finset.prod_const, Finset.card_univ,
        hc] using hp
    rw [pow_succ', ← mul_assoc, he, mul_right_comm, hprod]
    simp
  let g := (p * Polynomial.X).map (Int.castRingHom ℚ)
  obtain ⟨ev, deg⟩ := coefficientPolynomial (PowerSeries.map (Int.castRingHom ℚ) L)
    g (q.spanFinrank + 1) (by simpa [g] using congrArg (PowerSeries.map (Int.castRingHom ℚ)) h)
  refine ⟨g.hilbertPoly (q.spanFinrank + 1), ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop g.natDegree] with n hn
    simpa [L] using (ev n hn).symm
  · unfold degreeSucc pole at deg
    split at deg
    · next hz => simp [hz]
    · split at deg <;> omega

/-- 11.5. -/
theorem characteristicPolynomial (hq : q.radical = maximalIdeal A) :
    ∃ p : Polynomial ℚ, (∀ᶠ n : ℕ in atTop, p.eval (n : ℚ) = (colength (q ^ n) : ℚ)) ∧
      p.natDegree ≤ q.spanFinrank := by
  simpa [Represents, Ideal.stableFiltration, smul_eq_mul] using
    filtrationPolynomial hq (q.stableFiltration (⊤ : Ideal A)) (by simp [Ideal.stableFiltration])
      (q.stableFiltration_stable _)

end AtiyahMacdonald.Chapter10
