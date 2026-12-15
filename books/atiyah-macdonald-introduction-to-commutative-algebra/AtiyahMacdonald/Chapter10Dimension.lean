module

public import AtiyahMacdonald.Chapter10Drop

@[expose] public section
namespace AtiyahMacdonald.Chapter10

open Filter Polynomial IsLocalRing
variable {A : Type*} [CommRing A] {p r : Polynomial ℚ}

theorem Samuel.equiv {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] {q : Ideal A} (h : Samuel q M p) (e : M ≃ₗ[A] N) :
    Samuel q N p := by
  filter_upwards [h] with n hn
  rw [hn]
  have hm : (q ^ n • (⊤ : Submodule A M)).map e.toLinearMap = q ^ n • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  unfold colength
  rw [(Submodule.Quotient.equiv _ _ e hm).length_eq]

variable [IsNoetherianRing A] [IsLocalRing A]

private theorem primeSamuelNe (P : Ideal A) [P.IsPrime]
    (h : Samuel (maximalIdeal A) (A ⧸ P) r) : r ≠ 0 := by
  obtain ⟨n, e, hn⟩ := (((quotientSamuel P).mp h).and (eventually_gt_atTop 0)).exists
  have le : P ⊔ maximalIdeal A ^ n • (⊤ : Ideal A) ≤ maximalIdeal A :=
    sup_le (le_maximalIdeal Ideal.IsPrime.ne_top')
      ((Ideal.mul_top _).le.trans (Ideal.pow_le_self hn.ne'))
  have ne := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top le
  have nt := Ideal.Quotient.nontrivial_iff.mpr ne
  have fin := (finitePower (M := A) (maxRadical A) n).of_surjective
    (Submodule.factor_surjective (show maximalIdeal A ^ n • (⊤ : Ideal A) ≤
      P ⊔ maximalIdeal A ^ n • (⊤ : Ideal A) from le_sup_right))
  intro hz
  rw [hz, eval_zero, colength] at e
  have eq := (ENat.toNat_eq_zero.mp (show (Module.length A
    (A ⧸ (P ⊔ maximalIdeal A ^ n • (⊤ : Ideal A)))).toNat = 0 by exact_mod_cast e.symm)).resolve_right
    (Module.length_ne_top_iff.mpr fin)
  exact (not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp eq)) nt

private theorem primeStep (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (lt : P < Q)
    (hp : Samuel (maximalIdeal A) (A ⧸ P) p) (hr : Samuel (maximalIdeal A) (A ⧸ Q) r) :
    r.natDegree < p.natDegree := by
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt lt
  let f : (A ⧸ P) →ₗ[A] (A ⧸ P) := x • LinearMap.id
  have hf : Function.Injective f := by
    intro a b h
    change x • a = x • b at h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.mp hx') h
  let N := Submodule.map P.mkQ Q
  have hn : f.range ≤ N := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨y, rfl⟩ := P.mkQ_surjective y
    exact ⟨x • y, Q.mul_mem_right _ hx, map_smul P.mkQ x y⟩
  have e := degreeDrop (maxRadical A) f hf N hn hp
    (hr.equiv (Submodule.quotientQuotientEquivQuotient P Q lt.le).symm)
  exact natDegree_lt_natDegree (primeSamuelNe Q hr)
    (e.resolve_right fun h => primeSamuelNe Q hr h.2)

/-- 11.10. Each descent in a prime chain raises the degree of the cyclic quotient. -/
theorem dimensionLower (hp : Characteristic (maximalIdeal A) p) :
    ringKrullDim A ≤ p.natDegree := by
  have aux (P : PrimeSpectrum A) : ∀ r, Samuel (maximalIdeal A) (A ⧸ P.asIdeal) r →
      Order.height P + r.natDegree ≤ (p.natDegree : ℕ∞) := by
    have := (primeDescent A).2
    induction P using WellFoundedLT.induction with
    | ind P ih =>
      intro r hr
      rw [Order.height_eq_iSup_lt_height]
      have base : r.natDegree ≤ p.natDegree := by
        apply natDegree_le_natDegree
        apply (compareGrowth ?_).1
        filter_upwards [(quotientSamuel _).mp hr, hp] with n hn hm
        rw [hn, hm, show maximalIdeal A ^ n • (⊤ : Ideal A) = maximalIdeal A ^ n from
          Ideal.mul_top _]
        exact ⟨colengthNonneg _, colengthAnti le_sup_right (powerLength (maxRadical A) _)⟩
      refine le_trans (b := (↑p.natDegree - ↑r.natDegree : ℕ∞) + ↑r.natDegree)
        (add_le_add_left ?_ _) (tsub_add_cancel_of_le (by exact_mod_cast base)).le
      apply iSup₂_le
      intro Q hQ
      obtain ⟨s, hs⟩ := samuelExists (maxRadical A) (A ⧸ Q.asIdeal)
      have lt := primeStep Q.asIdeal P.asIdeal hQ hs hr
      apply ENat.le_sub_of_add_le_right (by simp)
      rw [add_assoc]
      exact le_trans (add_le_add_right (by exact_mod_cast (show 1 + r.natDegree ≤ s.natDegree by omega))
        _) (ih Q hQ s hs)
  obtain ⟨r, hr⟩ := samuelExists (maxRadical A) (A ⧸ maximalIdeal A)
  have h := aux ⟨maximalIdeal A, inferInstance⟩ r hr
  rw [← maximalIdeal_height_eq_ringKrullDim]
  rw [← PrimeSpectrum.height_eq_orderHeight] at h
  exact WithBot.coe_le_coe.mpr (le_trans le_self_add h)

/-- 11.7, for every primary ideal with maximal radical. -/
theorem degreeUpper (hp : Characteristic (maximalIdeal A) p)
    (q : Ideal A) (hq : q.radical = maximalIdeal A) : p.natDegree ≤ q.spanFinrank := by
  obtain ⟨r, hr, le⟩ := characteristicPolynomial hq
  exact (natDegree_le_natDegree (degreeInvariance hq hr hp).ge).trans le

/-- 11.14. The minimum is attained and equals both the dimension and the degree. -/
theorem dimensionTheorem (hp : Characteristic (maximalIdeal A) p) :
    ringKrullDim A = p.natDegree ∧
    IsLeast {n : ℕ | ∃ q : Ideal A, q.IsPrimary ∧ q.radical = maximalIdeal A ∧ q.spanFinrank = n}
      p.natDegree := by
  obtain ⟨s, hpri, hrad, hc⟩ := parameters A
  have l := degreeUpper hp _ hrad
  have u : (Ideal.span (s : Set A)).spanFinrank ≤ s.card := by
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite (R := A) s.finite_toSet
  have v : s.card ≤ p.natDegree := by exact_mod_cast hc.trans_le (dimensionLower hp)
  refine ⟨hc.symm.trans (by rw [show s.card = p.natDegree by omega]),
    ⟨_, hpri, hrad, by omega⟩, ?_⟩
  rintro _ ⟨q, _, hq, rfl⟩
  exact degreeUpper hp q hq

/-- 11.9. For a unit the quotient is zero, with identically zero length. -/
theorem regularCharacteristic (hp : Characteristic (maximalIdeal A) p)
    (x : A) (hx : x ∈ nonZeroDivisors A)
    (hr : Samuel (maximalIdeal A) (A ⧸ Ideal.span {x}) r) : r.degree < p.degree := by
  have hs : Samuel (maximalIdeal A) A p := by
    filter_upwards [hp] with n hn
    rwa [show maximalIdeal A ^ n • (⊤ : Ideal A) = maximalIdeal A ^ n from Ideal.mul_top _]
  let f : A →ₗ[A] A := x • LinearMap.id
  have inj : Function.Injective f := by
    intro a b h
    apply sub_eq_zero.mp
    apply hx.1
    rw [mul_sub, sub_eq_zero]
    exact h
  have le : f.range ≤ Ideal.span {x} := by
    rintro _ ⟨a, rfl⟩
    exact Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self x)
  have ne : p ≠ 0 := by
    obtain ⟨n, e, hn⟩ := (hp.and (eventually_gt_atTop 0)).exists
    intro hz
    rw [hz, eval_zero, colength] at e
    have l := (ENat.toNat_eq_zero.mp (show
      (Module.length A (A ⧸ maximalIdeal A ^ n)).toNat = 0 by exact_mod_cast e.symm)).resolve_right
      (Module.length_ne_top_iff.mpr (powerLength (maxRadical A) n))
    have nt := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top (Ideal.pow_le_self hn.ne'))
    exact (not_nontrivial_iff_subsingleton.mpr (Module.length_eq_zero_iff.mp l)) nt
  exact (degreeDrop (maxRadical A) f inj _ le hs hr).resolve_right fun h => ne h.1

end AtiyahMacdonald.Chapter10
