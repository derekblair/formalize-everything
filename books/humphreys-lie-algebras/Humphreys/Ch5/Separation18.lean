import Humphreys.Ch5.Triangular18

/-! # §18.3. The additional Serre relations do not collapse the Cartan space -/
noncomputable section
namespace HumphreysCh5
open LieAlgebra LieSubalgebra PreSerre
variable (K : Type*) [Field K] {I L : Type*} [LieRing L] [LieAlgebra K L]
  {A : Matrix I I ℤ} {h e f : I → L}

/-- Close the negative Serre words under just the lowering operators. -/
inductive Desc (A : Matrix I I ℤ) (f : I → L) : L → Prop
  | rel (i j : I) (hij : i ≠ j) :
      Desc A f ((ad K L (f i) ^ ((-A i j).toNat+1)) (f j))
  | lower (i : I) {v} : Desc A f v → Desc A f ⁅f i,v⁆

def negative (A : Matrix I I ℤ) (f : I → L) : Submodule K L :=
  Submodule.span K {x | Desc K A f x}

private theorem desc_lie (k : I) {x : L} (hx : x ∈ negative K A f) :
    ⁅f k,x⁆ ∈ negative K A f := by
  induction hx using Submodule.span_induction with
  | mem v hv => exact Submodule.subset_span (Desc.lower k hv)
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | smul r v _ hv => rw [lie_smul]; exact Submodule.smul_mem _ _ hv

private theorem desc_eigen (s : Initial A h e f) (k : I) {x : L} (hx : Desc K A f x) :
    ∃ c : K, ⁅h k,x⁆ = c • x := by
  have step (i : I) (v : L) (hv : ∃ c : K, ⁅h k,v⁆ = c • v) :
      ∃ c : K, ⁅h k,⁅f i,v⁆⁆ = c • ⁅f i,v⁆ := by
    obtain ⟨c,hc⟩ := hv
    refine ⟨-(A k i : K)+c,?_⟩
    rw [leibniz_lie,s.hf,hc,← Int.cast_smul_eq_zsmul K,neg_lie,smul_lie,lie_smul,add_smul,neg_smul]
  induction hx with
  | rel i j hij =>
    generalize (-A i j).toNat+1 = n
    induction n with
    | zero => exact ⟨-(A k j : K), by simp [s.hf,Int.cast_smul_eq_zsmul]⟩
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ad_apply]; exact step i _ ih
  | lower i _ ih => exact step i _ ih

theorem negative_le : negative K A f ≤ (lieSpan K L (Set.range f) : Submodule K L) := by
  apply Submodule.span_le.mpr
  intro x hx
  change Desc K A f x at hx
  have mem (i : I) : f i ∈ lieSpan K L (Set.range f) := subset_lieSpan ⟨i,rfl⟩
  change x ∈ lieSpan K L (Set.range f)
  induction hx with
  | rel i j hij =>
    generalize (-A i j).toNat+1 = n
    induction n with
    | zero => simpa using mem j
    | succ n ih => rw [pow_succ',mul_apply_eq_comp,ad_apply]; exact lie_mem _ (mem i) ih
  | lower i _ ih => exact lie_mem _ (mem i) ih

variable [CharZero K]

def negativeIdeal (s : Initial A h e f) (span : lieSpan K L (Set.range e ∪ Set.range f) = ⊤)
    (hd : ∀ i, A i i = 2) (ha : ∀ i j, i ≠ j → A i j ≤ 0)
    (hz : ∀ i j, A i j = 0 → A j i = 0) : LieIdeal K L where
  toSubmodule := negative K A f
  lie_mem := by
    let N := negative K A f
    have pos (k : I) {v : L} (hv : Desc K A f v) : ⁅e k,v⁆ ∈ N := by
      induction hv with
      | rel i j hij => rw [lemma_18_3 K s (hd i) hij (ha i j hij) (hz i j)]; exact N.zero_mem
      | @lower i v hv ih =>
        rw [leibniz_lie]
        refine N.add_mem ?_ (desc_lie K i ih)
        by_cases hk : k = i
        · subst k
          obtain ⟨c,hc⟩ := desc_eigen K s i hv
          rw [s.ef,hc]
          exact N.smul_mem _ (Submodule.subset_span hv)
        rw [s.off k i hk,zero_lie]
        exact N.zero_mem
    intro x
    have hx : x ∈ lieSpan K L (Set.range e ∪ Set.range f) := by rw [span]; trivial
    change ∀ {v : L}, v ∈ N → ⁅x,v⁆ ∈ N
    induction hx using lieSpan_induction with
    | mem x hx =>
      intro v hv
      rcases hx with (⟨k,rfl⟩|⟨k,rfl⟩)
      · induction hv using Submodule.span_induction with
        | mem v hv => exact pos k hv
        | zero => rw [lie_zero]; exact N.zero_mem
        | add _ _ _ _ h₁ h₂ => rw [lie_add]; exact N.add_mem h₁ h₂
        | smul a _ _ hv => rw [lie_smul]; exact N.smul_mem a hv
      · exact desc_lie K k hv
    | zero => intro v _; rw [zero_lie]; exact N.zero_mem
    | add _ _ _ _ h₁ h₂ => intro v hv; rw [add_lie]; exact N.add_mem (h₁ hv) (h₂ hv)
    | smul a _ _ hv => intro v h; rw [smul_lie]; exact N.smul_mem a (hv h)
    | lie x y _ _ h₁ h₂ =>
      intro v hv
      rw [lie_lie]
      exact N.sub_mem (h₁ (h₂ hv)) (h₂ (h₁ hv))

theorem serreIdeal_le_halves (s : Initial A h e f) (span : lieSpan K L (Set.range e ∪ Set.range f) = ⊤)
    (hd : ∀ i, A i i = 2) (ha : ∀ i j, i ≠ j → A i j ≤ 0)
    (hz : ∀ i j, A i j = 0 → A j i = 0) :
    (serreIdeal K e f A).toSubmodule ≤ (lieSpan K L (Set.range f) : Submodule K L) ⊔
      (lieSpan K L (Set.range e) : Submodule K L) := by
  let J := negativeIdeal K s span hd ha hz
  let P := negativeIdeal K s.flip (by rw [Set.union_comm]; exact span) hd ha hz
  have sub : serreIdeal K e f A ≤ J ⊔ P := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro _ ⟨i,j,hij,rfl|rfl⟩
    · exact LieSubmodule.mem_sup_right (show _ ∈ negative K A e from
        Submodule.subset_span (Desc.rel i j hij))
    · exact LieSubmodule.mem_sup_left (show _ ∈ negative K A f from
        Submodule.subset_span (Desc.rel i j hij))
  exact le_trans (show (serreIdeal K e f A).toSubmodule ≤ J.toSubmodule ⊔ P.toSubmodule from sub)
    (sup_le_sup (negative_le K) (negative_le K))

omit [CharZero K] in
private theorem quotient_relation (e f : I → L) (A : Matrix I I ℤ)
    (J : LieIdeal K L) (hle : serreIdeal K e f A ≤ J) (i j : I) :
    (ad K (L ⧸ J) (J.mkQ (e i)) ^ (-A i j).toNat) ⁅J.mkQ (e i),J.mkQ (e j)⁆ = 0 ∧
    (ad K (L ⧸ J) (J.mkQ (f i)) ^ (-A i j).toNat) ⁅J.mkQ (f i),J.mkQ (f j)⁆ = 0 := by
  by_cases hij : i = j
  · subst j; simp
  constructor
  · rw [← J.mkQ.map_lie,← LieHom.map_ad_pow,J.mkQ_eq_zero]
    apply hle
    exact LieSubmodule.subset_lieSpan ⟨i,j,hij,Or.inl (by rw [pow_succ,mul_apply_eq_comp,ad_apply])⟩
  · rw [← J.mkQ.map_lie,← LieHom.map_ad_pow,J.mkQ_eq_zero]
    apply hle
    exact LieSubmodule.subset_lieSpan ⟨i,j,hij,Or.inr (by rw [pow_succ,mul_apply_eq_comp,ad_apply])⟩

open TauCeti in
theorem serreH_independent [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (hn : A.Nondegenerate) (hd : ∀ i, A i i = 2)
    (ha : ∀ i j, i ≠ j → A i j ≤ 0) (hz : ∀ i j, A i j = 0 → A j i = 0) :
    LinearIndependent K (serreH K A) := by
  let J := serreIdeal K (X K A) (Y K A) A
  let q := J.mkQ
  have s := (initial K A).map q
  have rel := quotient_relation K (X K A) (Y K A) A J le_rfl
  have sys : IsSerreSystem K A (q ∘ H K A) (q ∘ X K A) (q ∘ Y K A) :=
    ⟨s.hh,s.ef,s.off,s.he,s.hf,fun i j => (rel i j).1,fun i j => (rel i j).2⟩
  apply LinearIndependent.of_comp (serreLift sys).toLinearMap
  have eq : (serreLift sys).toLinearMap ∘ serreH K A = q.toLinearMap ∘ H K A :=
    funext fun i => serreLift_serreH sys i
  rw [eq]
  obtain ⟨li,_,hs,hi,_⟩ := theorem_18_2 K A hn hd
  apply li.map
  have hdis := (iSupIndep_fin_three.mp hi).1
  have hdis' := LieSubmodule.disjoint_toSubmodule.mpr hdis
  rw [← hs]
  apply Disjoint.mono_right (show LinearMap.ker q.toLinearMap ≤ J.toSubmodule from
    fun _ hx => J.mkQ_eq_zero.mp hx)
  exact Disjoint.mono_right (serreIdeal_le_halves K (initial K A) (preSerre_span K A) hd ha hz) hdis'

end HumphreysCh5
