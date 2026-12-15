module

public import AtiyahMacdonald.Chapter04Annihilators
public import AtiyahMacdonald.Chapter01

public section

namespace AtiyahMacdonald.Chapter04.Exercises

open Ideal Submodule IsLocalization
open scoped Classical

variable {A : Type*} [CommRing A] {I J : Ideal A}

/-- Condition (L1), p. 56. -/
def L1 (A : Type*) [CommRing A] :=
  ∀ I : Ideal A, I ≠ ⊤ → ∀ (P : Ideal A) [P.IsPrime],
    ∃ x ∉ P, sat P.primeCompl I = I.colon {x}

/-- Condition (L2), p. 57. -/
def L2 (A : Type*) [CommRing A] :=
  ∀ (I : Ideal A) (S : ℕ → Submonoid A), Antitone S →
    ∃ n, ∀ m ≥ n, sat (S m) I = sat (S n) I

/-- Split off a primary component while enlarging the other factor
by an element outside its radical. -/
private theorem splitPrimary (h : L1 A) (hi : I ≠ ⊤) :
    ∃ Q B : Ideal A, Q.IsPrimary ∧ Q ⊓ B = I ∧ I < B ∧ ¬ B ≤ Q.radical := by
  obtain ⟨⟨P, hp⟩⟩ := Ideal.nonempty_minimalPrimes hi
  have := hp.1.1
  let f := algebraMap A (Localization.AtPrime P)
  let Q := sat P.primeCompl I
  have er : (I.map f).radical = P.map f :=
    IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes _ P I hp
  have hq : Q.IsPrimary := (maximalRadical
    (show (I.map f).radical.IsMaximal by rw [er]; exact IsLocalization.AtPrime.isMaximal_map P _)).comap f
  have eq : Q.radical = P := by
    change (Ideal.comap f (I.map f)).radical = P
    rw [← Ideal.comap_radical, er]
    exact under_map_of_isPrime_disjoint P.primeCompl _ this
      (Set.disjoint_left.mpr fun _ hs hx ↦ hs hx)
  obtain ⟨x, hx, hex⟩ := h I hi P
  let B := I ⊔ Ideal.span {x}
  have xb : x ∈ B := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have le : I ≤ Q := Ideal.le_comap_map
  refine ⟨Q, B, hq, le_antisymm ?_ (le_inf le le_sup_left),
    lt_of_le_not_ge le_sup_left (fun e ↦ hx (hp.1.2 (e xb))), fun e ↦ hx (eq ▸ e xb)⟩
  rintro z ⟨hz, hb⟩
  obtain ⟨a, ha, b, hbspan, rfl⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hbspan
  have hc : c ∈ Q := ((Ideal.isPrimary_iff.mp hq).2
    (show c * x ∈ Q by rw [mul_comm]; exact (Q.add_mem_iff_right (le ha)).mp hz)).resolve_right
      (fun he ↦ hx (eq ▸ he))
  exact I.add_mem ha (by rw [mul_comm]; exact mem_colon_singleton.mp (hex ▸ hc))

/-- 17. A maximal overideal omitting x cannot admit the split above
unless it already equals its primary factor. -/
theorem exercise17 (h : L1 A) (I : Ideal A) :
    I = sInf {J : Ideal A | J.IsPrimary ∧ I ≤ J} := by
  refine le_antisymm (le_sInf fun _ hj ↦ hj.2) ?_
  intro x hx
  by_contra hi
  have ex : ∃ J : Ideal A, I ≤ J ∧ Maximal (fun K : Ideal A ↦ x ∉ K) J := by
    refine zorn_le_nonempty₀ {K : Ideal A | x ∉ K} ?_ I hi
    intro c hc chain K hk
    have : Nonempty c := ⟨K, hk⟩
    refine ⟨sSup c, fun he ↦ ?_, fun _ ↦ le_sSup⟩
    obtain ⟨L, hl⟩ := (Submodule.mem_iSup_of_directed _ chain.directed).mp
      (sSup_eq_iSup' c ▸ he)
    exact hc L.property hl
  obtain ⟨J, hij, hj⟩ := ex
  obtain ⟨Q, B, hq, e, lt, _⟩ := splitPrimary h
    (show J ≠ ⊤ from fun he ↦ hj.1 (he.symm ▸ Submodule.mem_top))
  have xb : x ∈ B := by_contra fun hn ↦ lt.not_ge (hj.2 hn lt.le)
  exact hj.1 (e ▸ (show x ∈ Q ⊓ B from ⟨sInf_le (show Q ∈ {K : Ideal A | K.IsPrimary ∧ I ≤ K}
    from ⟨hq, hij.trans (e.ge.trans inf_le_left)⟩) hx, xb⟩))

private theorem satMono {S T : Submonoid A} (h : S ≤ T) : sat S I ≤ sat T I := by
  intro x hx
  obtain ⟨s, hs, he⟩ := (mem_sat S).mp hx
  exact (mem_sat T).mpr ⟨s, h hs, he⟩

private theorem oneDenominator (S : Submonoid A) (t : Finset (Ideal A))
    (ht : ∀ Q ∈ t, Q.IsPrimary) :
    ∃ s : S, ∀ x ∈ sat S (t.inf id), s.val * x ∈ t.inf id := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert Q t _ ih =>
    obtain ⟨s, hs⟩ := ih (fun J hj ↦ ht J (Finset.mem_insert_of_mem hj))
    have ex : ∃ u : S, ∀ x ∈ sat S Q, u.val * x ∈ Q := by
      by_cases hd : Disjoint (S : Set A) (Q.radical : Set A)
      · have e : sat S Q = Q := (avoidsRadical S (ht Q (by simp)) hd).2.2
        exact ⟨1, by simp [e]⟩
      · obtain ⟨x, hx, n, hn⟩ := Set.not_disjoint_iff.mp hd
        exact ⟨⟨x ^ n, S.pow_mem hx n⟩, fun y _ ↦ Q.mul_mem_right y hn⟩
    obtain ⟨u, hu⟩ := ex
    refine ⟨s * u, ?_⟩
    rw [Finset.inf_insert, id_eq, ← (exercise12 S S Q (t.inf id)).1]
    rintro x ⟨hx, hy⟩
    simp only [Submonoid.coe_mul]
    exact ⟨by rw [mul_assoc]; exact Q.mul_mem_left _ (hu x hx),
      by rw [mul_comm s.val, mul_assoc]; exact Ideal.mul_mem_left _ _ (hs x hy)⟩

private theorem conditionsOfDecomposition
    (h : ∀ I : Ideal A, ∃ t, I.IsMinimalPrimaryDecomposition t) : L1 A ∧ L2 A := by
  constructor
  · intro I _ P hp
    obtain ⟨t, ht⟩ := h I
    obtain ⟨s, hs⟩ := oneDenominator P.primeCompl t (fun _ hj ↦ ht.primary hj)
    rw [ht.inf_eq] at hs
    exact ⟨s, s.property, le_antisymm
      (fun x hx ↦ mem_colon_singleton.mpr (by rw [smul_eq_mul, mul_comm]; exact hs x hx))
      (fun x hx ↦ (mem_sat _).mpr ⟨s, s.property, by rw [mul_comm]; exact mem_colon_singleton.mp hx⟩)⟩
  · intro I S hS
    obtain ⟨t, ht⟩ := h I
    have hf : (Set.range fun n ↦ sat (S n) I).Finite :=
      (finiteSaturations ht).subset (by rintro _ ⟨n,rfl⟩; exact ⟨S n,rfl⟩)
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hf.exists_minimal (Set.range_nonempty _)
    exact ⟨n, fun m hm ↦ le_antisymm (satMono (hS hm))
      (hn (Set.mem_range_self m) (satMono (hS hm)))⟩

private theorem maximalRemainder {F B : Ideal A} (e : F ⊓ B = I) :
    ∃ J : Ideal A, B ≤ J ∧ Maximal (fun K ↦ F ⊓ K = I) J := by
  refine zorn_le_nonempty₀ {K : Ideal A | F ⊓ K = I} ?_ B e
  intro c hc chain K hk
  have : Nonempty c := ⟨K, hk⟩
  refine ⟨sSup c, le_antisymm ?_ ((hc hk).ge.trans (inf_le_inf_left F (le_sSup hk))), fun _ ↦ le_sSup⟩
  rintro x ⟨hx, he⟩
  obtain ⟨L, hl⟩ := (Submodule.mem_iSup_of_directed _ chain.directed).mp
    (sSup_eq_iSup' c ▸ he)
  exact (hc L.property).le (show x ∈ F ⊓ L.val from ⟨hx, hl⟩)

private def partialFamily (I : Ideal A) (t : Finset (Ideal A)) : Prop :=
  (∀ Q ∈ t, Q.IsPrimary) ∧
  ∃ B : Ideal A, t.inf id ⊓ B = I ∧ ∀ Q ∈ t, ¬ B ≤ Q.radical

private def denominators (t : Finset (Ideal A)) : Submonoid A where
  carrier := {x | ∀ Q ∈ t, Q.IsPrimary → x ∉ Q.radical}
  one_mem' := fun _ _ h he ↦ (Ideal.isPrime_radical h).ne_top
    (Ideal.eq_top_iff_one _ |>.mpr he)
  mul_mem' := fun ha hb Q hQ h he ↦
    ((Ideal.isPrime_radical h).mem_or_mem he).elim (ha Q hQ h) (hb Q hQ h)

private theorem partialSat {t : Finset (Ideal A)} (h : partialFamily I t) :
    sat (denominators t) I = t.inf id := by
  obtain ⟨ht, B, e, hB⟩ := h
  have ex : ∃ b ∈ B, b ∈ denominators t := by
    by_contra hn
    have sub : (B : Set A) ⊆ ⋃ Q ∈ t, (Q.radical : Set A) := by
      intro b hb
      by_contra h
      exact hn ⟨b, hb, fun Q hQ _ he ↦ h (Set.mem_biUnion hQ he)⟩
    obtain ⟨Q, hQ, le⟩ := Chapter01.primeAvoidance Ideal.radical t
      (fun Q hQ ↦ Ideal.isPrime_radical (ht Q hQ)) B sub
    exact hB Q hQ le
  obtain ⟨b, hb, hd⟩ := ex
  rw [← e]
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, he⟩ := (mem_sat _).mp hx
    rw [Submodule.mem_finsetInf]
    intro Q hQ
    have hq := ht Q hQ
    exact ((Ideal.isPrimary_iff.mp hq).2 (show x * s ∈ Q by
      rw [mul_comm]; exact Submodule.mem_finsetInf.mp he.1 Q hQ)).resolve_right (hs Q hQ hq)
  · exact fun x hx ↦ (mem_sat _).mpr ⟨b, hd, Ideal.mul_mem_left _ b hx, B.mul_mem_right x hb⟩

private theorem extendFamily (h : L1 A) (no : ¬ ∃ t, I.IsMinimalPrimaryDecomposition t)
    {t : Finset (Ideal A)} (ht : partialFamily I t) :
    ∃ u, partialFamily I u ∧ t ⊆ u ∧ u.inf id < t.inf id := by
  obtain ⟨prim, B, e, avoid⟩ := ht
  obtain ⟨J, hb, hj⟩ := maximalRemainder e
  have ne : J ≠ ⊤ := by
    rintro rfl
    exact no (reduceDecomposition (by simpa using hj.1 : t.inf id = I) prim)
  obtain ⟨Q, K, hq, eq, lt, hK⟩ := splitPrimary h ne
  refine ⟨insert Q t, ⟨?_, K, ?_, ?_⟩, Finset.subset_insert .., ?_⟩
  · simpa using And.intro hq prim
  · rw [Finset.inf_insert, id_eq, inf_comm Q, inf_assoc, eq, hj.1]
  · intro R hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hK
    · exact fun he ↦ avoid R hr (hb.trans (lt.le.trans he))
  · rw [Finset.inf_insert, id_eq]
    refine lt_of_le_not_ge inf_le_right fun le ↦ lt.not_ge (hj.2 ?_ lt.le)
    rw [← hj.1, ← eq, ← inf_assoc, inf_eq_left.mpr (le.trans inf_le_left)]

/-- 18. The sequence of finite families strictly decreases the corresponding
saturations as long as no finite decomposition exists. -/
theorem exercise18 :
    (∀ I : Ideal A, ∃ t, I.IsMinimalPrimaryDecomposition t) ↔ L1 A ∧ L2 A := by
  refine ⟨conditionsOfDecomposition, ?_⟩
  rintro ⟨h, stab⟩ I
  by_contra no
  let T := {t : Finset (Ideal A) // partialFamily I t}
  have step (t : T) : ∃ u : T, t.val ⊆ u.val ∧ u.val.inf id < t.val.inf id := by
    obtain ⟨u, hu, sub, lt⟩ := extendFamily h no t.property
    exact ⟨⟨u, hu⟩, sub, lt⟩
  choose next hn using step
  let start : T := ⟨∅, by exact ⟨by simp, I, by simp⟩⟩
  let f : ℕ → T := Nat.rec start (fun _ t ↦ next t)
  have mono : Antitone (fun n ↦ denominators (f n).val) :=
    antitone_nat_of_succ_le fun n ↦ by intro x hx Q hQ; exact hx Q ((hn (f n)).1 hQ)
  obtain ⟨n, he⟩ := stab I _ mono
  have eq := he (n + 1) (Nat.le_succ _)
  rw [partialSat (f (n+1)).property, partialSat (f n).property] at eq
  exact (hn (f n)).2.ne eq

end AtiyahMacdonald.Chapter04.Exercises
