import Humphreys.Ch1.Definitions1
import Humphreys.Ch1.Exercises1
import Humphreys.Ch1.IdealsAndHomomorphisms2
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Engel
import Mathlib.Algebra.Lie.Semisimple.Defs
import TauCeti.Algebra.Lie.Solvable.Basic
import TauCeti.Algebra.Lie.Nilradical
import TauCeti.Algebra.Lie.AffineLine
import TauCeti.Algebra.Lie.GeneralLinear.Borel
import TauCeti.Algebra.Lie.Subalgebra.Normalizer

/-!
# Humphreys Chapter I, §3: Solvable and Nilpotent Lie Algebras (pp. 10–14)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter I, §3 (§3.1 Solvability,
§3.2 Nilpotency, §3.3 Proof of Engel's Theorem, Propositions 3.1–3.2, Lemmas 3.2–3.3,
Theorems 3.2–3.3, Corollary 3.3, and Exercises 3.1–3.10).

## Main contents

* **§3.1 (pp. 10–11):** Derived series, solvability, explicit level-filtration bound and
  solvability of `t(n, F)`, **Proposition 3.1 (a)–(c)**, solvable radical `Rad L`
  (`LieAlgebra.radical`), semisimplicity (`LieAlgebra.HasTrivialRadical`: simple ⟹ semisimple,
  `0` is semisimple, `L ⧸ Rad L` is semisimple).
* **§3.2 (pp. 11–12):** Descending central series, nilpotency, `L^(i) ≤ L^i` (nilpotent ⟹
  solvable), `t(n, F)` non-nilpotent for `n ≥ 2`, `n(n, F)` nilpotent, **Proposition 3.2 (a)–(c)**,
  `ad`-nilpotency, **Theorem 3.2 (Engel's Theorem)**, **Lemma 3.2**, and the `I_n` warning
  counterexample (`ad`-nilpotent without being nilpotent).
* **§3.3 (pp. 12–13):** **Theorem 3.3** (nilpotent linear Lie algebra on finite-dimensional `V ≠ 0`
  has nonzero common kernel vector), **Corollary 3.3** (invariant strictly-lowering complete flag
  AND basis putting all matrices of `L` in `n(n, F)`), and **Lemma 3.3** (`L` nilpotent, `K ◁ L`,
  `K ≠ 0 ⟹ K ∩ Z(L) ≠ 0`).
* **Exercises 3.1–3.10 (p. 14):** All 10 exercises formalized, including kernel-proved
  counterexamples (`L = 0`) and repaired theorems (`[Nontrivial L]`) for fidelity holds
  **Ex. 3.8** and **Ex. 3.9**.
-/

open Matrix LieAlgebra LieSubmodule

namespace HumphreysCh1

open scoped HumphreysCh1.AssocLie

/-! ## §3.1 Solvability (pp. 10–11) -/

section Solvability

variable {F : Type*} [Field F]

/-- §3.1 (p. 10): Abelian implies solvable; simple implies non-solvable. -/
theorem isSolvable_of_isLieAbelian {L : Type*} [LieRing L] [LieAlgebra F L] [IsLieAbelian L] :
    LieAlgebra.IsSolvable L :=
  inferInstance

theorem not_isSolvable_of_isSimple {L : Type*} [LieRing L] [LieAlgebra F L]
    [hS : LieAlgebra.IsSimple F L] : ¬ LieAlgebra.IsSolvable L := by
  intro hsol
  have hnt : Nontrivial L := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hS.non_abelian ⟨fun x y => Subsingleton.elim _ _⟩
  have hlt := LieAlgebra.derivedSeries_lt_top_of_solvable (R := F) (L := L)
  have htop := (simple_center_eq_bot_and_derived_eq_top (F := F) (L := L)).2
  exact hlt.ne htop

/-- §3.1 (pp. 10–11): Level-`k` strictly upper triangular submodule of `gl(n, F)`:
matrices `A` with `A i j = 0` whenever `j < i + k` (in `ℕ`), i.e., nonzero entries have
`j - i ≥ k`. -/
def levelSubmodule (n k : ℕ) (F : Type*) [Field F] :
    Submodule F (Matrix (Fin n) (Fin n) F) where
  carrier := {A | ∀ i j : Fin n, (j : ℕ) < (i : ℕ) + k → A i j = 0}
  add_mem' {A B} hA hB i j hij := by simp [hA i j hij, hB i j hij]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA i j hij := by simp [hA i j hij]

/-- Product of a level-`k` matrix and a level-`l` matrix has level `k + l`. -/
theorem mul_mem_levelSubmodule {n k l : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ levelSubmodule n k F) (hB : B ∈ levelSubmodule n l F) :
    A * B ∈ levelSubmodule n (k + l) F := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hir : (r : ℕ) < (i : ℕ) + k
  · rw [hA i r hir, zero_mul]
  · rw [hB r j (by omega), mul_zero]

/-- Bracket of a level-`k` matrix and a level-`l` matrix has level `k + l`. -/
theorem lie_mem_levelSubmodule {n k l : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    (hA : A ∈ levelSubmodule n k F) (hB : B ∈ levelSubmodule n l F) :
    ⁅A, B⁆ ∈ levelSubmodule n (k + l) F := by
  rw [LieRing.of_associative_ring_bracket]
  have h1 := mul_mem_levelSubmodule hA hB
  have h2 : B * A ∈ levelSubmodule n (k + l) F := by
    rw [add_comm]
    exact mul_mem_levelSubmodule hB hA
  exact (levelSubmodule n (k + l) F).sub_mem h1 h2

/-- §3.1 (p. 11): Explicit derived-series level bound for `t(n, F)`:
for every `i : ℕ`, the `(i + 1)`-st derived ideal `t(n, F)^(i + 1)` lies in `levelSubmodule n (2^i)`.
In particular `t(n, F)^(i + 1) = ⊥` whenever `n ≤ 2^i`. -/
theorem derivedSeries_upperTriangular_le_level (n i : ℕ) :
    ((LieAlgebra.derivedSeries F (upperTriangularLie n F) (i + 1)).toSubmodule.map
        (upperTriangularLie n F).toSubmodule.subtype) ≤
      levelSubmodule n (2 ^ i) F := by
  induction i with
  | zero =>
    rintro _ ⟨X, hX, rfl⟩
    have hX' : (X : Matrix (Fin n) (Fin n) F) ∈ strictUpperTriangularLie n F := by
      rw [← LieSubalgebra.mem_toSubmodule, ← commutator_upperTriangular_self n]
      change X ∈ (LieAlgebra.derivedSeries F (upperTriangularLie n F) 1).toSubmodule at hX
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hX
      induction hX using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, _, b, _, rfl⟩
        exact lie_mem_commutatorSubmodule a.2 b.2
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => exact Submodule.smul_mem _ r ha
    intro p q hpq
    exact TauCeti.mem_strictUpperTriangular_iff.mp hX' p q (by
      change (q : ℕ) ≤ (p : ℕ); omega)
  | succ i ih =>
    rintro _ ⟨X, hX, rfl⟩
    change X ∈ (LieAlgebra.derivedSeries F (upperTriangularLie n F) (i + 1 + 1)).toSubmodule at hX
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hX
    change (X : Matrix (Fin n) (Fin n) F) ∈ levelSubmodule n (2 ^ (i + 1)) F
    induction hX using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, ha, b, hb, rfl⟩
      have ha' : (a : Matrix (Fin n) (Fin n) F) ∈ levelSubmodule n (2 ^ i) F :=
        ih ⟨a, ha, rfl⟩
      have hb' : (b : Matrix (Fin n) (Fin n) F) ∈ levelSubmodule n (2 ^ i) F :=
        ih ⟨b, hb, rfl⟩
      have hpow : 2 ^ i + 2 ^ i = 2 ^ (i + 1) := by ring
      rw [← hpow]
      exact lie_mem_levelSubmodule ha' hb'
    | zero => exact (levelSubmodule n _ F).zero_mem
    | add _ _ _ _ ha hb => exact (levelSubmodule n _ F).add_mem ha hb
    | smul r _ _ ha => exact (levelSubmodule n _ F).smul_mem r ha

theorem derivedSeries_upperTriangular_eq_bot_of_le_two_pow {n i : ℕ} (h : n ≤ 2 ^ i) :
    LieAlgebra.derivedSeries F (upperTriangularLie n F) (i + 1) = ⊥ := by
  rw [LieSubmodule.eq_bot_iff]
  intro X hX
  have hlev : (X : Matrix (Fin n) (Fin n) F) ∈ levelSubmodule n (2 ^ i) F :=
    derivedSeries_upperTriangular_le_level n i ⟨X, hX, rfl⟩
  apply Subtype.ext
  ext p q
  exact hlev p q (by have := q.isLt; omega)

/-- §3.1 (p. 11): `t(n, F)` is solvable (`TauCeti.isSolvable_upperTriangular`). -/
theorem isSolvable_upperTriangularLie (n : ℕ) :
    LieAlgebra.IsSolvable (upperTriangularLie n F) :=
  TauCeti.isSolvable_upperTriangular

/-- **Proposition 3.1(a)** (Humphreys p. 11): If `L` is solvable, then every subalgebra and every
homomorphic image of `L` is solvable. -/
theorem proposition_3_1_a {L L' : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing L'] [LieAlgebra F L'] [LieAlgebra.IsSolvable L] :
    (∀ K : LieSubalgebra F L, LieAlgebra.IsSolvable K) ∧
      (∀ φ : L →ₗ⁅F⁆ L', Function.Surjective φ → LieAlgebra.IsSolvable L') :=
  ⟨fun K => (show Function.Injective K.incl from Subtype.val_injective).lieAlgebra_isSolvable,
    fun _ hsurj => hsurj.lieAlgebra_isSolvable⟩

/-- **Proposition 3.1(b)** (Humphreys p. 11): If `I` is a solvable ideal of `L` such that `L ⧸ I`
is solvable, then `L` itself is solvable. -/
theorem proposition_3_1_b {L : Type*} [LieRing L] [LieAlgebra F L] (I : LieIdeal F L)
    (hI : LieAlgebra.IsSolvable I) (hQ : LieAlgebra.IsSolvable (L ⧸ I)) :
    LieAlgebra.IsSolvable L :=
  LieAlgebra.isSolvable_of_isSolvable_ideal_quotient I hI hQ

/-- **Proposition 3.1(c)** (Humphreys p. 11): If `I` and `J` are solvable ideals of `L`, then
`I + J` (`I ⊔ J`) is solvable. -/
theorem proposition_3_1_c {L : Type*} [LieRing L] [LieAlgebra F L] (I J : LieIdeal F L)
    [LieAlgebra.IsSolvable I] [LieAlgebra.IsSolvable J] :
    LieAlgebra.IsSolvable (I ⊔ J : LieIdeal F L) :=
  LieAlgebra.isSolvableAdd F L

/-- §3.1 (p. 11): Existence and uniqueness of the maximal solvable ideal `Rad L`
(`LieAlgebra.radical F L`) for finite-dimensional `L`. -/
theorem radical_is_unique_maximal_solvable {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    LieAlgebra.IsSolvable (LieAlgebra.radical F L) ∧
      ∀ I : LieIdeal F L, LieAlgebra.IsSolvable I → I ≤ LieAlgebra.radical F L :=
  ⟨LieAlgebra.radicalIsSolvable F L, fun I hI => (LieIdeal.solvable_iff_le_radical F L I).mp hI⟩

/-- §3.1 (p. 11): In Humphreys's terminology, `L` is *semisimple* iff `Rad L = 0`
(`LieAlgebra.HasTrivialRadical F L`). Every simple Lie algebra is semisimple, `0` is semisimple,
and `L ⧸ Rad L` is semisimple for finite-dimensional `L`. -/
theorem hasTrivialRadical_of_isSimple {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] [hS : LieAlgebra.IsSimple F L] :
    LieAlgebra.HasTrivialRadical F L := by
  refine ⟨?_⟩
  rcases hS.eq_bot_or_eq_top (LieAlgebra.radical F L) with h | h
  · exact h
  · exfalso
    have hsol : LieAlgebra.IsSolvable (⊤ : LieIdeal F L) := h ▸ LieAlgebra.radicalIsSolvable F L
    have hsolL : LieAlgebra.IsSolvable L :=
      (LieAlgebra.solvable_iff_equiv_solvable LieIdeal.topEquiv).mp hsol
    exact not_isSolvable_of_isSimple (F := F) (L := L) hsolL

theorem hasTrivialRadical_zero :
    LieAlgebra.HasTrivialRadical F (AbelianLie (PUnit : Type)) := by
  have : Subsingleton (AbelianLie (PUnit : Type)) := inferInstanceAs (Subsingleton PUnit)
  exact ⟨Subsingleton.elim _ _⟩

theorem hasTrivialRadical_quotient_radical {L : Type*} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] :
    LieAlgebra.HasTrivialRadical F (L ⧸ LieAlgebra.radical F L) :=
  LieAlgebra.hasTrivialRadical_quotient_radical F L

end Solvability

/-! ## §3.2 Nilpotency (pp. 11–12) -/

section Nilpotency

variable {F : Type*} [Field F]

/-- §3.2 (p. 11): `L^(i) ≤ L^i` for all `i`, so every nilpotent Lie algebra is solvable. -/
theorem derivedSeries_le_lowerCentralSeries_humphreys {L : Type*} [LieRing L] [LieAlgebra F L]
    (i : ℕ) :
    LieAlgebra.derivedSeries F L i ≤ LieModule.lowerCentralSeries F L L i :=
  LieModule.derivedSeries_le_lowerCentralSeries F L i

theorem isSolvable_of_isNilpotent_humphreys {L : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing.IsNilpotent L] : LieAlgebra.IsSolvable L :=
  LieAlgebra.isSolvable_of_isNilpotent L

/-- §3.2 (p. 11): `t(n, F)` is NOT nilpotent for `n ≥ 2`. -/
theorem not_isNilpotent_upperTriangular {n : ℕ} (hn : 2 ≤ n) :
    ¬ LieRing.IsNilpotent (upperTriangularLie n F) := by
  intro hnil
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hlt : i0 < i1 := by show (0 : ℕ) < 1; omega
  let h : upperTriangularLie n F := ⟨Matrix.single i0 i0 1,
    TauCeti.single_mem_upperTriangular le_rfl 1⟩
  let e : upperTriangularLie n F := ⟨Matrix.single i0 i1 1,
    TauCeti.single_mem_upperTriangular hlt.le 1⟩
  have hhe : ⁅h, e⁆ = e := by
    apply Subtype.ext; ext a b
    have hdiag : (h : Matrix (Fin n) (Fin n) F) ∈ TauCeti.diagonalCartan F (Fin n) :=
      TauCeti.single_self_mem_diagonalCartan i0 1
    rw [LieSubalgebra.coe_bracket, TauCeti.lie_apply_of_mem_diagonalCartan hdiag]
    simp only [h, e, Matrix.single_apply]
    by_cases ha : i0 = a <;> by_cases hb : i1 = b
    · subst ha hb; simp [hlt.ne]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  have hmem : ∀ k : ℕ, e ∈ LieModule.lowerCentralSeries F (upperTriangularLie n F)
      (upperTriangularLie n F) k := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, ← hhe]
      exact LieSubmodule.lie_mem_lie trivial ih
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff F _ _).mp hnil
  have he0 : e = 0 := by
    have := hmem k
    rwa [hk, LieSubmodule.mem_bot] at this
  have := congrArg (fun M : upperTriangularLie n F => M.val i0 i1) he0
  simp [e] at this

/-- §3.2 (p. 11): `n(n, F)` IS nilpotent (`TauCeti.isNilpotent_strictUpperTriangular`). -/
theorem isNilpotent_strictUpperTriangularLie (n : ℕ) :
    LieRing.IsNilpotent (strictUpperTriangularLie n F) :=
  TauCeti.isNilpotent_strictUpperTriangular

/-- **Proposition 3.2(a)** (Humphreys p. 12): If `L` is nilpotent, then all subalgebras and
homomorphic images of `L` are nilpotent. -/
theorem proposition_3_2_a {L L' : Type*} [LieRing L] [LieAlgebra F L]
    [LieRing L'] [LieAlgebra F L'] [LieRing.IsNilpotent L] :
    (∀ K : LieSubalgebra F L, LieRing.IsNilpotent K) ∧
      (∀ φ : L →ₗ⁅F⁆ L', Function.Surjective φ → LieRing.IsNilpotent L') :=
  ⟨fun K => (show Function.Injective K.incl from Subtype.val_injective).lieAlgebra_isNilpotent,
    fun _ hsurj => hsurj.lieAlgebra_isNilpotent⟩

/-- **Proposition 3.2(b)** (Humphreys p. 12): If `L / Z(L)` is nilpotent, then `L` is nilpotent. -/
theorem proposition_3_2_b {L : Type*} [LieRing L] [LieAlgebra F L]
    (hQ : LieRing.IsNilpotent (L ⧸ LieAlgebra.center F L)) :
    LieRing.IsNilpotent L :=
  LieAlgebra.nilpotent_of_nilpotent_quotient le_rfl hQ

/-- **Proposition 3.2(c)** (Humphreys p. 12): If `L` is nilpotent and `L ≠ 0`, then `Z(L) ≠ 0`. -/
theorem proposition_3_2_c {L : Type*} [LieRing L] [LieAlgebra F L]
    [Nontrivial L] [LieRing.IsNilpotent L] :
    LieAlgebra.center F L ≠ ⊥ :=
  (LieSubmodule.nontrivial_iff_ne_bot F L L).mp LieAlgebra.non_trivial_center_of_isNilpotent

/-- **Theorem 3.2 (Engel's Theorem)** (Humphreys p. 12): If all elements of a finite-dimensional
Lie algebra `L` are `ad`-nilpotent, then `L` is nilpotent (and conversely). -/
theorem theorem_3_2_engel {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    (∀ x : L, IsNilpotent (LieAlgebra.ad F L x)) ↔ LieRing.IsNilpotent L :=
  (LieAlgebra.isNilpotent_iff_forall (R := F) (L := L)).symm

/-- **Lemma 3.2** (Humphreys p. 12): If `x ∈ gl(V)` is a nilpotent endomorphism, then `ad x` is
nilpotent. -/
theorem lemma_3_2 {V : Type*} [AddCommGroup V] [Module F V] {x : Module.End F V}
    (hx : IsNilpotent x) : IsNilpotent (LieAlgebra.ad F (Module.End F V) x) :=
  LieAlgebra.ad_nilpotent_of_nilpotent hx

/-- §3.2 (p. 12 warning): The converse of Lemma 3.2 fails: the identity endomorphism `1 ∈ gl(V)`
on any nonzero vector space `V` is `ad`-nilpotent (`ad 1 = 0`), yet not nilpotent. -/
theorem ad_nilpotent_not_imp_nilpotent_counterexample {V : Type*} [AddCommGroup V] [Module F V]
    [Nontrivial V] :
    IsNilpotent (LieAlgebra.ad F (Module.End F V) 1) ∧ ¬ IsNilpotent (1 : Module.End F V) := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · ext f v
    simp [LieAlgebra.ad_apply, LieRing.of_associative_ring_bracket]
  · rintro ⟨k, hk⟩
    rw [one_pow] at hk
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h1 : (1 : Module.End F V) v = 0 := by rw [hk]; rfl
    exact hv h1

end Nilpotency

/-! ## §3.3 Proof of Engel's Theorem, Corollary 3.3, and Lemma 3.3 (pp. 12–13) -/

section EngelConsequences

variable {F : Type*} [Field F]

/-- **Theorem 3.3** (Humphreys p. 12): Let `L` be a subalgebra of `gl(V)` (`V` finite-dimensional
and nonzero) consisting of nilpotent endomorphisms. Then there exists a nonzero vector `v ∈ V`
for which `x v = 0` for all `x ∈ L`. -/
theorem theorem_3_3 {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Nontrivial V] (L : LieSubalgebra F (Module.End F V))
    (hL : ∀ x : L, IsNilpotent (x : Module.End F V)) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : L, (x : Module.End F V) v = 0 := by
  have hnil : LieModule.IsNilpotent L V :=
    (LieModule.isNilpotent_iff_forall' (R := F) (L := L) (M := V)).mpr fun x => hL x
  have hnt := LieModule.nontrivial_max_triv_of_isNilpotent F L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule F L V)
  refine ⟨v, fun h0 => hv0 (Subtype.ext h0), fun x => ?_⟩
  exact (LieModule.mem_maxTrivSubmodule F L V v).mp hv x

/-- Helper for Corollary 3.3 (proved by induction on `n = finrank F V`): simultaneous existence
of a strictly-lowering invariant complete flag AND a basis in which every `x ∈ L` is strictly
upper triangular (`∈ n(n, F)`). -/
private theorem corollary_3_3_aux :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (_hdim : Module.finrank F V = n) (L : LieSubalgebra F (Module.End F V))
      (_hL : ∀ x : L, IsNilpotent (x : Module.End F V)),
      (∃ (flag : Fin (n + 1) → Submodule F V),
          flag 0 = ⊥ ∧ flag (Fin.last n) = ⊤ ∧ Monotone flag ∧
          (∀ i : Fin (n + 1), Module.finrank F (flag i) = i) ∧
          (∀ x : L, ∀ i : Fin n, (flag i.succ).map (x : Module.End F V) ≤ flag i.castSucc)) ∧
      (∃ (b : Module.Basis (Fin n) F V),
          ∀ x : L, LinearMap.toMatrix b b (x : Module.End F V) ∈ strictUpperTriangularLie n F) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hdim L _
    have : Subsingleton V := Module.finrank_zero_iff.mp hdim
    refine ⟨⟨fun _ => ⊥, rfl, Subsingleton.elim _ _, fun _ _ _ => le_rfl,
      fun i => by fin_cases i; simp, fun _ i => Fin.elim0 i⟩, ?_⟩
    exact ⟨Module.finBasisOfFinrankEq F V hdim, fun _ i _ _ => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hdim L hL
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
    obtain ⟨v, hv0, hvL⟩ := theorem_3_3 L hL
    let V1 : Submodule F V := F ∙ v
    have hV1_dim : Module.finrank F V1 = 1 := finrank_span_singleton hv0
    have hW_dim : Module.finrank F (V ⧸ V1) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank V1
      rw [hdim, hV1_dim] at hadd
      omega
    -- Each `x ∈ L` kills `V1`, so it descends to an endomorphism of `V ⧸ V1`.
    have hxV1 : ∀ x : L, V1 ≤ V1.comap (x : Module.End F V) := by
      intro x u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      simp only [Submodule.mem_comap, map_smul, hvL x, smul_zero, Submodule.zero_mem]
    let desc : L →ₗ⁅F⁆ Module.End F (V ⧸ V1) :=
      { toFun := fun x => V1.mapQ V1 (x : Module.End F V) (hxV1 x)
        map_add' := fun x y => by
          apply Submodule.linearMap_qext V1
          ext u; simp
        map_smul' := fun c x => by
          apply Submodule.linearMap_qext V1
          ext u; simp
        map_lie' := fun {x y} => by
          apply Submodule.linearMap_qext V1
          ext u
          simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp] }
    have hdesc_nil : ∀ y : desc.range, IsNilpotent (y : Module.End F (V ⧸ V1)) := by
      rintro ⟨_, ⟨x, rfl⟩⟩
      obtain ⟨k, hk⟩ := hL x
      refine ⟨k, ?_⟩
      apply Submodule.linearMap_qext V1
      ext u
      have hpow : ∀ m : ℕ, ∀ w : V,
          ((desc x) ^ m) (V1.mkQ w) = V1.mkQ (((x : Module.End F V) ^ m) w) := by
        intro m
        induction m with
        | zero => intro w; rfl
        | succ m ihm =>
          intro w
          rw [pow_succ', mul_apply_eq_comp, ihm, pow_succ', mul_apply_eq_comp]
          simp [desc]
      simpa [LinearMap.comp_apply, hk] using hpow k u
    obtain ⟨⟨Wflag, hW0, hWtop, hWmono, hWrank, hWstep⟩, ⟨bW, hbW⟩⟩ :=
      ih (V ⧸ V1) hW_dim desc.range hdesc_nil
    -- Part 1: Build the lifted flag on `V`: `flag 0 = ⊥`, `flag (i + 1) = (Wflag i).comap V1.mkQ`.
    let flag : Fin (n + 2) → Submodule F V := fun k =>
      Fin.cases (⊥ : Submodule F V) (fun i => (Wflag i).comap V1.mkQ) k
    have hflag0 : flag 0 = ⊥ := rfl
    have hflag_succ : ∀ i : Fin (n + 1), flag i.succ = (Wflag i).comap V1.mkQ := fun _ => rfl
    have hflag_top : flag (Fin.last (n + 1)) = ⊤ := by
      have : Fin.last (n + 1) = (Fin.last n).succ := rfl
      rw [this, hflag_succ, hWtop, Submodule.comap_top]
    have hflag_mono : Monotone flag := by
      intro i j hij
      revert hij
      refine Fin.cases (fun _ => bot_le) (fun i' => ?_) i
      refine Fin.cases (fun h => absurd h (by simp)) (fun j' h => ?_) j
      exact Submodule.comap_mono (hWmono (Fin.succ_le_succ_iff.mp h))
    have hflag_rank : ∀ k : Fin (n + 2), Module.finrank F (flag k) = k := by
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · change Module.finrank F (⊥ : Submodule F V) = 0
        exact finrank_bot F V
      · rw [hflag_succ]
        -- `V1.mkQ` restricted to `(Wflag i).comap V1.mkQ` has kernel `V1` and range `Wflag i`.
        let res : ((Wflag i).comap V1.mkQ) →ₗ[F] Wflag i :=
          { toFun := fun u => ⟨V1.mkQ u.1, u.2⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        have hres_surj : Function.Surjective res := by
          rintro ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective V1 q
          exact ⟨⟨u, hq⟩, rfl⟩
        have hker_dim : Module.finrank F (LinearMap.ker res) = 1 := by
          let e : LinearMap.ker res ≃ₗ[F] V1 :=
            { toFun := fun u => ⟨u.1.1, by
                have := u.2
                rw [LinearMap.mem_ker] at this
                have h0 : V1.mkQ u.1.1 = 0 := congrArg Subtype.val this
                exact (Submodule.Quotient.mk_eq_zero V1).mp h0⟩
              invFun := fun u => ⟨⟨u.1, by
                change V1.mkQ u.1 ∈ Wflag i
                rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V1).mpr u.2]
                exact (Wflag i).zero_mem⟩, by
                rw [LinearMap.mem_ker]
                apply Subtype.ext
                exact (Submodule.Quotient.mk_eq_zero V1).mpr u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [e.finrank_eq, hV1_dim]
        have hrank_null := LinearMap.finrank_range_add_finrank_ker res
        rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, hWrank i, hker_dim] at hrank_null
        simpa [Fin.val_succ] using hrank_null.symm
    have hflag_step : ∀ x : L, ∀ i : Fin (n + 1),
        (flag i.succ).map (x : Module.End F V) ≤ flag i.castSucc := by
      intro x i
      refine Fin.cases ?_ (fun j => ?_) i
      · rintro _ ⟨u, hu, rfl⟩
        change V1.mkQ u ∈ Wflag 0 at hu
        rw [hW0, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hu
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [map_smul, hvL x, smul_zero]
        exact Submodule.zero_mem _
      · rintro _ ⟨u, hu, rfl⟩
        have hcast : j.succ.castSucc = j.castSucc.succ := rfl
        rw [hcast, hflag_succ, Submodule.mem_comap]
        have hq : V1.mkQ ((x : Module.End F V) u) = desc x (V1.mkQ u) := by simp [desc]
        rw [hq]
        exact hWstep ⟨desc x, ⟨x, rfl⟩⟩ j ⟨V1.mkQ u, hu, rfl⟩
    -- Part 2: Build the lifted basis `b` of `V`: `b 0 = v`, `b (i.succ) = w_i` with `mkQ w_i = bW i`.
    have hlift : ∀ i : Fin n, ∃ w : V, V1.mkQ w = bW i := fun i =>
      Submodule.mkQ_surjective V1 (bW i)
    choose w hw using hlift
    let vecs : Fin (n + 1) → V := Fin.cases v w
    have hli : LinearIndependent F vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hq : V1.mkQ (∑ k : Fin (n + 1), g k • vecs k) = 0 := by rw [hg, map_zero]
      rw [Fin.sum_univ_succ, map_add, map_smul, map_sum] at hq
      have hv_mk : V1.mkQ (vecs 0) = 0 :=
        (Submodule.Quotient.mk_eq_zero V1).mpr (Submodule.mem_span_singleton_self v)
      rw [hv_mk, smul_zero, zero_add] at hq
      have hq' : ∑ i : Fin n, g i.succ • bW i = 0 := by
        simpa [vecs, map_smul, hw] using hq
      have hg_succ := Fintype.linearIndependent_iff.mp bW.linearIndependent (fun i => g i.succ) hq'
      have hg0_eq : g 0 • v = 0 := by
        rw [Fin.sum_univ_succ] at hg
        have htail : ∑ i : Fin n, g i.succ • vecs i.succ = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hg_succ i, zero_smul]
        rw [htail, add_zero] at hg
        exact hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg0_eq).resolve_right hv0
      intro k
      exact Fin.cases hg0 hg_succ k
    let b : Module.Basis (Fin (n + 1)) F V :=
      basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
    have hb0 : b 0 = v := by simp [b, vecs]
    have hbsucc : ∀ i : Fin n, b i.succ = w i := fun i => by simp [b, vecs]
    have hb_mkQ : ∀ u : V, ∀ i : Fin n,
        b.repr u i.succ = bW.repr (V1.mkQ u) i := by
      intro u i
      have hu := (b.sum_repr u).symm
      have hq := congrArg V1.mkQ hu
      have hvq : V1.mkQ v = 0 :=
        (Submodule.Quotient.mk_eq_zero V1).mpr (Submodule.mem_span_singleton_self v)
      rw [Fin.sum_univ_succ, map_add, map_smul, hb0, hvq, smul_zero, zero_add, map_sum] at hq
      have hq' : V1.mkQ u = ∑ j : Fin n, b.repr u j.succ • bW j := by
        simpa [map_smul, hbsucc, hw] using hq
      have hrepr := congrArg (fun q => bW.repr q i) hq'
      simp [map_sum, map_smul, Finsupp.single_apply] at hrepr
      exact hrepr.symm
    refine ⟨⟨flag, hflag0, hflag_top, hflag_mono, hflag_rank, hflag_step⟩, ⟨b, fun x => ?_⟩⟩
    rw [TauCeti.mem_strictUpperTriangular_iff]
    intro p q hpq
    rw [LinearMap.toMatrix_apply]
    refine Fin.cases (fun _ => ?_) (fun q' h => ?_) q hpq
    · rw [hb0, hvL x, map_zero, Finsupp.zero_apply]
    · refine Fin.cases (fun h => ?_) (fun p' h => ?_) p h
      · exact absurd h (by simp)
      · rw [hb_mkQ, hbsucc]
        have hmq : V1.mkQ ((x : Module.End F V) (w q')) = desc x (bW q') := by
          rw [← hw q']; simp [desc]
        rw [hmq]
        have hmat := TauCeti.mem_strictUpperTriangular_iff.mp (hbW ⟨desc x, ⟨x, rfl⟩⟩)
          p' q' (Fin.succ_le_succ_iff.mp h)
        simpa [LinearMap.toMatrix_apply] using hmat

/-- **Corollary 3.3 (Flag form)** (Humphreys p. 13): Under the hypotheses of Theorem 3.3, there
exists a complete flag `0 = V_0 ⊂ V_1 ⊂ ... ⊂ V_n = V` (`dim V_i = i`) stable under `L` with
`x · V_{i+1} ⊆ V_i` for all `x ∈ L` and all `i`. -/
theorem corollary_3_3_flag {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) (hL : ∀ x : L, IsNilpotent (x : Module.End F V)) :
    ∃ (flag : Fin (Module.finrank F V + 1) → Submodule F V),
      flag 0 = ⊥ ∧ flag (Fin.last (Module.finrank F V)) = ⊤ ∧ Monotone flag ∧
      (∀ i : Fin (Module.finrank F V + 1), Module.finrank F (flag i) = i) ∧
      (∀ x : L, ∀ i : Fin (Module.finrank F V),
        (flag i.succ).map (x : Module.End F V) ≤ flag i.castSucc) :=
  (corollary_3_3_aux (Module.finrank F V) V rfl L hL).1

/-- **Corollary 3.3 (Matrix form)** (Humphreys p. 13): Under the hypotheses of Theorem 3.3, there
exists a basis of `V` relative to which the matrices of `L` all lie in `n(n, F)`. -/
theorem corollary_3_3_matrix {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) (hL : ∀ x : L, IsNilpotent (x : Module.End F V)) :
    ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V),
      ∀ x : L, LinearMap.toMatrix b b (x : Module.End F V) ∈
        strictUpperTriangularLie (Module.finrank F V) F :=
  (corollary_3_3_aux (Module.finrank F V) V rfl L hL).2

/-- **Lemma 3.3** (Humphreys p. 13): Let `L` be nilpotent and `K` a nonzero ideal of `L`.
Then `K ∩ Z(L) ≠ 0`. -/
theorem lemma_3_3 {L : Type*} [LieRing L] [LieAlgebra F L] [LieRing.IsNilpotent L]
    (K : LieIdeal F L) (hK : K ≠ ⊥) :
    K ⊓ LieAlgebra.center F L ≠ ⊥ := by
  have : Nontrivial K := (LieSubmodule.nontrivial_iff_ne_bot F L L).mpr hK
  have : LieModule.IsNilpotent L K := by
    rw [LieModule.isNilpotent_iff F L K]
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff F L L).mp (inferInstance : LieRing.IsNilpotent L)
    refine ⟨k, ?_⟩
    have hle : ∀ m : ℕ, ∀ x : K,
        x ∈ LieModule.lowerCentralSeries F L K m →
          (x : L) ∈ LieModule.lowerCentralSeries F L L m := by
      intro m
      induction m with
      | zero => intro _ _; trivial
      | succ m ihm =>
        intro x hx
        rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
        induction hx using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨a, _, b, hb, rfl⟩
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie trivial (ihm b hb)
        | zero => exact (LieModule.lowerCentralSeries F L L (m + 1)).zero_mem
        | add _ _ _ _ ha hb => exact (LieModule.lowerCentralSeries F L L (m + 1)).add_mem ha hb
        | smul r _ _ ha => exact (LieModule.lowerCentralSeries F L L (m + 1)).smul_mem r ha
    rw [LieSubmodule.eq_bot_iff]
    intro x hx
    apply Subtype.ext
    have h1 := hle k x hx
    rwa [hk, LieSubmodule.mem_bot] at h1
  have hnt := LieModule.nontrivial_max_triv_of_isNilpotent F L K
  obtain ⟨⟨⟨x, hxK⟩, hxtriv⟩, hx0⟩ := exists_ne (0 : LieModule.maxTrivSubmodule F L K)
  have hxne : x ≠ 0 := fun h0 => hx0 (Subtype.ext (Subtype.ext h0))
  have hxZ : x ∈ LieAlgebra.center F L := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    have h1 := (LieModule.mem_maxTrivSubmodule F L K ⟨x, hxK⟩).mp hxtriv y
    exact congrArg Subtype.val h1
  intro hbot
  have hmem : x ∈ (K ⊓ LieAlgebra.center F L : LieIdeal F L) := ⟨hxK, hxZ⟩
  rw [hbot, LieSubmodule.mem_bot] at hmem
  exact hxne hmem

end EngelConsequences

/-! ## §3 Exercises (p. 14) -/

section Exercises3

variable {F : Type*} [Field F]

/-- Recursive ideal-valued descending central series of an ideal `I ◁ L` inside `L`:
`C_0 = I`, `C_{k+1} = [I, C_k]`. Each term is automatically a `LieIdeal F L`. -/
def idealLowerCentralSeries {L : Type*} [LieRing L] [LieAlgebra F L]
    (I : LieIdeal F L) : ℕ → LieIdeal F L
  | 0 => I
  | k + 1 => ⁅I, idealLowerCentralSeries I k⁆

/-- **Exercise 3.1** (Humphreys p. 14): Let `I` be an ideal of `L`. Then each member of the
derived series or descending central series of `I` (embedded in `L`) is an ideal of `L`. -/
theorem exercise_3_1 {L : Type*} [LieRing L] [LieAlgebra F L] (I : LieIdeal F L) (k : ℕ) :
    (∃ J : LieIdeal F L,
        (LieAlgebra.derivedSeries F I k).toSubmodule.map I.toSubmodule.subtype = J.toSubmodule) ∧
      (∃ J : LieIdeal F L,
        (LieModule.lowerCentralSeries F I I k).toSubmodule.map I.toSubmodule.subtype =
          J.toSubmodule) := by
  constructor
  · refine ⟨LieAlgebra.derivedSeriesOfIdeal F L k I, ?_⟩
    ext x
    simp only [Submodule.mem_map, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule,
      LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap, LieIdeal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, LieAlgebra.derivedSeriesOfIdeal_le_self I k hx⟩, hx, rfl⟩
  · refine ⟨idealLowerCentralSeries I k, ?_⟩
    induction k with
    | zero =>
      simp [idealLowerCentralSeries, Submodule.map_top, Submodule.range_subtype]
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, idealLowerCentralSeries]
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span', LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.map_span]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨a, _, b, hb, rfl⟩, rfl⟩
        apply Submodule.subset_span
        have hb' : b.1 ∈ (idealLowerCentralSeries I k).toSubmodule :=
          ih ▸ Submodule.mem_map_of_mem (f := I.toSubmodule.subtype) hb
        exact ⟨a.1, a.2, b.1, hb', rfl⟩
      · rw [Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change b ∈ (idealLowerCentralSeries I k).toSubmodule at hb
        rw [← ih] at hb
        obtain ⟨b', hb', rfl⟩ := hb
        exact Submodule.subset_span ⟨⁅(⟨a, ha⟩ : I), b'⁆,
          ⟨⟨a, ha⟩, trivial, b', hb', rfl⟩, rfl⟩

/-- **Exercise 3.2** (Humphreys p. 14): `L` is solvable if and only if there exists a chain of
subalgebras `L = L_0 ≥ L_1 ≥ ... ≥ L_k = 0` such that each `L_{i+1}` is an ideal of `L_i`
(`L_i ≤ N_L(L_{i+1})`) and each quotient `L_i ⧸ L_{i+1}` is abelian. -/
theorem exercise_3_2 {L : Type*} [LieRing L] [LieAlgebra F L] :
    LieAlgebra.IsSolvable L ↔
      ∃ (k : ℕ) (C : Fin (k + 1) → LieSubalgebra F L),
        C 0 = ⊤ ∧ C (Fin.last k) = ⊥ ∧ Antitone C ∧
        ∃ (hnorm : ∀ i : Fin k, C i.castSucc ≤ (C i.succ).normalizer),
          ∀ i : Fin k, IsLieAbelian (C i.castSucc ⧸ (C i.succ).idealOfLeNormalizer (hnorm i)) := by
  constructor
  · intro hsol
    obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable (R := F) (L := L)
    refine ⟨k, fun i => (LieAlgebra.derivedSeries F L i : LieSubalgebra F L), ?_, ?_, ?_, ?_⟩
    · ext x; simp
    · ext x; simp [hk]
    · intro i j hij x hx
      exact LieAlgebra.derivedSeriesOfIdeal_antitone ⊤ hij hx
    · have hnorm : ∀ i : Fin k,
          (LieAlgebra.derivedSeries F L i.castSucc : LieSubalgebra F L) ≤
            (LieAlgebra.derivedSeries F L i.succ : LieSubalgebra F L).normalizer := by
        intro i x _
        rw [LieIdeal.normalizer_eq_top]
        trivial
      refine ⟨hnorm, fun i => ⟨fun q₁ q₂ => ?_⟩⟩
      induction q₁ using Quotient.inductionOn' with | _ x
      induction q₂ using Quotient.inductionOn' with | _ y
      change LieSubmodule.Quotient.mk ⁅x, y⁆ = 0
      rw [LieSubmodule.Quotient.mk_eq_zero']
      change ⁅(x : L), (y : L)⁆ ∈ LieAlgebra.derivedSeries F L (i.1 + 1)
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie x.2 y.2
  · rintro ⟨k, C, hC0, hCk, _hanti, hnorm, hab⟩
    have hle : ∀ i : Fin (k + 1),
        (LieAlgebra.derivedSeries F L i : LieSubalgebra F L) ≤ C i := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [hC0]; exact le_top
      | succ j ih =>
        intro x hx
        rw [LieIdeal.mem_toLieSubalgebra, LieAlgebra.derivedSeries_def, Fin.val_succ,
          LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
          LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
        refine Submodule.span_induction (p := fun y _ => y ∈ C j.succ) ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          have ha' : a ∈ C j.castSucc := ih ha
          have hb' : b ∈ C j.castSucc := ih hb
          have hq : ⁅(LieSubmodule.Quotient.mk (⟨a, ha'⟩ : C j.castSucc) :
              C j.castSucc ⧸ (C j.succ).idealOfLeNormalizer (hnorm j)),
              LieSubmodule.Quotient.mk (⟨b, hb'⟩ : C j.castSucc)⁆ = 0 :=
            (hab j).trivial _ _
          have hq' : LieSubmodule.Quotient.mk (⁅(⟨a, ha'⟩ : C j.castSucc), ⟨b, hb'⟩⁆) =
              (0 : C j.castSucc ⧸ (C j.succ).idealOfLeNormalizer (hnorm j)) := hq
          rw [LieSubmodule.Quotient.mk_eq_zero'] at hq'
          exact hq'
        · exact (C j.succ).zero_mem
        · intro a b _ _ ha hb; exact (C j.succ).add_mem ha hb
        · intro r a _ ha; exact (C j.succ).smul_mem r ha
    refine LieAlgebra.IsSolvable.mk (R := F) (k := k) ?_
    rw [LieSubmodule.eq_bot_iff]
    intro x hx
    have : x ∈ C (Fin.last k) := hle (Fin.last k) hx
    rw [hCk, LieSubalgebra.mem_bot] at this
    exact this

/-- **Exercise 3.3** (Humphreys p. 14): If `char F = 2`, then `sl(2, F)` is nilpotent. -/
theorem exercise_3_3 (h2 : (2 : F) = 0) :
    LieRing.IsNilpotent (LieAlgebra.SpecialLinear.sl (Fin 2) F) := by
  refine (LieModule.isNilpotent_iff F _ _).mpr ⟨2, ?_⟩
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro A _ B hB
  rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hB
  refine Submodule.span_induction
    (p := fun C _ => ⁅A, C⁆ = 0) ?_ ?_ ?_ ?_ hB
  · rintro _ ⟨X, _, Y, _, rfl⟩
    -- In `char F = 2`, every bracket `[X, Y]` in `sl(2, F)` is a scalar matrix `(X 0 1 * Y 1 0 - X 1 0 * Y 0 1) • 1`.
    have hXY : (⁅X, Y⁆).val =
        (X.val 0 1 * Y.val 1 0 - X.val 1 0 * Y.val 0 1) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      have htrX := TauCeti.val_one_one_eq_neg_val_zero_zero X
      have htrY := TauCeti.val_one_one_eq_neg_val_zero_zero Y
      ext i j
      simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp [htrX, htrY]
      · ring
      · linear_combination (X.val 0 0 * Y.val 0 1 - X.val 0 1 * Y.val 0 0) * h2
      · linear_combination (X.val 1 0 * Y.val 0 0 - X.val 0 0 * Y.val 1 0) * h2
      · linear_combination -(X.val 0 1 * Y.val 1 0 - X.val 1 0 * Y.val 0 1) * h2
    apply Subtype.ext
    change (⁅A, ⁅X, Y⁆⁆).val = (0 : Matrix (Fin 2) (Fin 2) F)
    rw [LieSubalgebra.coe_bracket, hXY, lie_smul, LieRing.of_associative_ring_bracket,
      mul_one, one_mul, sub_self, smul_zero]
  · rw [lie_zero]
  · intro X Y _ _ hX hY; rw [lie_add, hX, hY, add_zero]
  · intro r X _ hX; rw [lie_smul, hX, smul_zero]

/-- **Exercise 3.4** (Humphreys p. 14): `L` is solvable (resp. nilpotent) if and only if
`ad L = (LieAlgebra.ad F L).range` is solvable (resp. nilpotent). -/
theorem exercise_3_4 {L : Type*} [LieRing L] [LieAlgebra F L] :
    (LieAlgebra.IsSolvable L ↔ LieAlgebra.IsSolvable (LieAlgebra.ad F L).range) ∧
      (LieRing.IsNilpotent L ↔ LieRing.IsNilpotent (LieAlgebra.ad F L).range) := by
  refine ⟨⟨fun _ => (LieAlgebra.ad F L).isSolvable_range, fun hsol => ?_⟩,
    (LieAlgebra.isNilpotent_range_ad_iff (R := F) (L := L)).symm⟩
  have hQ : LieAlgebra.IsSolvable (L ⧸ (LieAlgebra.ad F L).ker) :=
    (LieAlgebra.solvable_iff_equiv_solvable (LieAlgebra.ad F L).quotKerEquivRange).mpr hsol
  have hker : LieAlgebra.IsSolvable (LieAlgebra.ad F L).ker := by
    rw [ker_ad_eq_center]
    infer_instance
  exact LieAlgebra.isSolvable_of_isSolvable_ideal_quotient _ hker hQ

/-- **Exercise 3.5** (Humphreys p. 14): Both the 2-dimensional nonabelian Lie algebra
`nonabelianDim2 F` (§1.4) and the 3-dimensional Lie algebra `Ex1_2Lie F` (Exercise 1.2)
are solvable but not nilpotent (over every field `F`). -/
theorem exercise_3_5 :
    (LieAlgebra.IsSolvable (nonabelianDim2 F) ∧ ¬ LieRing.IsNilpotent (nonabelianDim2 F)) ∧
      (LieAlgebra.IsSolvable (Ex1_2Lie F) ∧ ¬ LieRing.IsNilpotent (Ex1_2Lie F)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- `nonabelianDim2 F = AffineLine F`: derived ideal lies in abelian `translationIdeal`.
    refine LieAlgebra.IsSolvable.mk (R := F) (k := 2) ?_
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
    have hle : LieAlgebra.derivedSeriesOfIdeal F (nonabelianDim2 F) 1 ⊤ ≤
        TauCeti.LieAlgebra.AffineLine.translationIdeal F := by
      intro u hu
      change u ∈ LieAlgebra.derivedSeries F (nonabelianDim2 F) 1 at hu
      rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq] at hu
      refine Submodule.span_induction
        (p := fun v _ => v ∈ TauCeti.LieAlgebra.AffineLine.translationIdeal F) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, b, rfl⟩; exact TauCeti.LieAlgebra.AffineLine.fst_lie a b
      · exact (TauCeti.LieAlgebra.AffineLine.translationIdeal F).zero_mem
      · intro a b _ _ ha hb; exact (TauCeti.LieAlgebra.AffineLine.translationIdeal F).add_mem ha hb
      · intro r a _ ha; exact (TauCeti.LieAlgebra.AffineLine.translationIdeal F).smul_mem r ha
    exact le_bot_iff.mp ((LieSubmodule.mono_lie hle hle).trans
      (TauCeti.LieAlgebra.AffineLine.lie_translationIdeal_translationIdeal (K := F)).le)
  · -- `nonabelianDim2 F` not nilpotent: `translation F ∈ L^k` for all `k`.
    intro hnil
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff F _ _).mp hnil
    have hmem : ∀ m : ℕ, TauCeti.LieAlgebra.AffineLine.translation F ∈
        LieModule.lowerCentralSeries F (nonabelianDim2 F) (nonabelianDim2 F) m := by
      intro m
      induction m with
      | zero => trivial
      | succ m ih =>
        rw [LieModule.lowerCentralSeries_succ, ← TauCeti.LieAlgebra.AffineLine.lie_dilation_translation]
        exact LieSubmodule.lie_mem_lie trivial ih
    have hkmem := hmem k
    rw [hk, LieSubmodule.mem_bot] at hkmem
    exact TauCeti.LieAlgebra.AffineLine.translation_ne_zero F hkmem
  · -- `Ex1_2Lie F`: every bracket has 0th coordinate `0`, and any two elements with 0th coord `0` commute.
    refine LieAlgebra.IsSolvable.mk (R := F) (k := 2) ?_
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieSubmodule.lie_eq_bot_iff]
    have h0 : ∀ u ∈ LieAlgebra.derivedSeriesOfIdeal F (Ex1_2Lie F) 1 ⊤, u 0 = 0 := by
      intro u hu
      change u ∈ LieAlgebra.derivedSeries F (Ex1_2Lie F) 1 at hu
      rw [← LieSubmodule.mem_toSubmodule, ← LieIdeal.toLieSubalgebra_toSubmodule,
        LieAlgebra.coe_derivedSeries_one_eq] at hu
      refine Submodule.span_induction (p := fun v _ => v 0 = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨a, b, rfl⟩; rfl
      · rfl
      · intro a b _ _ ha hb; simp [ha, hb]
      · intro r a _ ha; simp [ha]
    intro a ha b hb
    ext i
    fin_cases i <;> simp [ex1_2Lie_bracket_apply, h0 a ha, h0 b hb]
  · -- `Ex1_2Lie F` not nilpotent: `y, z ∈ L^k` for all `k`.
    intro hnil
    obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff F _ _).mp hnil
    have ⟨_, hxy, hxz, _⟩ := exercise_1_2 (F := F)
    have hmem : ∀ m : ℕ, ex1_2Y F ∈ LieModule.lowerCentralSeries F (Ex1_2Lie F) (Ex1_2Lie F) m ∧
        ex1_2Z F ∈ LieModule.lowerCentralSeries F (Ex1_2Lie F) (Ex1_2Lie F) m := by
      intro m
      induction m with
      | zero => exact ⟨trivial, trivial⟩
      | succ m ih =>
        refine ⟨?_, ?_⟩
        · rw [LieModule.lowerCentralSeries_succ, ← hxz]
          exact LieSubmodule.lie_mem_lie trivial ih.2
        · rw [LieModule.lowerCentralSeries_succ, ← hxy]
          exact LieSubmodule.lie_mem_lie trivial ih.1
    have hy0 : ex1_2Y F = 0 := by
      have := (hmem k).1
      rwa [hk, LieSubmodule.mem_bot] at this
    have := congrFun hy0 1
    simp [ex1_2Y] at this

/-- The abelian ideal `{u ∈ Ex1_2Lie F | u 0 = 0} = span(y, z)` of `Ex1_2Lie F`. -/
def ex1_2DerivedIdeal (F : Type*) [Field F] : LieIdeal F (Ex1_2Lie F) where
  carrier := {u | u 0 = 0}
  add_mem' {u v} hu hv := by
    change u 0 + v 0 = 0
    rw [show u 0 = 0 from hu, show v 0 = 0 from hv, add_zero]
  zero_mem' := rfl
  smul_mem' c u hu := by
    change c * u 0 = 0
    rw [show u 0 = 0 from hu, mul_zero]
  lie_mem {_ _} _ := rfl

/-- **Exercise 3.6** (Humphreys p. 14):
1. The sum of two nilpotent ideals of `L` is nilpotent (`LieIdeal.isNilpotentSup`).
2. Any finite-dimensional `L` has a unique maximal nilpotent ideal `TauCeti.LieAlgebra.nilradical F L`.
3. For `nonabelianDim2 F`, the nilradical is `translationIdeal F = span(y)`.
4. For `Ex1_2Lie F`, the nilradical is `ex1_2DerivedIdeal F = span(y, z)`. -/
theorem exercise_3_6_sum {L : Type*} [LieRing L] [LieAlgebra F L]
    (I J : LieIdeal F L) [LieRing.IsNilpotent I] [LieRing.IsNilpotent J] :
    LieRing.IsNilpotent (I ⊔ J : LieIdeal F L) :=
  LieIdeal.isNilpotentSup I J

theorem exercise_3_6_unique_max {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] :
    LieRing.IsNilpotent (TauCeti.LieAlgebra.nilradical F L) ∧
      ∀ I : LieIdeal F L, LieRing.IsNilpotent I ↔ I ≤ TauCeti.LieAlgebra.nilradical F L :=
  ⟨TauCeti.LieAlgebra.nilradicalIsNilpotent F L,
    fun I => LieIdeal.isNilpotent_iff_le_nilradical F L I⟩

theorem exercise_3_6_examples :
    TauCeti.LieAlgebra.nilradical F (nonabelianDim2 F) =
        TauCeti.LieAlgebra.AffineLine.translationIdeal F ∧
      TauCeti.LieAlgebra.nilradical F (Ex1_2Lie F) = ex1_2DerivedIdeal F := by
  constructor
  · exact TauCeti.LieAlgebra.AffineLine.nilradical_eq_translationIdeal F
  · have hnil_der : LieRing.IsNilpotent (ex1_2DerivedIdeal F) := by
      refine (LieModule.isNilpotent_iff F _ _).mpr ⟨1, ?_⟩
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
      intro a _ b _
      have ha0 : a.1 0 = 0 := a.2
      have hb0 : b.1 0 = 0 := b.2
      apply Subtype.ext; ext i
      fin_cases i <;> simp [ex1_2Lie_bracket_apply, ha0, hb0]
    refine le_antisymm ?_ (LieIdeal.le_nilradical F (Ex1_2Lie F) (ex1_2DerivedIdeal F) hnil_der)
    rw [TauCeti.LieAlgebra.nilradical_le_iff]
    intro I hI u hu
    change u 0 = 0
    by_contra hu0
    have had : IsNilpotent (LieAlgebra.ad F (Ex1_2Lie F) u) :=
      LieIdeal.isNilpotent_ad_of_mem I hu
    obtain ⟨m, hm⟩ := had
    have hpow2 : ∀ k : ℕ, ((LieAlgebra.ad F (Ex1_2Lie F) u) ^ (2 * k)) (ex1_2Y F) =
        (u 0) ^ (2 * k) • ex1_2Y F := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
        rw [h1, pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ih]
        have hstep1 : LieAlgebra.ad F (Ex1_2Lie F) u (ex1_2Y F) = u 0 • ex1_2Z F := by
          ext i
          rw [LieAlgebra.ad_apply, ex1_2Lie_bracket_apply]
          fin_cases i <;> simp
        have hstep2 : LieAlgebra.ad F (Ex1_2Lie F) u (ex1_2Z F) = u 0 • ex1_2Y F := by
          ext i
          rw [LieAlgebra.ad_apply, ex1_2Lie_bracket_apply]
          fin_cases i <;> simp
        simp only [map_smul, hstep1, hstep2, smul_smul]
        congr 1; ring
    have h2m : ((LieAlgebra.ad F (Ex1_2Lie F) u) ^ (2 * m)) (ex1_2Y F) = 0 := by
      have : 2 * m = m + m := by ring
      rw [this, pow_add, hm, zero_mul]
      rfl
    rw [hpow2 m] at h2m
    have hval : u 0 ^ (2 * m) = 0 := by
      have h1 := congrFun h2m 1
      simpa [ex1_2Lie_smul, ex1_2Y_apply] using h1
    exact pow_ne_zero (2 * m) hu0 hval

/-- **Exercise 3.7** (Humphreys p. 14): If `L` is nilpotent and `K` is a proper subalgebra of `L`,
then `N_L(K)` includes `K` properly (`K < K.normalizer`). -/
theorem exercise_3_7 {L : Type*} [LieRing L] [LieAlgebra F L] [LieRing.IsNilpotent L]
    (K : LieSubalgebra F L) (hK : K < ⊤) :
    K < K.normalizer := by
  have : LieRing.IsNilpotent (⊤ : LieIdeal F L) :=
    (LieIdeal.topEquiv (R := F) (L := L)).nilpotent_iff_equiv_nilpotent.mpr inferInstance
  have hT : K.toSubmodule < (⊤ : LieIdeal F L).toSubmodule := by
    rw [LieSubmodule.top_toSubmodule]
    exact lt_of_le_of_ne le_top fun heq => hK.ne
      (SetLike.ext fun y => by simpa [LieSubalgebra.mem_toSubmodule] using SetLike.ext_iff.mp heq y)
  obtain ⟨x, _, hxK, hxnorm⟩ :=
    LieIdeal.exists_mem_notMem_lie_mem_of_lt (⊤ : LieIdeal F L) hT
  refine lt_of_le_of_ne K.le_normalizer fun heq => hxK ?_
  have hxN : x ∈ K.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro y _
    exact hxnorm y trivial
  rw [← heq] at hxN
  exact hxN

/-! ### Exercise 3.8 (Fidelity Hold: `L = 0` counterexample + repaired theorem for `Nontrivial L`) -/

/-- **Exercise 3.8 (counterexample)** (Humphreys p. 14): The literal statement "Let `L` be
nilpotent. Prove that `L` has an ideal of codimension 1" fails for the zero Lie algebra
`L = 0` (`AbelianLie PUnit`), which is nilpotent yet has `dim (0 ⧸ K) = 0 ≠ 1` for every ideal `K`. -/
theorem exercise_3_8_counterexample :
    LieRing.IsNilpotent (AbelianLie (PUnit : Type)) ∧
      ¬ ∃ K : LieIdeal F (AbelianLie (PUnit : Type)),
        Module.finrank F (AbelianLie (PUnit : Type) ⧸ K) = 1 := by
  have : Subsingleton (AbelianLie (PUnit : Type)) := inferInstanceAs (Subsingleton PUnit)
  refine ⟨inferInstance, ?_⟩
  rintro ⟨K, hK⟩
  have : Subsingleton (AbelianLie (PUnit : Type) ⧸ K) :=
    ⟨fun a b => by
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      congr 1⟩
  have h0 : Module.finrank F (AbelianLie (PUnit : Type) ⧸ K) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/-- **Exercise 3.8 (repaired theorem)** (Humphreys p. 14): Every nonzero finite-dimensional
nilpotent Lie algebra `L` has an ideal of codimension `1`. -/
theorem exercise_3_8_repaired {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [Nontrivial L] [LieRing.IsNilpotent L] :
    ∃ K : LieIdeal F L, Module.finrank F (L ⧸ K) = 1 := by
  have : LieAlgebra.IsSolvable L := LieAlgebra.isSolvable_of_isNilpotent L
  have hlt : LieAlgebra.derivedSeries F L 1 < ⊤ :=
    LieAlgebra.derivedSeries_lt_top_of_solvable (R := F) (L := L)
  let D := LieAlgebra.derivedSeries F L 1
  have hQnt : Nontrivial (L ⧸ D) :=
    Submodule.Quotient.nontrivial_iff.mpr fun heq => hlt.ne
      (SetLike.ext fun y => by
        change y ∈ D.toSubmodule ↔ y ∈ (⊤ : Submodule F L)
        rw [heq])
  obtain ⟨q, hq0⟩ := exists_ne (0 : L ⧸ D)
  have hdual : ∃ ψ : (L ⧸ D) →ₗ[F] F, ψ q ≠ 0 := by
    let bQ := Module.Basis.ofVectorSpace F (L ⧸ D)
    have hneq : bQ.repr q ≠ 0 := fun h => hq0 (bQ.repr.injective (by simp [h]))
    obtain ⟨idx, hidx⟩ : ∃ idx, bQ.repr q idx ≠ 0 := by
      by_contra hall; push Not at hall
      exact hneq (Finsupp.ext hall)
    exact ⟨bQ.coord idx, hidx⟩
  obtain ⟨ψ, hψq⟩ := hdual
  let f : L →ₗ[F] F := ψ.comp D.mkQ.toLinearMap
  have hD_le_ker : D.toSubmodule ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply]
    have h0 : D.mkQ x = 0 := LieSubmodule.Quotient.mk_eq_zero'.mpr hx
    simp [h0]
  let K : LieIdeal F L :=
    { LinearMap.ker f with
      lie_mem := fun {x y} _ => hD_le_ker (by
        change ⁅x, y⁆ ∈ LieAlgebra.derivedSeries F L 1
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
          LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie trivial trivial) }
  refine ⟨K, ?_⟩
  have hf_surj : Function.Surjective f := by
    obtain ⟨u, rfl⟩ := D.surjective_mkQ q
    intro c
    refine ⟨(c * (ψ (D.mkQ u))⁻¹) • u, ?_⟩
    simp only [f, LinearMap.comp_apply, map_smul, LieHom.coe_toLinearMap, smul_eq_mul]
    rw [mul_assoc, inv_mul_cancel₀ hψq, mul_one]
  let e : (L ⧸ K) ≃ₗ[F] F :=
    (Submodule.quotEquivOfEq K.toSubmodule (LinearMap.ker f) rfl).trans
      (f.quotKerEquivOfSurjective hf_surj)
  rw [e.finrank_eq, Module.finrank_self]

/-! ### Exercise 3.9 (Fidelity Hold: `L = 0` counterexample + repaired theorem for `Nontrivial L`) -/

/-- **Exercise 3.9 (counterexample)** (Humphreys p. 14): The literal statement "Prove that every
nilpotent Lie algebra `L` has an outer derivation" fails for `L = 0` (`AbelianLie PUnit`), where
every derivation is `0 = ad 0` (inner). -/
theorem exercise_3_9_counterexample :
    LieRing.IsNilpotent (AbelianLie (PUnit : Type)) ∧
      ∀ δ : LieDerivation F (AbelianLie (PUnit : Type)) (AbelianLie (PUnit : Type)),
        IsInnerDerivation δ := by
  have : Subsingleton (AbelianLie (PUnit : Type)) := inferInstanceAs (Subsingleton PUnit)
  refine ⟨inferInstance, fun δ => ⟨0, ?_⟩⟩
  ext x
  exact Subsingleton.elim _ _

/-- **Exercise 3.9 (repaired theorem)** (Humphreys p. 14, following Humphreys's Jacobson hint):
Every nonzero finite-dimensional nilpotent Lie algebra `L` admits an outer derivation. -/
theorem exercise_3_9_repaired {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [Nontrivial L] [LieRing.IsNilpotent L] :
    ∃ δ : LieDerivation F L L, IsOuterDerivation δ := by
  classical
  -- Step 1: Pick an ideal `K` of codimension 1 (`L = K ⊕ F ∙ x`) and a functional `α : L → F`
  -- with `ker α = K` and `α x = 1`.
  obtain ⟨K, hKcodim⟩ := exercise_3_8_repaired (F := F) (L := L)
  have hQnt : Nontrivial (L ⧸ K) := Module.nontrivial_of_finrank_pos (by rw [hKcodim]; omega)
  let bQ : Module.Basis (Fin 1) F (L ⧸ K) := Module.finBasisOfFinrankEq F (L ⧸ K) hKcodim
  obtain ⟨x, hx⟩ := K.surjective_mkQ (bQ 0)
  let α : L →ₗ[F] F := (bQ.coord 0).comp K.mkQ.toLinearMap
  have hαx : α x = 1 := by
    simp only [α, LinearMap.comp_apply, LieHom.coe_toLinearMap, hx, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same]
  have hα_ker : ∀ u : L, α u = 0 ↔ u ∈ K := by
    intro u
    constructor
    · intro hu
      have h0 : bQ.repr (K.mkQ u) = 0 := by
        apply Finsupp.ext; intro i; fin_cases i
        simpa [α, LinearMap.comp_apply, LieHom.coe_toLinearMap] using hu
      have hmk : K.mkQ u = 0 := bQ.repr.injective (by rw [h0, map_zero])
      exact LieSubmodule.Quotient.mk_eq_zero'.mp hmk
    · intro hu
      have hmk : K.mkQ u = 0 := LieSubmodule.Quotient.mk_eq_zero'.mpr hu
      simp [α, LinearMap.comp_apply, LieHom.coe_toLinearMap, hmk]
  have hsub_mem : ∀ u : L, u - α u • x ∈ K := by
    intro u
    rw [← hα_ker, map_sub, map_smul, hαx, smul_eq_mul, mul_one, sub_self]
  -- Since `L ⧸ K` is 1-dimensional, it is abelian, so every bracket `[u, v]` lies in `K`.
  have hbr_mem : ∀ u v : L, ⁅u, v⁆ ∈ K := by
    intro u v
    have hAb : IsLieAbelian (L ⧸ K) := isLieAbelian_of_finrank_eq_one hKcodim
    have h0 : K.mkQ ⁅u, v⁆ = 0 := by
      rw [LieHom.map_lie]
      exact hAb.trivial _ _
    exact LieSubmodule.Quotient.mk_eq_zero'.mp h0
  -- Step 2: `C_L(K) ≠ 0` because `0 ≠ Z(L) ≤ C_L(K)`.
  let C := centralizer F L (K : Set L)
  have hC_ne : C ≠ ⊥ := by
    intro hbot
    have hZ_le : (LieAlgebra.center F L : LieSubalgebra F L) ≤ C :=
      center_le_centralizer (K : Set L)
    have hZ_bot : LieAlgebra.center F L = ⊥ := by
      rw [LieSubmodule.eq_bot_iff]
      intro z hz
      have : z ∈ C := hZ_le hz
      rwa [hbot, LieSubalgebra.mem_bot] at this
    exact proposition_3_2_c (F := F) (L := L) hZ_bot
  -- Step 3: Choose `n` so that `C ≤ L^n` and `¬ (C ≤ L^{n+1})`, and pick `z ∈ C \ L^{n+1}`.
  let P : ℕ → Prop := fun m => C.toSubmodule ≤ (LieModule.lowerCentralSeries F L L m).toSubmodule
  have hP0 : P 0 := by intro u _; trivial
  obtain ⟨k, hk⟩ := (LieModule.isNilpotent_iff F L L).mp (inferInstance : LieRing.IsNilpotent L)
  have hnotPk : ¬ P k := by
    intro hPk
    apply hC_ne
    rw [_root_.eq_bot_iff]
    intro u hu
    have h1 : u ∈ LieModule.lowerCentralSeries F L L k := hPk hu
    rw [hk, LieSubmodule.mem_bot] at h1
    exact h1
  have hex : ∃ m, ¬ P m := ⟨k, hnotPk⟩
  let m := Nat.find hex
  have hm_spec : ¬ P m := Nat.find_spec hex
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hm_spec (h0 ▸ hP0)
  obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_one.mpr hm_pos
  have hPn : P n := by
    by_contra hnot
    exact Nat.find_min hex (by omega : n < m) hnot
  have hnotPn1 : ¬ P (n + 1) := hn ▸ hm_spec
  have hz_ex : ∃ z ∈ C, z ∉ LieModule.lowerCentralSeries F L L (n + 1) := by
    by_contra hall
    push Not at hall
    exact hnotPn1 fun u hu => hall u hu
  obtain ⟨z, hzC, hz_not⟩ := hz_ex
  -- Step 4: Define `δ(u) = α(u) • z`. Verify `δ` is a Lie derivation and outer.
  let δ : LieDerivation F L L :=
    { toLinearMap := α.smulRight z
      leibniz' := fun u v => by
        simp only [LinearMap.smulRight_apply]
        have hLHS : α ⁅u, v⁆ = 0 := (hα_ker _).mpr (hbr_mem u v)
        rw [hLHS, zero_smul]
        have hku : ⁅u - α u • x, z⁆ = 0 := by
          rw [← lie_skew, hzC _ (hsub_mem u), neg_zero]
        have hkv : ⁅v - α v • x, z⁆ = 0 := by
          rw [← lie_skew, hzC _ (hsub_mem v), neg_zero]
        have huz : ⁅u, z⁆ = α u • ⁅x, z⁆ := by
          rw [sub_lie, smul_lie, sub_eq_zero] at hku
          exact hku
        have hvz : ⁅v, z⁆ = α v • ⁅x, z⁆ := by
          rw [sub_lie, smul_lie, sub_eq_zero] at hkv
          exact hkv
        rw [lie_smul, lie_smul, huz, hvz, smul_smul, smul_smul, mul_comm (α v) (α u), sub_self] }
  refine ⟨δ, ?_⟩
  rintro ⟨y, hy⟩
  -- Since `δ(K) = 0`, we have `y ∈ C_L(K) ≤ L^n`.
  have hyC : y ∈ C := by
    intro k hk
    have h1 : δ k = ⁅y, k⁆ := by simp [hy]
    have h2 : δ k = 0 := by
      change α k • z = 0
      rw [(hα_ker k).mpr hk, zero_smul]
    exact h1.symm.trans h2
  have hyLn : y ∈ LieModule.lowerCentralSeries F L L n := hPn hyC
  -- Then `z = δ(x) = [y, x] = -[x, y] ∈ [L, L^n] = L^{n+1}`, contradiction!
  have hz_eq : z = -⁅x, y⁆ := by
    have h1 : δ x = ⁅y, x⁆ := by simp [hy]
    have h2 : δ x = z := by
      change α x • z = z
      rw [hαx, one_smul]
    rw [← h2, h1, ← lie_skew]
  have hz_in : z ∈ LieModule.lowerCentralSeries F L L (n + 1) := by
    rw [hz_eq]
    apply (LieModule.lowerCentralSeries F L L (n + 1)).neg_mem
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie trivial hyLn
  exact hz_not hz_in

/-- **Exercise 3.10** (Humphreys p. 14): Let `L` be a finite-dimensional Lie algebra, `K` an ideal
of `L` such that `L / K` is nilpotent and `ad x|_K` is nilpotent for all `x ∈ L`. Then `L` is
nilpotent. -/
theorem exercise_3_10 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (K : LieIdeal F L) [LieRing.IsNilpotent (L ⧸ K)]
    (hK : ∀ x : L, IsNilpotent (LieModule.toEnd F L K x)) :
    LieRing.IsNilpotent L := by
  rw [LieAlgebra.isNilpotent_iff_forall (R := F) (L := L)]
  intro x
  -- Step 1: Since `L ⧸ K` is nilpotent, `ad (K.mkQ x)` is nilpotent, say `(ad (K.mkQ x))^m = 0`.
  have hQnil : IsNilpotent (LieAlgebra.ad F (L ⧸ K) (K.mkQ x)) :=
    LieModule.isNilpotent_toEnd_of_isNilpotent F (L ⧸ K) (L ⧸ K) (K.mkQ x)
  obtain ⟨m, hm⟩ := hQnil
  have hpow_mkQ : ∀ k : ℕ, ∀ y : L,
      K.mkQ (((LieAlgebra.ad F L x) ^ k) y) =
        ((LieAlgebra.ad F (L ⧸ K) (K.mkQ x)) ^ k) (K.mkQ y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      simp [LieAlgebra.ad_apply]
  have hmemK : ∀ y : L, ((LieAlgebra.ad F L x) ^ m) y ∈ K := by
    intro y
    rw [← LieSubmodule.Quotient.mk_eq_zero']
    change K.mkQ (((LieAlgebra.ad F L x) ^ m) y) = 0
    rw [hpow_mkQ, hm]
    rfl
  -- Step 2: `ad x|_K` is nilpotent, say `(toEnd K x)^r = 0`.
  obtain ⟨r, hr⟩ := hK x
  have hpow_K : ∀ k : ℕ, ∀ u : K,
      (((LieModule.toEnd F L K x) ^ k) u : L) = ((LieAlgebra.ad F L x) ^ k) (u : L) := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih =>
      intro u
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ih]
      rfl
  -- Step 3: Combine: `(ad x)^(r + m) = 0`.
  refine ⟨r + m, ?_⟩
  ext y
  rw [pow_add, mul_apply_eq_comp]
  have hu : (((LieModule.toEnd F L K x) ^ r) ⟨((LieAlgebra.ad F L x) ^ m) y, hmemK y⟩ : L) = 0 := by
    rw [hr]; rfl
  simpa [hpow_K] using hu

end Exercises3

end HumphreysCh1
