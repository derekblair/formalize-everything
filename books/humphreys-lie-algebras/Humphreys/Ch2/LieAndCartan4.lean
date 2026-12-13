import Humphreys.Ch1.Definitions1
import Humphreys.Ch1.Exercises1
import Humphreys.Ch1.IdealsAndHomomorphisms2
import Humphreys.Ch1.SolvableNilpotent3
import Mathlib.Algebra.Lie.AdjointAction.JordanChevalley
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.JordanChevalley
import TauCeti.Algebra.Lie.Derivation.JordanChevalley
import TauCeti.Algebra.Lie.Solvable.Derived

/-!
# Humphreys, Chapter II, §4 — Theorems of Lie and Cartan (pp. 15–21)

Formalization of J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*
(Springer GTM 9, 1972; 3rd printing, revised, 1980), Chapter II, §4:

- **§4.1 Lie's Theorem (pp. 15–17):** **Theorem 4.1 (Lie's Theorem)**, **Corollary 4.1A**
  (invariant complete flag and upper-triangular matrix basis), **Corollary 4.1B** (chain of ideals
  of every dimension), and **Corollary 4.1C** (`ad_L x` nilpotent for `x ∈ [LL]`, `[LL]` nilpotent).
- **§4.2 Jordan-Chevalley decomposition (pp. 17–19, arbitrary characteristic, algebraically closed
  `F`):** Semisimple endomorphisms (minimal polynomial with distinct roots ↔ diagonalizable),
  simultaneous diagonalization of commuting semisimple endomorphisms, **Proposition 4.2(a)–(c)**
  (additive Jordan-Chevalley decomposition with zero-constant-term polynomials `p, q` and subspace
  preservation), **Lemma 4.2A** (`ad x = ad x_s + ad x_n`), formula `(*)`, and **Lemma 4.2B**
  (`Der A` contains semisimple and nilpotent parts of all its elements for any finite-dimensional
  non-associative `F`-algebra `A`, plus the specialization to `LieDerivation F L L`).
- **§4.3 Cartan's Criterion (pp. 19–20):** Trace associativity identity `(*)`, **Lemma 4.3**,
  **Theorem 4.3 (Cartan's Criterion)**, and **Corollary 4.3**.
- **Exercises 4.1–4.8 (pp. 20–21):** All 8 exercises formalized literally (including the prime
  characteristic Lie's Theorem bound `dim V < char F`, explicit `p × p` counterexamples to Lie's
  Theorem and Corollary 4.1C in every prime characteristic `p`, commuting and noncommuting Jordan
  decomposition behavior, formula `(*)`, converse of Theorem 4.3, and basis-reduction + Exercise 1.2
  solvability via Cartan's Criterion).
-/

open Matrix LieAlgebra LieModule Module Module.End Polynomial
open HumphreysCh1

namespace HumphreysCh2

open scoped HumphreysCh1.AssocLie

/-! ## §4.1 Lie's Theorem (pp. 15–17) -/

section Sec4_1

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- **Theorem 4.1 (Lie's Theorem)** (Humphreys p. 15): Let `L` be a solvable subalgebra of `gl(V)`,
`V` finite dimensional over an algebraically closed field `F` of characteristic `0`. If `V ≠ 0`,
then `V` contains a common eigenvector for all the endomorphisms in `L`. -/
theorem theorem_4_1 {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Nontrivial V] (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.IsSolvable L] :
    ∃ (v : V), v ≠ 0 ∧ ∃ (lam : L →ₗ[F] F), ∀ x : L, (x : Module.End F V) v = lam x • v := by
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable F L V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hvne : v ≠ 0 := by
    intro h
    apply hv0
    exact Subtype.ext h
  refine ⟨v, hvne, χ, fun x => ?_⟩
  exact (LieModule.mem_weightSpace χ v).mp hv x

/-- Helper building the invariant complete flag and upper-triangular basis of Corollary 4.1A
simultaneously by induction on `n = finrank F V`. -/
private theorem corollary_4_1A_aux :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      Module.finrank F V = n →
      ∀ (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.IsSolvable L],
        (∃ (flag : Fin (n + 1) → Submodule F V),
          flag 0 = ⊥ ∧ flag (Fin.last n) = ⊤ ∧ Monotone flag ∧
          (∀ i : Fin (n + 1), Module.finrank F (flag i) = i) ∧
          (∀ x : L, ∀ i : Fin (n + 1),
            (flag i).map (x : Module.End F V) ≤ flag i)) ∧
        (∃ (b : Module.Basis (Fin n) F V),
          ∀ x : L, LinearMap.toMatrix b b (x : Module.End F V) ∈ upperTriangularLie n F)
  | 0, V, _, _, _, hdim, L, _ => by
      have : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨⟨fun _ => ⊥, rfl, Subsingleton.elim _ _, fun _ _ _ => le_rfl,
        fun i => by
          have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
          simp,
        fun _ _ => by simp⟩,
        ⟨Module.Basis.empty V, fun x => by
          rw [TauCeti.mem_upperTriangular_iff]
          intro i; exact Fin.elim0 i⟩⟩
  | n + 1, V, _, _, _, hdim, L, hsol => by
      have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
      obtain ⟨v, hv0, lam, hvL⟩ := theorem_4_1 (F := F) L
      let V1 : Submodule F V := F ∙ v
      have hV1_dim : Module.finrank F V1 = 1 := finrank_span_singleton hv0
      have hV1_inv : ∀ x : L, V1.map (x : Module.End F V) ≤ V1 := by
        intro x
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [map_smul, hvL x, smul_comm]
        exact Submodule.smul_mem V1 _ (Submodule.smul_mem V1 _ (Submodule.mem_span_singleton_self v))
      let W := V ⧸ V1
      have hWdim : Module.finrank F W = n := by
        dsimp only [W]
        have h := Submodule.finrank_quotient_add_finrank V1
        rw [hV1_dim, hdim] at h
        omega
      let desc : L →ₗ⁅F⁆ Module.End F W :=
        { toFun := fun x => Submodule.mapQ V1 V1 (x : Module.End F V)
            (Submodule.map_le_iff_le_comap.mp (hV1_inv x))
          map_add' := fun x y => by ext u; rfl
          map_smul' := fun c x => by ext u; rfl
          map_lie' := fun {x y} => by ext u; rfl }
      let L' : LieSubalgebra F (Module.End F W) := desc.range
      have hsurj : Function.Surjective desc.rangeRestrict := by
        rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
      have : LieAlgebra.IsSolvable L' :=
        (HumphreysCh1.proposition_3_1_a (F := F) (L := L)).2 desc.rangeRestrict hsurj
      obtain ⟨⟨Wflag, hW0, hWtop, hWmono, hWrank, hWinv⟩, ⟨bW, hbW⟩⟩ :=
        corollary_4_1A_aux n W hWdim L'
      let flag : Fin (n + 2) → Submodule F V :=
        Fin.cases ⊥ (fun i => (Wflag i).comap V1.mkQ)
      have hflag0 : flag 0 = ⊥ := rfl
      have hflag_succ : ∀ i : Fin (n + 1), flag i.succ = (Wflag i).comap V1.mkQ := fun _ => rfl
      have hflag_top : flag (Fin.last (n + 1)) = ⊤ := by
        change (Wflag (Fin.last n)).comap V1.mkQ = ⊤
        rw [hWtop, Submodule.comap_top]
      have hflag_mono : Monotone flag := by
        intro i j hij
        refine Fin.cases ?_ (fun i' => ?_) i hij
        · intro _; exact bot_le
        · refine Fin.cases ?_ (fun j' h => ?_) j
          · intro h; exact absurd h (by simp)
          · exact Submodule.comap_mono (hWmono (Fin.succ_le_succ_iff.mp h))
      have hflag_rank : ∀ i : Fin (n + 2), Module.finrank F (flag i) = i := by
        intro i
        refine Fin.cases (by simp [hflag0]) (fun i' => ?_) i
        rw [hflag_succ]
        let res : ((Wflag i').comap V1.mkQ) →ₗ[F] (Wflag i') :=
          { toFun := fun u => ⟨V1.mkQ u.1, u.2⟩
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        have hres_surj : Function.Surjective res := by
          rintro ⟨q, hq⟩
          obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective V1 q
          exact ⟨⟨u, hq⟩, rfl⟩
        have hker_dim : Module.finrank F (LinearMap.ker res) = 1 := by
          let e : V1 ≃ₗ[F] LinearMap.ker res :=
            { toFun := fun u => ⟨⟨u.1, by
                rw [Submodule.mem_comap, Submodule.mkQ_apply,
                  (Submodule.Quotient.mk_eq_zero V1).mpr u.2]
                exact (Wflag i').zero_mem⟩, by
                rw [LinearMap.mem_ker]; apply Subtype.ext
                exact (Submodule.Quotient.mk_eq_zero V1).mpr u.2⟩
              invFun := fun u => ⟨u.1.1, by
                have h0 : V1.mkQ u.1.1 = 0 := congrArg Subtype.val u.2
                exact (Submodule.Quotient.mk_eq_zero V1).mp h0⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [← e.finrank_eq, hV1_dim]
        have hrank_null := LinearMap.finrank_range_add_finrank_ker res
        rw [LinearMap.range_eq_top.mpr hres_surj, finrank_top, hWrank i', hker_dim] at hrank_null
        simpa [Fin.val_succ, add_comm] using hrank_null.symm
      have hflag_inv : ∀ x : L, ∀ i : Fin (n + 2),
          (flag i).map (x : Module.End F V) ≤ flag i := by
        intro x i
        refine Fin.cases (by simp [hflag0]) (fun i' => ?_) i
        rw [hflag_succ]
        rintro _ ⟨u, hu, rfl⟩
        rw [Submodule.mem_comap]
        have hq : V1.mkQ ((x : Module.End F V) u) = desc x (V1.mkQ u) := rfl
        rw [hq]
        exact hWinv ⟨desc x, ⟨x, rfl⟩⟩ i' ⟨V1.mkQ u, hu, rfl⟩
      -- Build lifted basis `b` of `V`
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
        have hg_succ := Fintype.linearIndependent_iff.mp bW.linearIndependent
          (fun i => g i.succ) hq'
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
      have hb_mkQ : ∀ u : V, ∀ i : Fin n, b.repr u i.succ = bW.repr (V1.mkQ u) i := by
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
      refine ⟨⟨flag, hflag0, hflag_top, hflag_mono, hflag_rank, hflag_inv⟩, ⟨b, fun x => ?_⟩⟩
      rw [TauCeti.mem_upperTriangular_iff]
      intro p q hpq
      rw [LinearMap.toMatrix_apply]
      refine Fin.cases (fun h => ?_) (fun q' h => ?_) q hpq
      · -- `q = 0`, `0 < p`: `p = p'.succ`
        refine Fin.cases (fun h => absurd h (by simp)) (fun p' _ => ?_) p h
        rw [hb0, hvL x, map_smul, Finsupp.smul_apply, ← hb0, b.repr_self]
        simp [Fin.succ_ne_zero]
      · refine Fin.cases (fun h => absurd h (by simp)) (fun p' h => ?_) p h
        rw [hb_mkQ, hbsucc]
        have hmq : V1.mkQ ((x : Module.End F V) (w q')) = desc x (bW q') := by
          rw [← hw q']; rfl
        rw [hmq]
        have hmat := TauCeti.mem_upperTriangular_iff.mp (hbW ⟨desc x, ⟨x, rfl⟩⟩)
          p' q' (Fin.succ_lt_succ_iff.mp h)
        simpa [LinearMap.toMatrix_apply] using hmat

/-- **Corollary 4.1A (Flag form)** (Humphreys p. 16): Let `L` be a solvable subalgebra of `gl(V)`,
`dim V = n < ∞`. Then `L` stabilizes a complete flag `0 = V_0 ⊂ V_1 ⊂ … ⊂ V_n = V` with
`dim V_i = i`. -/
theorem corollary_4_1A_flag {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.IsSolvable L] :
    ∃ (flag : Fin (Module.finrank F V + 1) → Submodule F V),
      flag 0 = ⊥ ∧ flag (Fin.last (Module.finrank F V)) = ⊤ ∧ Monotone flag ∧
      (∀ i : Fin (Module.finrank F V + 1), Module.finrank F (flag i) = i) ∧
      (∀ x : L, ∀ i : Fin (Module.finrank F V + 1),
        (flag i).map (x : Module.End F V) ≤ flag i) :=
  (corollary_4_1A_aux (Module.finrank F V) V rfl L).1

/-- **Corollary 4.1A (Matrix form)** (Humphreys p. 16): Let `L` be a solvable subalgebra of `gl(V)`,
`dim V = n < ∞`. Then there exists a basis of `V` relative to which the matrices of `L` are all
upper triangular (in `t(n, F)`). -/
theorem corollary_4_1A_matrix {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.IsSolvable L] :
    ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V),
      ∀ x : L, LinearMap.toMatrix b b (x : Module.End F V) ∈
        upperTriangularLie (Module.finrank F V) F :=
  (corollary_4_1A_aux (Module.finrank F V) V rfl L).2

/-- **Corollary 4.1B** (Humphreys p. 16): Let `L` be a finite-dimensional solvable Lie algebra.
Then there exists a chain of ideals `0 = L_0 ⊂ L_1 ⊂ … ⊂ L_n = L` such that `dim L_i = i`. -/
theorem corollary_4_1B {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsSolvable L] :
    ∃ (ideals : Fin (Module.finrank F L + 1) → LieIdeal F L),
      ideals 0 = ⊥ ∧ ideals (Fin.last (Module.finrank F L)) = ⊤ ∧ Monotone ideals ∧
      (∀ i : Fin (Module.finrank F L + 1), Module.finrank F (ideals i) = i) := by
  let adL : LieSubalgebra F (Module.End F L) := (LieAlgebra.ad F L).range
  have hsurj : Function.Surjective (LieAlgebra.ad F L).rangeRestrict := by
    rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have : LieAlgebra.IsSolvable adL :=
    (HumphreysCh1.proposition_3_1_a (F := F) (L := L)).2 (LieAlgebra.ad F L).rangeRestrict hsurj
  obtain ⟨flag, h0, htop, hmono, hrank, hinv⟩ := corollary_4_1A_flag (F := F) adL
  refine ⟨fun i =>
    { flag i with
      lie_mem := fun {x y} hy => hinv ⟨LieAlgebra.ad F L x, ⟨x, rfl⟩⟩ i ⟨y, hy, rfl⟩ },
    ?_, ?_, ?_, hrank⟩
  · exact LieSubmodule.toSubmodule_injective h0
  · exact LieSubmodule.toSubmodule_injective htop
  · intro i j hij; exact hmono hij

omit [IsAlgClosed F] in
/-- **Corollary 4.1C** (Humphreys p. 16): Let `L` be a finite-dimensional solvable Lie algebra.
Then `x ∈ [LL]` implies `ad_L x` is nilpotent; in particular, `[LL]` is nilpotent. -/
theorem corollary_4_1C {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [LieAlgebra.IsSolvable L] :
    (∀ x ∈ derivedSeries F L 1, IsNilpotent (LieAlgebra.ad F L x)) ∧
      LieRing.IsNilpotent (derivedSeries F L 1) := by
  have hnilMod : LieModule.IsNilpotent (derivedSeries F L 1) L :=
    TauCeti.isNilpotent_derivedSeries_of_isSolvable (K := F) (L := L) L
  have had : ∀ x ∈ derivedSeries F L 1, IsNilpotent (LieAlgebra.ad F L x) := by
    intro x hx
    exact (LieModule.isNilpotent_iff_forall' (R := F)).mp hnilMod ⟨x, hx⟩
  refine ⟨had, ?_⟩
  rw [LieAlgebra.isNilpotent_iff_forall (R := F)]
  intro ⟨x, hx⟩
  exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
    (derivedSeries F L 1 : LieSubalgebra F L) (had x hx)

end Sec4_1

/-! ## §4.2 Jordan-Chevalley decomposition (pp. 17–19, arbitrary characteristic) -/

section Sec4_2

variable {F : Type*} [Field F] [IsAlgClosed F]

/-- **Humphreys §4.2 (p. 17):** Over an algebraically closed field (of arbitrary characteristic),
an endomorphism `x ∈ End V` (`dim V < ∞`) is semisimple iff its minimal polynomial is separable
(distinct roots), and iff `x` is diagonalizable (admits a basis of eigenvectors). -/
theorem isSemisimple_iff_minpoly_separable {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (x : Module.End F V) :
    x.IsSemisimple ↔ (minpoly F x).Separable := by
  constructor
  · intro hx
    exact (PerfectField.separable_iff_squarefree).mpr hx.minpoly_squarefree
  · intro hsep
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree (minpoly.aeval F x)

theorem isSemisimple_iff_diagonalizable {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (x : Module.End F V) :
    x.IsSemisimple ↔
      ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V) (d : Fin (Module.finrank F V) → F),
        ∀ i, x (b i) = d i • b i := by
  constructor
  · intro hx
    classical
    have htop := hx.iSup_eigenspace_eq_top
    let decomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      x.eigenspaces_iSupIndep htop
    let b0 := decomp.collectedBasis fun μ => Module.finBasis F (x.eigenspace μ)
    have : Fintype ((μ : F) × Fin (Module.finrank F (x.eigenspace μ))) :=
      FiniteDimensional.fintypeBasisIndex b0
    let e : Fin (Module.finrank F V) ≃ ((μ : F) × Fin (Module.finrank F (x.eigenspace μ))) :=
      (Fintype.equivFinOfCardEq (by
        rw [← Module.finrank_eq_card_basis b0])).symm
    refine ⟨b0.reindex e.symm, fun i => (e i).1, fun i => ?_⟩
    simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Module.End.mem_eigenspace_iff.mp (decomp.collectedBasis_mem _ (e i))
  · rintro ⟨b, d, hbd⟩
    classical
    let s : Finset F := Finset.univ.image d
    let p : Polynomial F := ∏ a ∈ s, (X - C a)
    have hsep : p.Separable := Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ => id
    have hp0 : Polynomial.aeval x p = 0 := by
      apply b.ext
      intro i
      have hi : d i ∈ s := Finset.mem_image_of_mem d (Finset.mem_univ i)
      simp only [p]
      rw [LinearMap.zero_apply, ← Finset.mul_prod_erase s (fun a => X - C a) hi,
        map_mul, mul_apply_eq_comp]
      have hlin : (Polynomial.aeval x (X - C (d i))) (b i) = 0 := by
        simp [hbd i]
      have hcomm : Commute (Polynomial.aeval x (∏ a ∈ s.erase (d i), (X - C a)))
          (Polynomial.aeval x (X - C (d i))) :=
        Commute.map (Commute.all _ _) (Polynomial.aeval x)
      rw [← mul_apply_eq_comp, ← hcomm.eq, mul_apply_eq_comp, hlin, map_zero]
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hp0

/-- **Humphreys §4.2 (p. 17):** Commuting semisimple endomorphisms on a finite-dimensional vector
space over an algebraically closed field are simultaneously diagonalizable. -/
theorem exists_basis_simultaneous_diag_of_commute {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {x y : Module.End F V}
    (hx : x.IsSemisimple) (hy : y.IsSemisimple) (hxy : Commute x y) :
    ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V)
      (dx dy : Fin (Module.finrank F V) → F),
      (∀ i, x (b i) = dx i • b i) ∧ (∀ i, y (b i) = dy i • b i) := by
  classical
  have htop := hx.iSup_eigenspace_eq_top
  let decomp := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    x.eigenspaces_iSupIndep htop
  have hy_inv : ∀ μ : F, ∀ v ∈ x.eigenspace μ, y v ∈ x.eigenspace μ := by
    intro μ v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have hcomm_v : x (y v) = y (x v) := LinearMap.congr_fun hxy.eq v
    rw [hcomm_v, hv, map_smul]
  have hy_ss : ∀ μ : F, Module.End.IsSemisimple (y.restrict (hy_inv μ)) := fun μ =>
    hy.restrict (hy_inv μ)
  have hdiag : ∀ μ : F, ∃ (bμ : Module.Basis (Fin (Module.finrank F (x.eigenspace μ))) F
      (x.eigenspace μ)) (dμ : Fin (Module.finrank F (x.eigenspace μ)) → F),
      ∀ j, y.restrict (hy_inv μ) (bμ j) = dμ j • bμ j :=
    fun μ => (isSemisimple_iff_diagonalizable (y.restrict (hy_inv μ))).mp (hy_ss μ)
  choose bμ dμ hbμ using hdiag
  let b0 := decomp.collectedBasis bμ
  have : Fintype ((μ : F) × Fin (Module.finrank F (x.eigenspace μ))) :=
    FiniteDimensional.fintypeBasisIndex b0
  let e : Fin (Module.finrank F V) ≃ ((μ : F) × Fin (Module.finrank F (x.eigenspace μ))) :=
    (Fintype.equivFinOfCardEq (by rw [← Module.finrank_eq_card_basis b0])).symm
  refine ⟨b0.reindex e.symm, fun i => (e i).1, fun i => dμ (e i).1 (e i).2, fun i => ?_, fun i => ?_⟩
  · simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    exact Module.End.mem_eigenspace_iff.mp (decomp.collectedBasis_mem _ (e i))
  · simp only [Module.Basis.reindex_apply, Equiv.symm_symm]
    have hval : b0 (e i) = (bμ (e i).1 (e i).2 : V) := by
      simp [b0, DirectSum.IsInternal.collectedBasis_coe]
    rw [hval]
    have hyval := congrArg Subtype.val (hbμ (e i).1 (e i).2)
    simpa [LinearMap.restrict_apply] using hyval

omit [IsAlgClosed F] in
/-- **Humphreys §4.2 (p. 17):** Restriction of a semisimple endomorphism to an invariant subspace
is semisimple. -/
theorem isSemisimple_restrict_humphreys {V : Type*} [AddCommGroup V] [Module F V]
    {x : Module.End F V} (hx : x.IsSemisimple) {W : Submodule F V}
    (hW : ∀ w ∈ W, x w ∈ W) : Module.End.IsSemisimple (x.restrict hW) :=
  hx.restrict hW

/-- **Proposition 4.2(a)** (Humphreys p. 17): Every endomorphism `x ∈ End V` (`dim V < ∞`,
algebraically closed `F` of arbitrary characteristic) admits a unique additive Jordan-Chevalley
decomposition `x = x_s + x_n` with `x_s` semisimple, `x_n` nilpotent, and `x_s`, `x_n` commuting. -/
theorem proposition_4_2_a {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (x : Module.End F V) :
    ∃! p : Module.End F V × Module.End F V,
      x = p.1 + p.2 ∧ p.1.IsSemisimple ∧ IsNilpotent p.2 ∧ Commute p.1 p.2 := by
  obtain ⟨n, hn, s, hs, hnil, hss, hxeq⟩ := x.exists_isNilpotent_isSemisimple
  have hcomm : Commute s n :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hn
      (Algebra.commute_of_mem_adjoin_self hs).symm
  refine ⟨(s, n), ⟨by rw [hxeq, add_comm], hss, hnil, hcomm⟩, ?_⟩
  rintro ⟨s', n'⟩ ⟨hxeq', hss', hnil', hcomm'⟩
  have huniq := Module.End.isNilpotent_isSemisimple_unique hnil' hss' hnil hss
    hcomm'.symm hcomm.symm (by rw [add_comm n' s', ← hxeq', hxeq])
  exact Prod.ext huniq.2 huniq.1

/-- The unique semisimple part `x_s` of `x ∈ End V` (Proposition 4.2(a)). -/
noncomputable def jordanSemisimplePart {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (x : Module.End F V) : Module.End F V :=
  (proposition_4_2_a (F := F) x).choose.1

/-- The unique nilpotent part `x_n` of `x ∈ End V` (Proposition 4.2(a)). -/
noncomputable def jordanNilpotentPart {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (x : Module.End F V) : Module.End F V :=
  (proposition_4_2_a (F := F) x).choose.2

theorem jordanParts_spec {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (x : Module.End F V) :
    x = jordanSemisimplePart (F := F) x + jordanNilpotentPart (F := F) x ∧
      (jordanSemisimplePart (F := F) x).IsSemisimple ∧
      IsNilpotent (jordanNilpotentPart (F := F) x) ∧
      Commute (jordanSemisimplePart (F := F) x) (jordanNilpotentPart (F := F) x) :=
  (proposition_4_2_a (F := F) x).choose_spec.1

theorem jordanParts_unique {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {x s n : Module.End F V} (hxeq : x = s + n) (hss : s.IsSemisimple) (hnil : IsNilpotent n)
    (hcomm : Commute s n) :
    s = jordanSemisimplePart (F := F) x ∧ n = jordanNilpotentPart (F := F) x := by
  have h := (proposition_4_2_a (F := F) x).choose_spec.2 (s, n) ⟨hxeq, hss, hnil, hcomm⟩
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Helper: If `s = aeval x P` is the semisimple part of `x`, then `s = aeval x p` for a polynomial
`p` with ZERO constant term (`p.coeff 0 = 0`). -/
private theorem exists_poly_coeff_zero_jordanSemisimplePart {V : Type*} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (x : Module.End F V) :
    ∃ p : Polynomial F, p.coeff 0 = 0 ∧ Polynomial.aeval x p = jordanSemisimplePart (F := F) x := by
  obtain ⟨n0, hn0, s0, hs0, hnil0, hss0, hxeq0⟩ := x.exists_isNilpotent_isSemisimple
  have hcomm0 : Commute s0 n0 :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hn0
      (Algebra.commute_of_mem_adjoin_self hs0).symm
  have hs0_eq : s0 = jordanSemisimplePart (F := F) x :=
    (jordanParts_unique (by rw [hxeq0, add_comm]) hss0 hnil0 hcomm0).1
  rw [← hs0_eq]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hs0
  obtain ⟨P, hP⟩ := hs0
  change Polynomial.aeval x P = s0 at hP
  by_cases hker : LinearMap.ker x = ⊥
  · -- `x` is injective on finite-dim `V`, so `minpoly F x` has nonzero constant term
    let m := minpoly F x
    have hm0 : m.coeff 0 ≠ 0 := by
      intro h0
      have hdvd : Polynomial.X ∣ m := Polynomial.X_dvd_iff.mpr h0
      obtain ⟨q, hq⟩ := hdvd
      have hm_ne : m ≠ 0 := minpoly.ne_zero_of_finite F x
      have hq_ne : q ≠ 0 := fun hq0 => hm_ne (by simp [hq, hq0])
      have hq_lt : q.natDegree < m.natDegree := by
        rw [hq, Polynomial.natDegree_X_mul hq_ne]; omega
      have hxq0 : x * Polynomial.aeval x q = 0 := by
        have hmin : Polynomial.aeval x m = 0 := minpoly.aeval F x
        rw [hq, map_mul, Polynomial.aeval_X] at hmin
        exact hmin
      have hqa0 : Polynomial.aeval x q = 0 := by
        ext v
        have hv : x ((Polynomial.aeval x q) v) = 0 := LinearMap.congr_fun hxq0 v
        have hvker : (Polynomial.aeval x q) v ∈ LinearMap.ker x := hv
        rwa [hker, Submodule.mem_bot] at hvker
      have hdvd' : m ∣ q := minpoly.dvd F x hqa0
      have hle := Polynomial.natDegree_le_of_dvd hdvd' hq_ne
      omega
    -- Express `1` as a polynomial in `x` with zero constant term: `u = -(m.coeff 0)⁻¹ • (m - C (m.coeff 0))`
    let u : Polynomial F := -(m.coeff 0)⁻¹ • (m - Polynomial.C (m.coeff 0))
    have hu0 : u.coeff 0 = 0 := by
      simp [u]
    have hua : Polynomial.aeval x u = 1 := by
      simp only [u, map_smul, map_sub, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      have hmin : Polynomial.aeval x m = 0 := minpoly.aeval F x
      rw [hmin, zero_sub, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    let p : Polynomial F := P - Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 0) * u
    refine ⟨p, ?_, ?_⟩
    · simp [p, hu0]
    · simp only [p, map_add, map_sub, map_mul, Polynomial.aeval_C, hua, mul_one, sub_add_cancel, hP]
  · -- `ker x ≠ ⊥`: pick nonzero `v ∈ ker x`; then `s0 v = 0`, forcing `P.coeff 0 = 0`!
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hxv : x v = 0 := hv_mem
    have hker_inv_s : ∀ w ∈ LinearMap.ker x, s0 w ∈ LinearMap.ker x := by
      intro w hw
      have hcomm_sx : Commute s0 x := (Algebra.commute_of_mem_adjoin_self
        (show s0 ∈ Algebra.adjoin F {x} by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨P, hP⟩)).symm
      change x (s0 w) = 0
      rw [← mul_apply_eq_comp, ← hcomm_sx.eq, mul_apply_eq_comp, hw, map_zero]
    have hker_inv_n : ∀ w ∈ LinearMap.ker x, n0 w ∈ LinearMap.ker x := by
      intro w hw
      change x (n0 w) = 0
      have hcomm_nx : Commute n0 x := (Algebra.commute_of_mem_adjoin_self hn0).symm
      rw [← mul_apply_eq_comp, ← hcomm_nx.eq, mul_apply_eq_comp, hw, map_zero]
    have hs_res_ss : Module.End.IsSemisimple (s0.restrict hker_inv_s) := hss0.restrict hker_inv_s
    have hn_res_nil : IsNilpotent (n0.restrict hker_inv_n) := by
      obtain ⟨k, hk⟩ := hnil0
      refine ⟨k, ?_⟩
      ext ⟨w, hw⟩
      have hpow : ∀ m : ℕ, (((n0.restrict hker_inv_n : Module.End F _) ^ m) ⟨w, hw⟩ : V) =
          (n0 ^ m) w := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
          simp [ihm]
      change (((n0.restrict hker_inv_n : Module.End F _) ^ k) ⟨w, hw⟩ : V) = 0
      rw [hpow k, hk, LinearMap.zero_apply]
    have hs_eq_neg_n : s0.restrict hker_inv_s = -(n0.restrict hker_inv_n) := by
      ext ⟨w, hw⟩
      have hx0 : x w = 0 := hw
      have hsum : n0 w + s0 w = 0 := by
        have := LinearMap.congr_fun hxeq0 w
        simpa [hx0] using this.symm
      change s0 w = -(n0 w)
      exact eq_neg_of_add_eq_zero_right hsum
    have hs_res_nil : IsNilpotent (s0.restrict hker_inv_s) := by
      rw [hs_eq_neg_n]; exact hn_res_nil.neg
    have hs_res_zero : s0.restrict hker_inv_s = 0 :=
      Module.End.eq_zero_of_isNilpotent_isSemisimple hs_res_nil hs_res_ss
    have hs0v : s0 v = 0 := congrArg Subtype.val (LinearMap.congr_fun hs_res_zero ⟨v, hv_mem⟩)
    -- Evaluate `(aeval x P) v = P.coeff 0 • v` since `x v = 0`
    have haeval_v : (Polynomial.aeval x P) v = P.coeff 0 • v := by
      rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [LinearMap.smul_apply, pow_succ, mul_apply_eq_comp, hxv, map_zero, smul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0
    have hP0 : P.coeff 0 = 0 := by
      rw [hP, hs0v] at haeval_v
      exact (smul_eq_zero.mp haeval_v.symm).resolve_right hv0
    exact ⟨P, hP0, hP⟩

/-- **Proposition 4.2(b)** (Humphreys p. 17): There exist polynomials `p(T), q(T)` without constant
term such that `x_s = p(x)` and `x_n = q(x)`. In particular, `x_s` and `x_n` commute with every
endomorphism commuting with `x`. -/
theorem proposition_4_2_b {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (x : Module.End F V) :
    (∃ p q : Polynomial F,
      p.coeff 0 = 0 ∧ q.coeff 0 = 0 ∧
      Polynomial.aeval x p = jordanSemisimplePart (F := F) x ∧
      Polynomial.aeval x q = jordanNilpotentPart (F := F) x) ∧
    (∀ y : Module.End F V, Commute x y →
      Commute (jordanSemisimplePart (F := F) x) y ∧
      Commute (jordanNilpotentPart (F := F) x) y) := by
  obtain ⟨p, hp0, hp⟩ := exists_poly_coeff_zero_jordanSemisimplePart (F := F) x
  let q : Polynomial F := Polynomial.X - p
  have hq0 : q.coeff 0 = 0 := by simp [q, hp0]
  have hq : Polynomial.aeval x q = jordanNilpotentPart (F := F) x := by
    have hsum := (jordanParts_spec (F := F) x).1
    simp only [q, map_sub, Polynomial.aeval_X, hp]
    exact (eq_sub_of_add_eq' hsum.symm).symm
  refine ⟨⟨p, q, hp0, hq0, hp, hq⟩, fun y hxy => ?_⟩
  have hps : jordanSemisimplePart (F := F) x ∈ Algebra.adjoin F {x} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, hp⟩
  have hqn : jordanNilpotentPart (F := F) x ∈ Algebra.adjoin F {x} := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨q, hq⟩
  exact ⟨(Algebra.commute_of_mem_adjoin_singleton_of_commute hps hxy.symm).symm,
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hqn hxy.symm).symm⟩

omit [IsAlgClosed F] in
/-- Helper: if `p` has zero constant term and `x` maps `B` into `A ≤ B`, then `aeval x p` maps
`B` into `A`. -/
private theorem aeval_mapsTo_of_coeff_zero {V : Type*} [AddCommGroup V] [Module F V]
    {A B : Submodule F V} (hAB : A ≤ B) {x : Module.End F V}
    (hx : ∀ b ∈ B, x b ∈ A) {p : Polynomial F} (hp0 : p.coeff 0 = 0) :
    ∀ b ∈ B, (Polynomial.aeval x p) b ∈ A := by
  have hpow : ∀ k : ℕ, 1 ≤ k → ∀ b ∈ B, (x ^ k) b ∈ A := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ihm =>
      intro b hb
      cases m with
      | zero => simpa using hx b hb
      | succ m' =>
        rw [pow_succ', mul_apply_eq_comp]
        exact hx _ (hAB (ihm (Nat.succ_pos _) b hb))
  intro b hb
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem A fun k _ => ?_
  by_cases hk0 : k = 0
  · subst hk0; simp [hp0]
  · rw [LinearMap.smul_apply]
    exact Submodule.smul_mem A _ (hpow k (Nat.pos_of_ne_zero hk0) b hb)

/-- **Proposition 4.2(c)** (Humphreys p. 17): If `A ⊂ B ⊂ V` are subspaces and `x` maps `B` into
`A`, then `x_s` and `x_n` also map `B` into `A`. -/
theorem proposition_4_2_c {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {A B : Submodule F V} (hAB : A ≤ B) {x : Module.End F V}
    (hx : ∀ b ∈ B, x b ∈ A) :
    (∀ b ∈ B, jordanSemisimplePart (F := F) x b ∈ A) ∧
    (∀ b ∈ B, jordanNilpotentPart (F := F) x b ∈ A) := by
  obtain ⟨⟨p, q, hp0, hq0, hp, hq⟩, -⟩ := proposition_4_2_b (F := F) x
  exact ⟨fun b hb => hp ▸ aeval_mapsTo_of_coeff_zero hAB hx hp0 b hb,
    fun b hb => hq ▸ aeval_mapsTo_of_coeff_zero hAB hx hq0 b hb⟩

/-- **Lemma 4.2A** (Humphreys p. 18): Let `x ∈ End V` (`dim V < ∞`), `x = x_s + x_n` its Jordan
decomposition. Then `ad x = ad x_s + ad x_n` is the Jordan decomposition of `ad x` in
`End (End V)`. -/
theorem lemma_4_2A {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (x : Module.End F V) :
    LieAlgebra.ad F (Module.End F V) (jordanSemisimplePart (F := F) x) =
      jordanSemisimplePart (F := F) (LieAlgebra.ad F (Module.End F V) x) ∧
    LieAlgebra.ad F (Module.End F V) (jordanNilpotentPart (F := F) x) =
      jordanNilpotentPart (F := F) (LieAlgebra.ad F (Module.End F V) x) := by
  obtain ⟨hxeq, hss, hnil, hcomm⟩ := jordanParts_spec (F := F) x
  exact jordanParts_unique (F := F)
    (by conv_lhs => rw [hxeq]; exact map_add (LieAlgebra.ad F (Module.End F V)) _ _)
    (LieAlgebra.ad_isSemisimple_of_isSemisimple hss)
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := F) hnil)
    (LieAlgebra.commute_ad_of_commute hcomm)

/-- **Humphreys §4.2 formula `(*)` (pp. 18–19) & Exercise 4.6 (p. 21):**
For any derivation `δ` of a (not necessarily associative) `F`-algebra `A`, arbitrary `a, b ∈ F`,
`x, y ∈ A`, and `n : ℕ`:
`(δ - (a + b)·1)^n (x * y) = ∑_{i=0}^n C(n, i) · ((δ - a·1)^(n - i) x) * ((δ - b·1)^i y)`. -/
theorem formula_4_2_star {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (δ : Module.End K A) (hδ : ∀ u v : A, δ (u * v) = δ u * v + u * δ v)
    (a b : K) (n : ℕ) (x y : A) :
    ((δ - (a + b) • (1 : Module.End K A)) ^ n) (x * y) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i) •
          (((δ - a • (1 : Module.End K A)) ^ (n - i)) x *
            ((δ - b • (1 : Module.End K A)) ^ i) y) := by
  set α : Module.End K A := δ - a • 1
  set β : Module.End K A := δ - b • 1
  have hstep : ∀ u v : A, (δ - (a + b) • (1 : Module.End K A)) (u * v) = α u * v + u * β v := by
    intro u v
    have h1 : (δ - (a + b) • (1 : Module.End K A)) (u * v) =
        δ (u * v) - a • (u * v) - b • (u * v) := by
      change δ (u * v) - (a + b) • (u * v) = _
      rw [add_smul, sub_add_eq_sub_sub]
    have h2 : α u * v + u * β v = (δ u * v - a • (u * v)) + (u * δ v - b • (u * v)) := by
      change (δ u - a • u) * v + u * (δ v - b • v) = _
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    rw [h1, h2, hδ]; abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp_rw [map_nsmul, hstep, smul_add, Finset.sum_add_distrib]
    have hL :
        ∑ i ∈ Finset.range (n + 1), n.choose i • (α ((α ^ (n - i)) x) * (β ^ i) y) =
          ∑ i ∈ Finset.range (n + 2),
            (if i ≤ n then n.choose i else 0) • ((α ^ (n + 1 - i)) x * (β ^ i) y) := by
      symm
      rw [Finset.sum_range_succ]
      have hlast : ¬ (n + 1 ≤ n) := by omega
      simp only [hlast, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [hin, ↓reduceIte]
      have hsub : n + 1 - i = (n - i) + 1 := by omega
      rw [hsub, pow_succ', mul_apply_eq_comp]
    have hR :
        ∑ i ∈ Finset.range (n + 1), n.choose i • ((α ^ (n - i)) x * β ((β ^ i) y)) =
          ∑ i ∈ Finset.range (n + 2),
            (if 1 ≤ i then n.choose (i - 1) else 0) • ((α ^ (n + 1 - i)) x * (β ^ i) y) := by
      symm
      rw [Finset.sum_range_succ']
      have h0 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : 1 ≤ i + 1 := Nat.succ_pos i
      simp only [h1, ↓reduceIte, Nat.add_sub_cancel, Nat.add_sub_add_right]
      rw [pow_succ', mul_apply_eq_comp]
    rw [hL, hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← add_smul]
    congr 1
    have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hin : i = n + 1
      · subst hin; simp
      · have h1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have h2 : i ≤ n := by omega
        simp only [h1, h2, ↓reduceIte]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        simp [Nat.choose_succ_succ, add_comm]

/-- **Lemma 4.2B** (Humphreys p. 18): Let `A` be a finite-dimensional (not necessarily associative)
`F`-algebra over an algebraically closed field `F` of arbitrary characteristic. Then `Der A`
contains the semisimple and nilpotent parts (in `End A`) of all its elements. -/
theorem lemma_4_2B {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] [FiniteDimensional F A]
    {δ : Module.End F A} (hδ : δ ∈ derLieAlgebra F A) :
    jordanSemisimplePart (F := F) δ ∈ derLieAlgebra F A ∧
    jordanNilpotentPart (F := F) δ ∈ derLieAlgebra F A := by
  have hleib : ∀ u v : A, δ (u * v) = δ u * v + u * δ v := fun u v => by
    have h := (TauCeti.mem_derivationLieAlgebra (R := F) (A := A)).mp hδ u v
    simpa [add_comm] using h
  set σ := jordanSemisimplePart (F := F) δ
  set ν := jordanNilpotentPart (F := F) δ
  obtain ⟨hδeq, hσ_ss, hν_nil, hσν_comm⟩ := jordanParts_spec (F := F) δ
  have hδσ_comm : Commute δ σ := by
    rw [hδeq]; exact (Commute.refl σ).add_left hσν_comm.symm
  have hsub : δ - σ = ν := by rw [hδeq, add_sub_cancel_left]
  have hgen_mul : ∀ a b : F, ∀ x y : A,
      x ∈ Module.End.maxGenEigenspace δ a →
      y ∈ Module.End.maxGenEigenspace δ b →
      x * y ∈ Module.End.maxGenEigenspace δ (a + b) := by
    intro a b x y hx hy
    rw [Module.End.mem_maxGenEigenspace] at hx hy ⊢
    obtain ⟨k, hk⟩ := hx
    obtain ⟨l, hl⟩ := hy
    refine ⟨k + l, ?_⟩
    rw [formula_4_2_star δ hleib a b (k + l) x y]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hil : l ≤ i
    · rw [Module.End.pow_map_zero_of_le hil hl, mul_zero, smul_zero]
    · have hik : k ≤ k + l - i := by omega
      rw [Module.End.pow_map_zero_of_le hik hk, zero_mul, smul_zero]
  have hσ_der : σ ∈ derLieAlgebra F A := by
    rw [TauCeti.mem_derivationLieAlgebra]
    intro x y
    have htop : ⨆ μ : F, Module.End.maxGenEigenspace δ μ = ⊤ :=
      Module.End.iSup_maxGenEigenspace_eq_top δ
    have hx : x ∈ ⨆ μ : F, Module.End.maxGenEigenspace δ μ := htop ▸ Submodule.mem_top
    have hy : y ∈ ⨆ μ : F, Module.End.maxGenEigenspace δ μ := htop ▸ Submodule.mem_top
    have hev : ∀ {μ : F} {z : A}, z ∈ Module.End.maxGenEigenspace δ μ → σ z = μ • z := fun hz =>
      Module.End.apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hz hδσ_comm
        hσ_ss.isFinitelySemisimple (hsub ▸ hν_nil)
    induction hx using Submodule.iSup_induction' with
    | mem a x hx =>
      induction hy using Submodule.iSup_induction' with
      | mem b y hy =>
        rw [hev hx, hev hy, hev (hgen_mul a b x y hx hy), smul_mul_assoc, mul_smul_comm,
          add_smul]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp only [mul_add, map_add, h1, h2]; abel
    | zero => simp
    | add _ _ _ _ h1 h2 => simp only [add_mul, map_add, h1, h2]; abel
  have hν_der : ν ∈ derLieAlgebra F A := by
    have hνeq : ν = δ - σ := by rw [hδeq, add_sub_cancel_left]
    rw [hνeq]
    exact (derLieAlgebra F A).sub_mem hδ hσ_der
  exact ⟨hσ_der, hν_der⟩

/-- **Lemma 4.2B (Lie derivation specialization)** (Humphreys p. 18 & §5.4): For any
finite-dimensional Lie algebra `L` over an algebraically closed field `F`, the semisimple and
nilpotent parts in `End L` of any `δ : LieDerivation F L L` are Lie derivations. -/
theorem lemma_4_2B_lie {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (δ : LieDerivation F L L) :
    (∃ σ : LieDerivation F L L, (σ : Module.End F L) = jordanSemisimplePart (F := F) (δ : Module.End F L)) ∧
    (∃ ν : LieDerivation F L L, (ν : Module.End F L) = jordanNilpotentPart (F := F) (δ : Module.End F L)) := by
  obtain ⟨N, S, hN_adj, hS_adj, hN_nil, hS_ss, hD⟩ :=
    LieDerivation.exists_isNilpotent_isSemisimple_of_iSup_maxGenEigenspace_eq_top δ
      (Module.End.iSup_maxGenEigenspace_eq_top (δ : Module.End F L))
  have hcomm : Commute (S : Module.End F L) (N : Module.End F L) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hN_adj
      (Algebra.commute_of_mem_adjoin_self hS_adj).symm
  have hDeq : (δ : Module.End F L) = (S : Module.End F L) + (N : Module.End F L) := by
    have h := congrArg (fun d : LieDerivation F L L => (d : Module.End F L)) hD
    simpa [add_comm] using h
  obtain ⟨hSeq, hNeq⟩ := jordanParts_unique (F := F) hDeq hS_ss hN_nil hcomm
  exact ⟨⟨S, hSeq⟩, ⟨N, hNeq⟩⟩

end Sec4_2

/-! ## §4.3 Cartan's Criterion (pp. 19–20) -/

section Sec4_3

variable {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]

/-- **Humphreys §4.3 identity `(*)` (p. 19):** For endomorphisms `x, y, z` of a finite-dimensional
vector space `V`, `Tr([x, y] z) = Tr(x [y, z])`. -/
theorem trace_lie_mul_eq {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (x y z : Module.End K V) :
    LinearMap.trace K V (⁅x, y⁆ * z) = LinearMap.trace K V (x * ⁅y, z⁆) := by
  have h1 : ⁅x, y⁆ * z = x * (y * z) - y * (x * z) := by
    change (x * y - y * x) * z = _
    rw [sub_mul, mul_assoc, mul_assoc]
  have h2 : x * ⁅y, z⁆ = x * (y * z) - (x * z) * y := by
    change x * (y * z - z * y) = _
    rw [mul_sub, mul_assoc]
  rw [h1, h2, map_sub, map_sub, LinearMap.trace_mul_comm K y (x * z)]

/-- **Lemma 4.3** (Humphreys p. 19): Let `A ⊂ B` be two subspaces of `gl(V)`, `dim V < ∞`.
Set `M = {x ∈ gl(V) | [x, B] ⊂ A}`. Suppose `x ∈ M` satisfies `Tr(xy) = 0` for all `y ∈ M`.
Then `x` is nilpotent. -/
theorem lemma_4_3 {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {A B : Submodule F (Module.End F V)} (hAB : A ≤ B)
    (M : Submodule F (Module.End F V))
    (hM : ∀ z : Module.End F V, z ∈ M ↔ ∀ b ∈ B, ⁅z, b⁆ ∈ A)
    {x : Module.End F V} (hxM : x ∈ M)
    (htr : ∀ y ∈ M, LinearMap.trace F V (x * y) = 0) :
    IsNilpotent x := by
  classical
  set s := jordanSemisimplePart (F := F) x
  set n := jordanNilpotentPart (F := F) x
  obtain ⟨hxeq, hss, hnil, hcomm⟩ := jordanParts_spec (F := F) x
  suffices hs0 : s = 0 by
    change IsNilpotent x
    rw [hxeq]
    change IsNilpotent (s + n)
    rw [hs0, zero_add]; exact hnil
  obtain ⟨v, μ, hsv⟩ := (isSemisimple_iff_diagonalizable s).mp hss
  let E : Submodule ℚ F := Submodule.span ℚ (Set.range μ)
  have hμ : ∀ i, μ i ∈ E := fun i => Submodule.subset_span (Set.mem_range_self i)
  suffices hdual : ∀ f : Module.Dual ℚ E, ∀ i, f ⟨μ i, hμ i⟩ = 0 by
    apply v.ext
    intro i
    rw [hsv i, LinearMap.zero_apply]
    suffices hμ0 : μ i = 0 by rw [hμ0, zero_smul]
    have hsub : Subsingleton E := by
      rw [← Module.subsingleton_dual_iff ℚ]
      refine ⟨fun f g => ?_⟩
      ext e
      have h0 : (f - g) e = 0 := by
        have hfg : ∀ j, (f - g) ⟨μ j, hμ j⟩ = 0 := fun j => hdual (f - g) j
        have hspan : (f - g : E →ₗ[ℚ] ℚ) = 0 := by
          rw [Submodule.linearMap_eq_zero_iff_of_eq_span (f - g) rfl]
          rintro ⟨-, ⟨j, rfl⟩⟩
          exact hfg j
        simpa using LinearMap.congr_fun hspan e
      exact sub_eq_zero.mp h0
    have he0 : (⟨μ i, hμ i⟩ : E) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val he0
  intro f
  let fμ : Fin (Module.finrank F V) → F := fun i => (f ⟨μ i, hμ i⟩ : F)
  let y : Module.End F V := (Matrix.diagonal fμ).toLin v v
  have hyv : ∀ i, y (v i) = fμ i • v i := fun i =>
    Module.End.mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal fμ i v).1
  -- Show `ad y` is a zero-constant-term polynomial in `ad s`
  have hr_exists : ∃ r : Polynomial F, r.coeff 0 = 0 ∧
      Polynomial.aeval (LieAlgebra.ad F (Module.End F V) s) r =
        LieAlgebra.ad F (Module.End F V) y := by
    have hfn : ∀ (ij kl : Fin (Module.finrank F V) × Fin (Module.finrank F V)),
        μ ij.1 - μ ij.2 = μ kl.1 - μ kl.2 → fμ ij.1 - fμ ij.2 = fμ kl.1 - fμ kl.2 := by
      rintro ⟨i, j⟩ ⟨k, l⟩ hij
      have heq : (⟨μ i, hμ i⟩ - ⟨μ j, hμ j⟩ : E) = ⟨μ k, hμ k⟩ - ⟨μ l, hμ l⟩ := Subtype.ext hij
      have hfeq := congrArg (fun e : E => (f e : F)) heq
      simpa [fμ, map_sub] using hfeq
    -- Also enforce `r.eval 0 = 0` by passing `0` via `Option`
    let gVal : Option (Fin (Module.finrank F V) × Fin (Module.finrank F V)) → F :=
      Option.elim' 0 (fun ij => μ ij.1 - μ ij.2)
    let tVal : Option (Fin (Module.finrank F V) × Fin (Module.finrank F V)) → F :=
      Option.elim' 0 (fun ij => fμ ij.1 - fμ ij.2)
    have hcompat : ∀ a b, gVal a = gVal b → tVal a = tVal b := by
      rintro (⟨⟩ | ⟨i, j⟩) (⟨⟩ | ⟨k, l⟩) h
      · rfl
      · simp only [gVal, tVal, Option.elim'_none, Option.elim'_some] at h ⊢
        have hkl : μ k = μ l := sub_eq_zero.mp h.symm
        have heq : (⟨μ k, hμ k⟩ : E) = ⟨μ l, hμ l⟩ := Subtype.ext hkl
        simp [fμ, heq]
      · simp only [gVal, tVal, Option.elim'_none, Option.elim'_some] at h ⊢
        have hij : μ i = μ j := sub_eq_zero.mp h
        have heq : (⟨μ i, hμ i⟩ : E) = ⟨μ j, hμ j⟩ := Subtype.ext hij
        simp [fμ, heq]
      · exact hfn ⟨i, j⟩ ⟨k, l⟩ h
    obtain ⟨r, hr⟩ := (Polynomial.exists_eval_eq_iff gVal tVal).mpr hcompat
    have hr0 : r.coeff 0 = 0 := by
      have h0 : r.eval 0 = 0 := by simpa [gVal, tVal] using hr none
      rwa [Polynomial.coeff_zero_eq_eval_zero]
    refine ⟨r, hr0, v.end.ext fun ⟨i, j⟩ => ?_⟩
    have h1 : ⁅s, v.end (i, j)⁆ = (μ i - μ j) • v.end (i, j) := by
      change s * v.end (i, j) - v.end (i, j) * s = _
      simpa [Ring.lie_def] using v.lie_end_of_apply_eq_smul μ s hsv i j
    have h2 : ⁅y, v.end (i, j)⁆ = (fμ i - fμ j) • v.end (i, j) := by
      change y * v.end (i, j) - v.end (i, j) * y = _
      simpa [Ring.lie_def] using v.lie_end_of_apply_eq_smul fμ y hyv i j
    have h1' : (LieAlgebra.ad F (Module.End F V) s) (v.end (i, j)) =
        (μ i - μ j) • v.end (i, j) := h1
    have hrij : r.eval (μ i - μ j) = fμ i - fμ j := by
      simpa [gVal, tVal] using hr (some (i, j))
    rw [LieAlgebra.ad_apply, aeval_apply_of_mem_apply_eq_smul h1', hrij, h2]
  obtain ⟨r, hr0, hr⟩ := hr_exists
  -- By Lemma 4.2A & Prop 4.2(b), `ad s = aeval (ad x) p` with `p.coeff 0 = 0`
  obtain ⟨⟨p, -, hp0, -, hp, -⟩, -⟩ :=
    proposition_4_2_b (F := F) (LieAlgebra.ad F (Module.End F V) x)
  have hps : Polynomial.aeval (LieAlgebra.ad F (Module.End F V) x) p =
      LieAlgebra.ad F (Module.End F V) s := by
    rw [hp, ← (lemma_4_2A (F := F) x).1]
  have hcomp0 : (r.comp p).coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
      ← Polynomial.coeff_zero_eq_eval_zero, hp0, ← Polynomial.coeff_zero_eq_eval_zero, hr0]
  have hcomp_eq : Polynomial.aeval (LieAlgebra.ad F (Module.End F V) x) (r.comp p) =
      LieAlgebra.ad F (Module.End F V) y := by
    rw [Polynomial.aeval_comp, hps, hr]
  -- Since `ad x` maps `B` into `A ≤ B` and `(r.comp p).coeff 0 = 0`, `ad y` maps `B` into `A`, so `y ∈ M`!
  have hyM : y ∈ M := by
    rw [hM]
    intro b hb
    change (LieAlgebra.ad F (Module.End F V) y) b ∈ A
    rw [← hcomp_eq]
    exact aeval_mapsTo_of_coeff_zero hAB (fun z hz => (hM x).mp hxM z hz) hcomp0 b hb
  -- `n` and `y` commute (since `y ∈ F[s]` and `Commute n s`)
  have hny : Commute n y := by
    suffices hy_adj : y ∈ Algebra.adjoin F {s} from
      Algebra.commute_of_mem_adjoin_singleton_of_commute hy_adj hcomm.symm
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    obtain ⟨q, hq⟩ : ∃ q : Polynomial F, ∀ i, q.eval (μ i) = fμ i :=
      (Polynomial.exists_eval_eq_iff μ fμ).mpr fun i j hij => by
        have heq : (⟨μ i, hμ i⟩ : E) = ⟨μ j, hμ j⟩ := Subtype.ext hij
        simp [fμ, heq]
    refine ⟨q, v.ext fun i => ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_apply_of_mem_apply_eq_smul (hsv i), hq, hyv]
  -- Compute `0 = Tr(xy) = Tr(sy) + Tr(ny) = ∑ μ i * fμ i`
  have htr_n : LinearMap.trace F V (n * y) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent (hny.isNilpotent_mul_right hnil)).eq_zero
  have htr_s : LinearMap.trace F V (s * y) = ∑ i, μ i * fμ i := by
    rw [LinearMap.trace_eq_matrix_trace F v, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [LinearMap.toMatrix_apply, hyv, hsv, mul_comm]
  have hsum0 : ∑ i, fμ i * μ i = 0 := by
    have h0 := htr y hyM
    rw [hxeq, add_mul, map_add, htr_s, htr_n, add_zero] at h0
    simpa [mul_comm] using h0
  have hsumE : ∑ i, (f ⟨μ i, hμ i⟩) • (⟨μ i, hμ i⟩ : E) = 0 := by
    apply Subtype.ext
    simpa [fμ, Rat.smul_def] using hsum0
  have hsq0 : ∑ i, (f ⟨μ i, hμ i⟩) ^ 2 = 0 := by
    have h := congrArg f hsumE
    rw [map_sum, map_zero] at h
    refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_) |>.symm
    rw [map_smul, smul_eq_mul, sq]
  intro i
  exact eq_zero_of_pow_eq_zero
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsq0 i (Finset.mem_univ i))

/-- **Theorem 4.3 (Cartan's Criterion)** (Humphreys p. 20): Let `L` be a subalgebra of `gl(V)`,
`V` finite dimensional. Suppose `Tr(xy) = 0` for all `x ∈ [LL]`, `y ∈ L`. Then `L` is solvable. -/
theorem theorem_4_3_cartan {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V))
    (htr : ∀ x ∈ derivedSeries F L 1, ∀ y : L,
      LinearMap.trace F V ((x : Module.End F V) * (y : Module.End F V)) = 0) :
    LieAlgebra.IsSolvable L := by
  let A : Submodule F (Module.End F V) := (derivedSeries F L 1).toSubmodule.map L.incl.toLinearMap
  let B : Submodule F (Module.End F V) := L.toSubmodule
  have hAB : A ≤ B := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  let M : Submodule F (Module.End F V) :=
    { carrier := {z | ∀ b ∈ B, ⁅z, b⁆ ∈ A}
      add_mem' := fun hx hy b hb => by rw [add_lie]; exact A.add_mem (hx b hb) (hy b hb)
      zero_mem' := fun b _ => by rw [zero_lie]; exact A.zero_mem
      smul_mem' := fun c x hx b hb => by rw [smul_lie]; exact A.smul_mem c (hx b hb) }
  have hLM : ∀ y : L, (y : Module.End F V) ∈ M := by
    intro y b hb
    let bL : L := ⟨b, hb⟩
    refine ⟨⁅y, bL⁆, ?_, rfl⟩
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top bL)
  -- Show every `x ∈ [LL]` is nilpotent in `End V` via Lemma 4.3
  have hnil_all : ∀ x ∈ derivedSeries F L 1, IsNilpotent (x : Module.End F V) := by
    intro x hx
    have hxM : (x : Module.End F V) ∈ M := hLM x
    refine lemma_4_3 (F := F) hAB M (fun _ => Iff.rfl) hxM fun z hz => ?_
    clear hxM
    -- Show `Tr(x * z) = 0` for `x ∈ [LL]` by induction on `x ∈ [L, L]`
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, -, v, -, rfl⟩
      change LinearMap.trace F V (⁅(u : Module.End F V), (v : Module.End F V)⁆ * z) = 0
      rw [trace_lie_mul_eq, LinearMap.trace_mul_comm]
      have hzv : ⁅(v : Module.End F V), z⁆ ∈ A := by
        rw [← lie_skew]
        exact A.neg_mem (hz v v.2)
      rcases hzv with ⟨w, hw, hweq⟩
      rw [← hweq]
      exact htr w hw u
    | zero => simp
    | add a b _ _ h1 h2 =>
      change LinearMap.trace F V (((a : Module.End F V) + (b : Module.End F V)) * z) = 0
      rw [add_mul, map_add]
      exact add_eq_zero_iff_eq_neg.mpr (by rw [h1, h2, neg_zero])
    | smul c a _ h1 =>
      change LinearMap.trace F V ((c • (a : Module.End F V)) * z) = 0
      rw [smul_mul_assoc, map_smul]
      exact smul_eq_zero_of_right c h1
  -- Hence `[LL]` is nilpotent (by Lemma 3.2 + Engel's Theorem)
  have hnil_der : LieRing.IsNilpotent (derivedSeries F L 1) := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := F)]
    intro ⟨x, hx⟩
    have had_end : IsNilpotent (LieAlgebra.ad F (Module.End F V) (x : Module.End F V)) :=
      LieAlgebra.ad_nilpotent_of_nilpotent (R := F) (hnil_all x hx)
    have had_L : IsNilpotent (LieAlgebra.ad F L x) :=
      LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad L had_end
    exact LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad
      (derivedSeries F L 1 : LieSubalgebra F L) had_L
  -- `[LL]` nilpotent ⟹ `[LL]` solvable ⟹ `L` solvable!
  have : LieAlgebra.IsSolvable (derivedSeries F L 1) := inferInstance
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable F (derivedSeries F L 1)
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  refine LieAlgebra.IsSolvable.mk (R := F) (k := k + 1) ?_
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_add]
  simpa [LieAlgebra.derivedSeries_def, Nat.add_comm] using hk

omit [IsAlgClosed F] in
/-- **Corollary 4.3** (Humphreys p. 20): Let `L` be a finite-dimensional Lie algebra such that
`Tr(ad x ad y) = 0` for all `x ∈ [LL]`, `y ∈ L`. Then `L` is solvable. -/
theorem corollary_4_3 {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (htr : ∀ x ∈ derivedSeries F L 1, ∀ y : L,
      LinearMap.trace F L (LieAlgebra.ad F L x * LieAlgebra.ad F L y) = 0) :
    LieAlgebra.IsSolvable L := by
  refine LieAlgebra.isSolvable_of_killingForm_apply_lie_eq_zero (R := F) fun y x hx => ?_
  rw [LieModule.traceForm_comm, killingForm_apply_apply]
  exact htr x hx y

end Sec4_3

/-! ## §4 Exercises (pp. 20–21) -/

section Sec4_Exercises

/-- **Exercise 4.1 (Coordinate-free `sl(V)`)** (Humphreys p. 20): Let `L = sl(V)` (`dim V < ∞`,
`char F = 0`, `F` algebraically closed). Using Lie's Theorem, `Rad L = Z(L)` and `L` is
semisimple (`HasTrivialRadical F L`). -/
noncomputable def slEnd (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    LieSubalgebra F (Module.End F V) where
  toSubmodule := LinearMap.ker (LinearMap.trace F V)
  lie_mem' {x y} _ _ := by
    show LinearMap.trace F V ⁅x, y⁆ = 0
    rw [LieRing.of_associative_ring_bracket, map_sub,
      LinearMap.trace_mul_comm, sub_self]

theorem exercise_4_1_slEnd {F V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    LieAlgebra.radical F (slEnd F V) = LieAlgebra.center F (slEnd F V) ∧
      LieAlgebra.HasTrivialRadical F (slEnd F V) := by
  by_cases hdim : Module.finrank F V ≤ 1
  · -- If `dim V ≤ 1`, then `sl(V) = 0`
    have hsub : Subsingleton (slEnd F V) := by
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext ?_⟩
      interval_cases h : Module.finrank F V
      · have : Subsingleton V := Module.finrank_zero_iff.mp h
        exact Subsingleton.elim x y
      · let b := Module.finBasisOfFinrankEq F V h
        have htr0 : ∀ z : Module.End F V, LinearMap.trace F V z = 0 → z = 0 := by
          intro z hz
          rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace, Fin.sum_univ_one,
            Matrix.diag_apply, LinearMap.toMatrix_apply] at hz
          apply b.ext
          intro i
          fin_cases i
          have hsum := (b.sum_repr (z (b 0))).symm
          rw [Fin.sum_univ_one] at hsum
          simp [hz] at hsum
          exact hsum
        exact (htr0 x hx).trans (htr0 y hy).symm
    exact ⟨Subsingleton.elim _ _, ⟨Subsingleton.elim _ _⟩⟩
  · -- `dim V ≥ 2`: use Lie's Theorem (`weightSpaceOfIsLieTower`) on `Rad(sl(V))`
    have hdim2 : 2 ≤ Module.finrank F V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
    let R : LieIdeal F (slEnd F V) := LieAlgebra.radical F (slEnd F V)
    obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable F R V
    -- By step (3) of Lie's Theorem, the weight space `W` of `R` is `sl(V)`-invariant!
    let W : LieSubmodule F (slEnd F V) V := LieModule.weightSpaceOfIsLieTower F V χ
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      obtain ⟨w, hw0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
      have hw : (w : V) ∈ W := w.2
      rw [hbot, LieSubmodule.mem_bot] at hw
      exact hw0 (Subtype.ext hw)
    -- `sl(V)` acts irreducibly on `V` (since `dim V ≥ 2`), so `W = ⊤`!
    have hW_top : W = ⊤ := by
      let b := Module.finBasis F V
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun h => hW_ne (LieSubmodule.toSubmodule_injective h))
      -- Pick index `i₀` with `b.repr w i₀ ≠ 0`
      have hex : ∃ i₀ : Fin (Module.finrank F V), b.repr w i₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw0
        rw [← b.sum_repr w]
        exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_smul]
      obtain ⟨i₀, hi₀⟩ := hex
      -- For every `j ≠ i₀`, the matrix unit `e_{j, i₀}` lies in `sl(V)` and maps `w` to `(b.repr w i₀) • b j`
      have hbj : ∀ j : Fin (Module.finrank F V), j ≠ i₀ → b j ∈ W := by
        intro j hji
        let E : Module.End F V := (Matrix.single j i₀ (1 : F)).toLin b b
        have hE_tr : LinearMap.trace F V E = 0 := by
          rw [LinearMap.trace_eq_matrix_trace F b, LinearMap.toMatrix_toLin, Matrix.trace]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [Matrix.diag_apply, Matrix.single]
          by_cases h1 : j = k ∧ i₀ = k
          · exact absurd (h1.1.trans h1.2.symm) hji
          · simp [h1]
        have hEw : E w = b.repr w i₀ • b j := by
          have hw_sum := (b.sum_repr w).symm
          conv_lhs => rw [hw_sum]
          rw [map_sum]
          rw [Finset.sum_eq_single i₀]
          · rw [map_smul]
            congr 1
            simp only [E, Matrix.toLin_apply, b.repr_self]
            rw [Finset.sum_eq_single j]
            · simp [Matrix.mulVec, dotProduct, Matrix.single]
            · intro k _ hkj
              suffices (Matrix.single j i₀ (1 : F) *ᵥ ⇑(Finsupp.single i₀ (1 : F))) k = 0 by
                rw [this, zero_smul]
              simp [Matrix.mulVec, dotProduct, Finsupp.single_apply, Ne.symm hkj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro k _ hki
            rw [map_smul]
            suffices E (b k) = 0 by rw [this, smul_zero]
            simp only [E, Matrix.toLin_apply, b.repr_self]
            refine Finset.sum_eq_zero fun l _ => ?_
            suffices (Matrix.single j i₀ (1 : F) *ᵥ ⇑(Finsupp.single k (1 : F))) l = 0 by
              rw [this, zero_smul]
            simp [Matrix.mulVec, dotProduct, Matrix.single_apply, Finsupp.single_apply, Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        have hEw_mem : E w ∈ W := W.lie_mem (x := ⟨E, hE_tr⟩) hwW
        rw [hEw] at hEw_mem
        simpa [inv_smul_smul₀ hi₀] using W.smul_mem (b.repr w i₀)⁻¹ hEw_mem
      -- Pick any `j₀ ≠ i₀` (exists since `dim V ≥ 2`), then `e_{i₀, j₀} (b j₀) = b i₀ ∈ W`!
      have hj₀_ex : ∃ j₀ : Fin (Module.finrank F V), j₀ ≠ i₀ := by
        by_cases h0 : i₀.val = 0
        · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
          have hv : (1 : ℕ) = i₀.val := congrArg Fin.val h
          omega
        · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
          have hv : (0 : ℕ) = i₀.val := congrArg Fin.val h
          omega
      obtain ⟨j₀, hj₀⟩ := hj₀_ex
      have hbi₀ : b i₀ ∈ W := by
        let E : Module.End F V := (Matrix.single i₀ j₀ (1 : F)).toLin b b
        have hE_tr : LinearMap.trace F V E = 0 := by
          rw [LinearMap.trace_eq_matrix_trace F b, LinearMap.toMatrix_toLin, Matrix.trace]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp only [Matrix.diag_apply, Matrix.single]
          by_cases h1 : i₀ = k ∧ j₀ = k
          · exact absurd (h1.2.trans h1.1.symm) hj₀
          · simp [h1]
        have hEj : E (b j₀) = b i₀ := by
          simp only [E, Matrix.toLin_apply, b.repr_self]
          rw [Finset.sum_eq_single i₀]
          · simp [Matrix.mulVec, dotProduct, Matrix.single]
          · intro k _ hki
            suffices (Matrix.single i₀ j₀ (1 : F) *ᵥ ⇑(Finsupp.single j₀ (1 : F))) k = 0 by
              rw [this, zero_smul]
            simp [Matrix.mulVec, dotProduct, Matrix.single, Ne.symm hki]
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        have hmem := W.lie_mem (x := ⟨E, hE_tr⟩) (hbj j₀ hj₀)
        rwa [show ⁅(⟨E, hE_tr⟩ : slEnd F V), b j₀⁆ = E (b j₀) from rfl, hEj] at hmem
      rw [eq_top_iff]
      intro u _
      rw [← b.sum_repr u]
      refine Submodule.sum_mem W.toSubmodule fun k _ => Submodule.smul_mem W.toSubmodule _ ?_
      by_cases hki : k = i₀
      · rwa [hki]
      · exact hbj k hki
    -- Since `W = ⊤`, every `x ∈ Rad(sl(V))` acts as scalar `χ x • id`, hence has trace `dim V * χ x = 0 ⟹ x = 0`!
    have hR_bot : R = ⊥ := by
      rw [eq_bot_iff]
      intro x hxR
      have hx_scalar : (x : Module.End F V) = χ ⟨x, hxR⟩ • LinearMap.id := by
        ext v
        have hv : v ∈ W := hW_top ▸ trivial
        exact (LieModule.mem_weightSpace χ v).mp hv ⟨x, hxR⟩
      have htr : LinearMap.trace F V (x : Module.End F V) = 0 := x.2
      rw [hx_scalar, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
      have hdim_ne : (Module.finrank F V : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hχ0 : χ ⟨x, hxR⟩ = 0 := (mul_eq_zero.mp htr).resolve_right hdim_ne
      rw [LieSubmodule.mem_bot]
      apply Subtype.ext
      change (x : Module.End F V) = 0
      rw [hx_scalar, hχ0, zero_smul]
    have hZ_le_R : LieAlgebra.center F (slEnd F V) ≤ R :=
      LieAlgebra.center_le_radical F (slEnd F V)
    have hZ_bot : LieAlgebra.center F (slEnd F V) = ⊥ := le_bot_iff.mp (hR_bot ▸ hZ_le_R)
    exact ⟨hR_bot.trans hZ_bot.symm, ⟨hR_bot⟩⟩

/-- **Exercise 4.1 (Matrix form `sl(n, F)`)** (Humphreys p. 20): For `L = sl(n, F)`,
`Rad L = Z(L)` and `L` is semisimple. -/
theorem exercise_4_1 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] (n : ℕ) :
    LieAlgebra.radical F (LieAlgebra.SpecialLinear.sl (Fin n) F) =
      LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin n) F) ∧
    LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin n) F) := by
  let e : LieAlgebra.SpecialLinear.sl (Fin n) F ≃ₗ⁅F⁆ slEnd F (Fin n → F) :=
    { toFun := fun A => ⟨Matrix.toLin' A.1, by
        show LinearMap.trace F (Fin n → F) (Matrix.toLin' A.1) = 0
        rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n))]
        have hmat : LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
            (Matrix.toLin' A.1) = A.1 := by
          ext i j
          simp [Matrix.toLin'_apply,
            Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hmat]; exact A.2⟩
      invFun := fun f => ⟨LinearMap.toMatrix' f.1, by
        have hf : LinearMap.trace F (Fin n → F) f.1 = 0 := f.2
        rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin n))] at hf
        have hmat : LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n)) f.1 =
            LinearMap.toMatrix' f.1 := by
          ext i j; simp [LinearMap.toMatrix'_apply]
        rwa [hmat] at hf⟩
      left_inv := fun A => by ext; simp
      right_inv := fun f => by ext; simp
      map_add' := fun A B => by ext; simp
      map_smul' := fun c A => by ext; simp
      map_lie' := fun {A B} => by
        apply Subtype.ext; apply LinearMap.ext; intro v
        change Matrix.toLin' (A.1 * B.1 - B.1 * A.1) v =
          (Matrix.toLin' A.1 * Matrix.toLin' B.1 - Matrix.toLin' B.1 * Matrix.toLin' A.1) v
        simp [Matrix.toLin'_mul] }
  have ⟨hRZ, htriv⟩ := exercise_4_1_slEnd (F := F) (V := Fin n → F)
  have : LieAlgebra.HasTrivialRadical F (slEnd F (Fin n → F)) := htriv
  have : LieAlgebra.HasTrivialRadical F (LieAlgebra.SpecialLinear.sl (Fin n) F) :=
    LieAlgebra.hasTrivialRadical_of_equiv e.symm
  have hRbot : LieAlgebra.radical F (LieAlgebra.SpecialLinear.sl (Fin n) F) = ⊥ :=
    LieAlgebra.HasTrivialRadical.radical_eq_bot
  have hZbot : LieAlgebra.center F (LieAlgebra.SpecialLinear.sl (Fin n) F) = ⊥ :=
    le_bot_iff.mp (hRbot ▸ LieAlgebra.center_le_radical F _)
  exact ⟨hRbot.trans hZbot.symm, inferInstance⟩

/-- **Exercise 4.2** (Humphreys p. 20): In prime characteristic `p > 0`, Lie's Theorem still goes
through provided `dim V < char F`. -/
private theorem exercise_4_2_aux {F : Type*} [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime]
    [CharP F p] :
    ∀ (m : ℕ) {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V],
      Module.finrank F V < p →
      ∀ (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.IsSolvable L],
        Module.finrank F L = m →
        ∃ (v : V), v ≠ 0 ∧ ∃ (lam : L →ₗ[F] F), ∀ x : L, (x : Module.End F V) v = lam x • v := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ hnt hVp L hsol hLdim
    classical
    by_cases hm0 : m = 0
    · have : Subsingleton L := Module.finrank_zero_iff.mp (hLdim.trans hm0)
      obtain ⟨v, hv0⟩ := exists_ne (0 : V)
      refine ⟨v, hv0, 0, fun x => ?_⟩
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0; simp
    · -- Step (1): Locate an ideal `K` of codimension 1 in `L`
      have hntL : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
      have hder_lt : derivedSeries F L 1 < ⊤ :=
        LieAlgebra.derivedSeries_lt_top_of_solvable F L
      obtain htop | ⟨Ksub, hKcoat, hder_le⟩ :=
        eq_top_or_exists_le_coatom (derivedSeries F L 1).toSubmodule
      · exact absurd (LieSubmodule.toSubmodule_injective htop) hder_lt.ne
      let K : LieIdeal F L :=
        { Ksub with
          lie_mem := fun {x y} _ =>
            hder_le (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)) }
      let Ksubalg : LieSubalgebra F (Module.End F V) := K.toLieSubalgebra.map L.incl
      let hKiso : K ≃ₗ⁅F⁆ Ksubalg :=
        K.toLieSubalgebra.equivMapOfInjective L.incl Subtype.val_injective
      have : LieAlgebra.IsSolvable Ksubalg :=
        (LieAlgebra.solvable_iff_equiv_solvable hKiso).mp inferInstance
      have hKlt : Module.finrank F Ksubalg < m := by
        rw [← hKiso.toLinearEquiv.finrank_eq, ← hLdim, ← finrank_top F L]
        exact Submodule.finrank_lt_finrank_of_lt hKcoat.lt_top
      -- Step (2): By induction, `K` has a common eigenvector `v ≠ 0` with weight `lam0 : K →ₗ[F] F`
      obtain ⟨v, hv0, lam0', hvK'⟩ := ih (Module.finrank F Ksubalg) hKlt hVp Ksubalg rfl
      let lam0 : K →ₗ[F] F := lam0'.comp hKiso.toLinearEquiv.toLinearMap
      have hvK : ∀ y : K, ((y : L) : Module.End F V) v = lam0 y • v := fun y => by
        exact hvK' (hKiso y)
      -- Step (3): Show `W = {w ∈ V | ∀ y ∈ K, y.w = lam0 y • w}` is `L`-invariant!
      let W : Submodule F V :=
        { carrier := {w | ∀ y : K, ((y : L) : Module.End F V) w = lam0 y • w}
          add_mem' := fun hw1 hw2 y => by rw [map_add, hw1 y, hw2 y, smul_add]
          zero_mem' := fun y => by simp
          smul_mem' := fun c w hw y => by rw [map_smul, hw y, smul_comm] }
      have hvW : v ∈ W := hvK
      have hW_inv : ∀ x : L, ∀ w ∈ W, (x : Module.End F V) w ∈ W := by
        intro x w hw
        by_cases hw0 : w = 0
        · rw [hw0, map_zero]; exact W.zero_mem
        intro y
        -- Need to prove `lam0 [x, y] = 0`!
        suffices hlam_xy : lam0 ⟨⁅x, (y : L)⁆, K.lie_mem y.2⟩ = 0 by
          have hbr : ((y : L) : Module.End F V) ((x : Module.End F V) w) =
              (x : Module.End F V) (((y : L) : Module.End F V) w) -
                (⁅x, (y : L)⁆ : Module.End F V) w := by
            change (y : L).1 (x.1 w) = x.1 ((y : L).1 w) - (x.1 ((y : L).1 w) - (y : L).1 (x.1 w))
            abel
          have hxy_w : (⁅x, (y : L)⁆ : Module.End F V) w = 0 := by
            simpa [hlam_xy] using hw ⟨⁅x, (y : L)⁆, K.lie_mem y.2⟩
          rw [hbr, hw y, map_smul, hxy_w, sub_zero]
        -- Build the Krylov chain `W_i = span {w, x w, …, x^(i-1) w}`!
        let f : Module.End F V := (x : Module.End F V)
        let Wk : ℕ → Submodule F V := fun k =>
          Submodule.span F ((Finset.range k).image (fun j => (f ^ j) w))
        have hWk_mono : ∀ i j, i ≤ j → Wk i ≤ Wk j := fun i j hij =>
          Submodule.span_mono (Finset.image_subset_image (Finset.range_mono hij))
        have hWk_mem : ∀ j k, j < k → (f ^ j) w ∈ Wk k := fun j k hjk =>
          Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjk))
        -- Find smallest `n ≥ 1` such that `(f ^ n) w ∈ Wk n`
        have hex_dep : ∃ k : ℕ, 1 ≤ k ∧ (f ^ k) w ∈ Wk k := by
          by_contra hno
          push Not at hno
          -- Then `fun j : Fin (finrank F V + 1) => (f ^ j.1) w` is linearly independent, impossible!
          have hli : LinearIndependent F (fun j : Fin (Module.finrank F V + 1) => (f ^ j.1) w) := by
            rw [Fintype.linearIndependent_iff]
            intro g hg
            by_contra hg_ne
            push Not at hg_ne
            -- Take largest index `k` with `g k ≠ 0`
            let S := Finset.univ.filter (fun j : Fin (Module.finrank F V + 1) => g j ≠ 0)
            have hSne : S.Nonempty := by
              obtain ⟨j, hj⟩ := hg_ne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
            let k := S.max' hSne
            have hkS : k ∈ S := Finset.max'_mem S hSne
            have hgk : g k ≠ 0 := (Finset.mem_filter.mp hkS).2
            have hsum_split : g k • (f ^ k.1) w +
                ∑ j ∈ Finset.univ.erase k, g j • (f ^ j.1) w = 0 := by
              rw [Finset.add_sum_erase Finset.univ (fun j : Fin (Module.finrank F V + 1) => g j • (f ^ j.1) w) (Finset.mem_univ k)]
              exact hg
            have hfk_eq : (f ^ k.1) w =
                ∑ j ∈ Finset.univ.erase k, (-(g k)⁻¹ * g j) • (f ^ j.1) w := by
              have h1 := eq_neg_of_add_eq_zero_left hsum_split
              have h2 := congrArg ((g k)⁻¹ • ·) h1
              simp only [inv_smul_smul₀ hgk, smul_neg, Finset.smul_sum, smul_smul,
                ← Finset.sum_neg_distrib] at h2
              simpa only [neg_mul, neg_smul] using h2
            by_cases hk0 : k.1 = 0
            · have htail : ∑ j ∈ Finset.univ.erase k, (-(g k)⁻¹ * g j) • (f ^ j.1) w = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                have hgj : g j = 0 := by
                  by_contra hne
                  have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                  have hne_k : j ≠ k := (Finset.mem_erase.mp hj).1
                  exact hne_k (Fin.ext (by omega))
                simp [hgj]
              rw [hk0, pow_zero, one_apply_eq_self, htail] at hfk_eq
              exact hw0 hfk_eq
            · have hfk_mem : (f ^ k.1) w ∈ Wk k.1 := by
                rw [hfk_eq]
                refine Submodule.sum_mem (Wk k.1) fun j hj => ?_
                by_cases hgj : g j = 0
                · simp [hgj]
                · have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj⟩)
                  have hne_k : j ≠ k := (Finset.mem_erase.mp hj).1
                  have hlt : j.1 < k.1 := lt_of_le_of_ne hle (fun h => hne_k (Fin.ext h))
                  exact Submodule.smul_mem _ _ (hWk_mem j.1 k.1 hlt)
              exact hno k.1 (Nat.pos_of_ne_zero hk0) hfk_mem
          have hcard := hli.fintype_card_le_finrank
          simp at hcard
        classical
        let n := Nat.find hex_dep
        have hn_spec : 1 ≤ n ∧ (f ^ n) w ∈ Wk n := Nat.find_spec hex_dep
        have hn_pos : 0 < n := hn_spec.1
        have hn_min : ∀ k < n, 1 ≤ k → (f ^ k) w ∉ Wk k := fun k hkn hk1 =>
          fun hmem => Nat.find_min hex_dep hkn ⟨hk1, hmem⟩
        -- The vectors `w, f w, …, f^(n-1) w` form a basis `bW` of `Wn = Wk n`!
        let Wn := Wk n
        have hli_n : LinearIndependent F (fun j : Fin n => (⟨(f ^ j.1) w, hWk_mem j.1 n j.2⟩ : Wn)) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          by_contra hg_ne
          push Not at hg_ne
          let S := Finset.univ.filter (fun j : Fin n => g j ≠ 0)
          have hSne : S.Nonempty := by
            obtain ⟨j, hj⟩ := hg_ne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
          let k := S.max' hSne
          have hgk : g k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
          have hgV : ∑ j : Fin n, g j • (f ^ j.1) w = 0 := by
            have := congrArg Subtype.val hg
            simpa using this
          have hsum_split : g k • (f ^ k.1) w +
              ∑ j ∈ Finset.univ.erase k, g j • (f ^ j.1) w = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun j : Fin n => g j • (f ^ j.1) w) (Finset.mem_univ k)]
            exact hgV
          have hfk_eq : (f ^ k.1) w =
              ∑ j ∈ Finset.univ.erase k, (-(g k)⁻¹ * g j) • (f ^ j.1) w := by
            have h1 := eq_neg_of_add_eq_zero_left hsum_split
            have h2 := congrArg ((g k)⁻¹ • ·) h1
            simp only [inv_smul_smul₀ hgk, smul_neg, Finset.smul_sum, smul_smul,
              ← Finset.sum_neg_distrib] at h2
            simpa only [neg_mul, neg_smul] using h2
          by_cases hk0 : k.1 = 0
          · have htail : ∑ j ∈ Finset.univ.erase k, (-(g k)⁻¹ * g j) • (f ^ j.1) w = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hgj : g j = 0 := by
                by_contra hne
                have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                have hne_k : j ≠ k := (Finset.mem_erase.mp hj).1
                exact hne_k (Fin.ext (by omega))
              simp [hgj]
            rw [hk0, pow_zero, one_apply_eq_self, htail] at hfk_eq
            exact hw0 hfk_eq
          · have hfk_mem : (f ^ k.1) w ∈ Wk k.1 := by
              rw [hfk_eq]
              refine Submodule.sum_mem (Wk k.1) fun j hj => ?_
              by_cases hgj : g j = 0
              · simp [hgj]
              · have hle := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgj⟩)
                have hne_k : j ≠ k := (Finset.mem_erase.mp hj).1
                have hlt : j.1 < k.1 := lt_of_le_of_ne hle (fun h => hne_k (Fin.ext h))
                exact Submodule.smul_mem _ _ (hWk_mem j.1 k.1 hlt)
            exact hn_min k.1 k.2 (Nat.pos_of_ne_zero hk0) hfk_mem
        have hspan_n : ⊤ ≤ Submodule.span F
            (Set.range (fun j : Fin n => (⟨(f ^ j.1) w, hWk_mem j.1 n j.2⟩ : Wn))) := by
          rintro ⟨u, hu⟩ _
          have hset : ((Finset.range n).image (fun j => (f ^ j) w) : Set V) =
              Set.range (fun j : Fin n => (f ^ j.1) w) := by
            ext z; simp [Fin.exists_iff]
          have hmap : Submodule.span F (Set.range (fun j : Fin n => (f ^ j.1) w)) =
              (Submodule.span F (Set.range (fun j : Fin n => (⟨(f ^ j.1) w, hWk_mem j.1 n j.2⟩ : Wn)))).map
                Wn.subtype := by
            rw [Submodule.map_span, ← Set.range_comp]; rfl
          have hu' : u ∈ Submodule.span F (Set.range (fun j : Fin n => (f ^ j.1) w)) := by
            change u ∈ Submodule.span F ((Finset.range n).image (fun j => (f ^ j) w)) at hu
            rwa [hset] at hu
          rw [hmap, Submodule.mem_map] at hu'
          obtain ⟨t, ht, hteq⟩ := hu'
          have htu : t = ⟨u, hu⟩ := Subtype.ext hteq
          rwa [← htu]
        let bW : Module.Basis (Fin n) F Wn := Module.Basis.mk hli_n hspan_n
        have hWn_dim : Module.finrank F Wn = n := by
          rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
        have hn_lt_p : n < p := by
          have hle : Module.finrank F Wn ≤ Module.finrank F V := Submodule.finrank_le Wn
          omega
        -- `f` stabilizes `Wn`
        have hf_inv : ∀ u ∈ Wn, f u ∈ Wn := by
          intro u hu
          induction hu using Submodule.span_induction with
          | mem z hz =>
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
            have hjn : j < n := Finset.mem_range.mp hj
            rw [← mul_apply_eq_comp, ← pow_succ']
            by_cases hjs : j + 1 < n
            · exact hWk_mem (j + 1) n hjs
            · have hjeq : j + 1 = n := by omega
              rw [hjeq]; exact hn_spec.2
          | zero => simp
          | add _ _ _ _ h1 h2 => rw [map_add]; exact Wn.add_mem h1 h2
          | smul c _ _ h1 => rw [map_smul]; exact Wn.smul_mem c h1
        -- Key congruence `(*)`: for all `i : ℕ` and all `z : K`, `z (f^i w) - lam0 z • (f^i w) ∈ Wk i`
        have hcong : ∀ i : ℕ, ∀ z : K,
            ((z : L) : Module.End F V) ((f ^ i) w) - lam0 z • (f ^ i) w ∈ Wk i := by
          intro i
          induction i with
          | zero =>
            intro z
            simp only [pow_zero, one_apply_eq_self, hw z, sub_self]
            exact (Wk 0).zero_mem
          | succ i ihi =>
            intro z
            have hbr : ((z : L) : Module.End F V) (f ((f ^ i) w)) =
                f (((z : L) : Module.End F V) ((f ^ i) w)) -
                  ((⟨⁅x, (z : L)⁆, K.lie_mem z.2⟩ : K) : Module.End F V) ((f ^ i) w) := by
              change (z : L).1 (x.1 ((f ^ i) w)) =
                x.1 ((z : L).1 ((f ^ i) w)) - (x.1 ((z : L).1 ((f ^ i) w)) - (z : L).1 (x.1 ((f ^ i) w)))
              abel
            have hf_Wk : ∀ u ∈ Wk i, f u ∈ Wk (i + 1) := by
              intro u hu
              induction hu using Submodule.span_induction with
              | mem u hu =>
                obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
                rw [← mul_apply_eq_comp, ← pow_succ']
                exact hWk_mem (j + 1) (i + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
              | zero => simp
              | add _ _ _ _ h1 h2 => rw [map_add]; exact (Wk (i + 1)).add_mem h1 h2
              | smul c _ _ h1 => rw [map_smul]; exact (Wk (i + 1)).smul_mem c h1
            let xz : K := ⟨⁅x, (z : L)⁆, K.lie_mem z.2⟩
            have h1 : f (((z : L) : Module.End F V) ((f ^ i) w) - lam0 z • (f ^ i) w) ∈ Wk (i + 1) :=
              hf_Wk _ (ihi z)
            have h2 : ((xz : L) : Module.End F V) ((f ^ i) w) - lam0 xz • (f ^ i) w ∈ Wk (i + 1) :=
              hWk_mono i (i + 1) (Nat.le_succ i) (ihi xz)
            have h3 : lam0 xz • (f ^ i) w ∈ Wk (i + 1) :=
              (Wk (i + 1)).smul_mem _ (hWk_mem i (i + 1) (Nat.lt_succ_self i))
            have h4 : ((xz : L) : Module.End F V) ((f ^ i) w) ∈ Wk (i + 1) := by
              simpa using (Wk (i + 1)).add_mem h2 h3
            have hsub_eq : ((z : L) : Module.End F V) ((f ^ (i + 1)) w) - lam0 z • (f ^ (i + 1)) w =
                f (((z : L) : Module.End F V) ((f ^ i) w) - lam0 z • (f ^ i) w) -
                  ((xz : L) : Module.End F V) ((f ^ i) w) := by
              rw [pow_succ', mul_apply_eq_comp, hbr, map_sub, map_smul]; abel
            rw [hsub_eq]
            exact (Wk (i + 1)).sub_mem h1 h4
        -- Every `z : K` stabilizes `Wn` and has `Tr_{Wn}(z) = n * lam0 z`
        have hz_inv : ∀ z : K, ∀ u ∈ Wn, ((z : L) : Module.End F V) u ∈ Wn := by
          intro z u hu
          induction hu using Submodule.span_induction with
          | mem u hu =>
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
            have hjn : j < n := Finset.mem_range.mp hj
            have hc := hWk_mono j n (le_of_lt hjn) (hcong j z)
            have hm := Wn.smul_mem (lam0 z) (hWk_mem j n hjn)
            simpa using Wn.add_mem hc hm
          | zero => simp
          | add _ _ _ _ h1 h2 => rw [map_add]; exact Wn.add_mem h1 h2
          | smul c _ _ h1 => rw [map_smul]; exact Wn.smul_mem c h1
        have htr_z : ∀ z : K, LinearMap.trace F Wn (((z : L) : Module.End F V).restrict (hz_inv z)) =
            (n : F) * lam0 z := by
          intro z
          rw [LinearMap.trace_eq_matrix_trace F bW, Matrix.trace]
          have hdiag : ∀ i : Fin n,
              LinearMap.toMatrix bW bW (((z : L) : Module.End F V).restrict (hz_inv z)) i i = lam0 z := by
            intro i
            rw [LinearMap.toMatrix_apply]
            have hc := hcong i.1 z
            have hsub_in : (((z : L) : Module.End F V).restrict (hz_inv z)) (bW i) - lam0 z • bW i ∈
                Submodule.span F (Set.range (fun j : Fin i.1 => bW ⟨j.1, lt_trans j.2 i.2⟩)) := by
              have hval : ((((z : L) : Module.End F V).restrict (hz_inv z)) (bW i) - lam0 z • bW i : V) =
                  ((z : L) : Module.End F V) ((f ^ i.1) w) - lam0 z • (f ^ i.1) w := by
                simp [bW]
              have hc' : ((((z : L) : Module.End F V).restrict (hz_inv z)) (bW i) - lam0 z • bW i : V) ∈
                  Submodule.span F ((Finset.range i.1).image (fun j => (f ^ j) w)) := hval ▸ hc
              have hset : ((Finset.range i.1).image (fun j => (f ^ j) w) : Set V) =
                  Set.range (fun j : Fin i.1 => (bW ⟨j.1, lt_trans j.2 i.2⟩ : V)) := by
                ext u; simp [bW, Fin.exists_iff]
              rw [hset] at hc'
              have hmap : Submodule.span F (Set.range (fun j : Fin i.1 => (bW ⟨j.1, lt_trans j.2 i.2⟩ : V))) =
                  (Submodule.span F (Set.range (fun j : Fin i.1 => bW ⟨j.1, lt_trans j.2 i.2⟩))).map Wn.subtype := by
                rw [Submodule.map_span, ← Set.range_comp]; rfl
              rw [hmap, Submodule.mem_map] at hc'
              obtain ⟨t, ht, hteq⟩ := hc'
              have hteq' : t = (((z : L) : Module.End F V).restrict (hz_inv z)) (bW i) - lam0 z • bW i :=
                Subtype.ext hteq
              rwa [← hteq']
            have hcoeff0 : bW.repr ((((z : L) : Module.End F V).restrict (hz_inv z)) (bW i) - lam0 z • bW i) i = 0 := by
              suffices ∀ u ∈ Submodule.span F (Set.range (fun j : Fin i.1 => bW ⟨j.1, lt_trans j.2 i.2⟩)),
                  bW.repr u i = 0 from this _ hsub_in
              intro u hu
              induction hu using Submodule.span_induction with
              | mem u hu =>
                obtain ⟨j, rfl⟩ := hu
                rw [bW.repr_self, Finsupp.single_eq_of_ne (fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h).symm)]
              | zero => simp
              | add _ _ _ _ h1 h2 => simp [h1, h2]
              | smul c _ _ h1 => simp [h1]
            simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
              bW.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_zero] at hcoeff0
            exact hcoeff0
          simp [hdiag]
        -- Apply to `z = [x, y]`, whose restriction to `Wn` is `[f|_{Wn}, y|_{Wn}]`, hence has trace `0`!
        let xyK : K := ⟨⁅x, (y : L)⁆, K.lie_mem y.2⟩
        have hres_comm : ((xyK : L) : Module.End F V).restrict (hz_inv xyK) =
            f.restrict hf_inv * ((y : L) : Module.End F V).restrict (hz_inv y) -
              ((y : L) : Module.End F V).restrict (hz_inv y) * f.restrict hf_inv := by
          ext ⟨u, hu⟩; rfl
        have htr0 : LinearMap.trace F Wn (((xyK : L) : Module.End F V).restrict (hz_inv xyK)) = 0 := by
          rw [hres_comm, map_sub, LinearMap.trace_mul_comm, sub_self]
        rw [htr_z xyK] at htr0
        have hn_ne : (n : F) ≠ 0 := by
          intro h0
          rw [CharP.cast_eq_zero_iff F p] at h0
          have := Nat.le_of_dvd hn_pos h0
          omega
        exact (mul_eq_zero.mp htr0).resolve_left hn_ne
      -- Step (4): Pick `z ∈ L \ K` so `L = K + F z`; find an eigenvector `v₀ ∈ W` of `z`
      obtain ⟨z, -, hzK⟩ := IsConcreteLE.exists_of_lt hKcoat.lt_top
      have : Nontrivial W := nontrivial_of_ne ⟨v, hvW⟩ 0 (fun h => hv0 (congrArg Subtype.val h))
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((z : Module.End F V).restrict (hW_inv z))
      obtain ⟨⟨v0, hv0W⟩, hv0eig⟩ := hc.exists_hasEigenvector
      have hv0_ne : v0 ≠ 0 := fun h => hv0eig.2 (Subtype.ext h)
      have hv0_z : (z : Module.End F V) v0 = c • v0 :=
        congrArg Subtype.val hv0eig.apply_eq_smul
      have hcompl : IsCompl K.toSubmodule (F ∙ z) :=
        Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hKcoat hzK
      let π1 : L →ₗ[F] K := K.toSubmodule.projectionOnto (F ∙ z) hcompl
      let π2 : L →ₗ[F] (F ∙ z) := (F ∙ z).projectionOnto K.toSubmodule hcompl.symm
      have hz0 : z ≠ 0 := fun h => hzK (h ▸ K.zero_mem)
      let ez : (F ∙ z) ≃ₗ[F] F := (LinearEquiv.toSpanNonzeroSingleton F L z hz0).symm
      have hez : ∀ u : (F ∙ z), ez u • z = (u : L) := fun u => by
        simp [ez]
      refine ⟨v0, hv0_ne, lam0.comp π1 + c • ez.toLinearMap.comp π2, fun x => ?_⟩
      have hdecomp : (π1 x : L) + (π2 x : L) = x :=
        Submodule.projection_add_projection_eq_self hcompl x
      have hx_eq : (x : Module.End F V) v0 =
          ((π1 x : L) : Module.End F V) v0 + ((π2 x : L) : Module.End F V) v0 := by
        conv_lhs => rw [← hdecomp]
        rfl
      rw [hx_eq, hv0W (π1 x), ← hez (π2 x)]
      change lam0 (π1 x) • v0 + (ez (π2 x) • (z : Module.End F V)) v0 = _
      rw [LinearMap.smul_apply, hv0_z, smul_smul, mul_comm, ← add_smul]
      rfl

theorem exercise_4_2 {F V : Type*} [Field F] [IsAlgClosed F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Nontrivial V]
    (hVp : Module.finrank F V < p) (L : LieSubalgebra F (Module.End F V))
    [LieAlgebra.IsSolvable L] :
    ∃ (v : V), v ≠ 0 ∧ ∃ (lam : L →ₗ[F] F), ∀ x : L, (x : Module.End F V) v = lam x • v :=
  exercise_4_2_aux p (Module.finrank F L) hVp L rfl

/-- **Exercise 4.3** (Humphreys p. 20): Explicit `p × p` matrices `x` (cyclic shift) and
`y = diag(0, 1, …, p - 1)` in prime characteristic `p`: `[x, y] = x`, they span a 2-dimensional
solvable subalgebra of `gl(p, F)`, and they have no common eigenvector in `F^p`. -/
def ex4_3X (F : Type*) [Semiring F] (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) F :=
  Matrix.of fun i j => if j = ⟨(i.1 + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ then 1 else 0

def ex4_3Y (F : Type*) [Semiring F] (p : ℕ) : Matrix (Fin p) (Fin p) F :=
  Matrix.diagonal fun i : Fin p => (i.1 : F)

theorem ex4_3_bracket {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    ⁅ex4_3X F p, ex4_3Y F p⁆ = ex4_3X F p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  ext i j
  change (ex4_3X F p * ex4_3Y F p - ex4_3Y F p * ex4_3X F p) i j = ex4_3X F p i j
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, ex4_3X, ex4_3Y,
    Matrix.of_apply]
  split_ifs with h
  · subst h
    simp only [one_mul, mul_one]
    have hmod : (((i.1 + 1) % p : ℕ) : F) = (i.1 : F) + 1 := by
      have hdiv : i.1 + 1 = p * ((i.1 + 1) / p) + (i.1 + 1) % p := (Nat.div_add_mod _ _).symm
      have hcast := congrArg (Nat.cast (R := F)) hdiv
      push_cast at hcast
      rw [CharP.cast_eq_zero F p, zero_mul, zero_add] at hcast
      exact hcast.symm
    rw [hmod]; ring
  · simp

/-- The 2-dimensional Lie subalgebra `L = span {x, y} ≤ gl(p, F)` of Exercise 4.3. -/
def ex4_3Subalgebra (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    LieSubalgebra F (Matrix (Fin p) (Fin p) F) where
  toSubmodule := Submodule.span F ({ex4_3X F p, ex4_3Y F p} : Set (Matrix (Fin p) (Fin p) F))
  lie_mem' {a b} ha hb := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hbr := ex4_3_bracket (F := F) p
    induction ha using Submodule.span_induction with
    | mem u hu =>
      induction hb using Submodule.span_induction with
      | mem v hv =>
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · rw [lie_self]; exact Submodule.zero_mem _
        · rw [hbr]; exact Submodule.subset_span (Set.mem_insert _ _)
        · rw [← lie_skew, hbr]; exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert _ _))
        · rw [lie_self]; exact Submodule.zero_mem _
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
      | smul c _ _ h1 => rw [lie_smul]; exact Submodule.smul_mem _ c h1
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => rw [smul_lie]; exact Submodule.smul_mem _ c h1

theorem exercise_4_3 {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    ⁅ex4_3X F p, ex4_3Y F p⁆ = ex4_3X F p ∧
    Module.finrank F (ex4_3Subalgebra F p) = 2 ∧
    LieAlgebra.IsSolvable (ex4_3Subalgebra F p) ∧
    ¬ ∃ (v : Fin p → F), v ≠ 0 ∧ (∃ a : F, (ex4_3X F p).mulVec v = a • v) ∧
      (∃ b : F, (ex4_3Y F p).mulVec v = b • v) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hbr := ex4_3_bracket (F := F) p
  -- Linear independence of `x` and `y`
  have hli : LinearIndependent F ![ex4_3X F p, ex4_3Y F p] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h01 := congrFun (congrFun hg ⟨0, by omega⟩) ⟨1, by omega⟩
    have h11 := congrFun (congrFun hg ⟨1, by omega⟩) ⟨1, by omega⟩
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h01 h11
    have hx01 : ex4_3X F p ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp [ex4_3X, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hy01 : ex4_3Y F p ⟨0, by omega⟩ ⟨1, by omega⟩ = 0 := by
      simp [ex4_3Y, Matrix.diagonal]
    have hx11 : ex4_3X F p ⟨1, by omega⟩ ⟨1, by omega⟩ = 0 := by
      simp only [ex4_3X, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      intro h
      have hv : (1 : ℕ) = (1 + 1) % p := congrArg Fin.val h
      by_cases hp_eq : p = 2
      · subst hp_eq; omega
      · rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < p)] at hv; omega
    have hy11 : ex4_3Y F p ⟨1, by omega⟩ ⟨1, by omega⟩ = 1 := by
      simp [ex4_3Y, Matrix.diagonal]
    rw [hx01, hy01, mul_one, mul_zero, add_zero] at h01
    rw [hx11, hy11, mul_zero, mul_one, zero_add] at h11
    intro i; fin_cases i <;> assumption
  have hdim : Module.finrank F (ex4_3Subalgebra F p) = 2 := by
    have hspan : (ex4_3Subalgebra F p).toSubmodule =
        Submodule.span F (Set.range ![ex4_3X F p, ex4_3Y F p]) := by
      change Submodule.span F {ex4_3X F p, ex4_3Y F p} = _
      congr 1; ext z
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
    rw [show Module.finrank F (ex4_3Subalgebra F p) =
      Module.finrank F (ex4_3Subalgebra F p).toSubmodule from rfl, hspan,
      finrank_span_eq_card hli, Fintype.card_fin]
  -- `L` is 2-dimensional, hence solvable (in fact `[L, L] ≤ F · x` is 1-dim abelian)
  have hsol : LieAlgebra.IsSolvable (ex4_3Subalgebra F p) := by
    have hder1 : ∀ u v : ex4_3Subalgebra F p, ∃ c : F, (⁅u, v⁆ : Matrix (Fin p) (Fin p) F) = c • ex4_3X F p := by
      intro ⟨u, hu⟩ ⟨v, hv⟩
      change ∃ c : F, ⁅u, v⁆ = c • ex4_3X F p
      induction hu using Submodule.span_induction with
      | mem a ha =>
        induction hv using Submodule.span_induction with
        | mem b hb =>
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact ⟨0, by rw [lie_self, zero_smul]⟩
          · exact ⟨1, by rw [hbr, one_smul]⟩
          · exact ⟨-1, by rw [← lie_skew, hbr, neg_one_smul]⟩
          · exact ⟨0, by rw [lie_self, zero_smul]⟩
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ h1 h2 =>
          obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
          exact ⟨c1 + c2, by rw [lie_add, hc1, hc2, add_smul]⟩
        | smul r _ _ h1 =>
          obtain ⟨c1, hc1⟩ := h1
          exact ⟨r * c1, by rw [lie_smul, hc1, mul_smul]⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ h1 h2 =>
        obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
        exact ⟨c1 + c2, by rw [add_lie, hc1, hc2, add_smul]⟩
      | smul r _ _ h1 =>
        obtain ⟨c1, hc1⟩ := h1
        exact ⟨r * c1, by rw [smul_lie, hc1, mul_smul]⟩
    refine LieAlgebra.IsSolvable.mk (R := F) (k := 2) ?_
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero, eq_bot_iff]
    intro z hz
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨u, hu, v, hv, rfl⟩
      have hmem : ∀ t ∈ (⁅(⊤ : LieIdeal F (ex4_3Subalgebra F p)), (⊤ : LieIdeal F (ex4_3Subalgebra F p))⁆ :
          LieIdeal F (ex4_3Subalgebra F p)),
          ∃ c : F, (t : Matrix (Fin p) (Fin p) F) = c • ex4_3X F p := by
        intro t ht
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at ht
        induction ht using Submodule.span_induction with
        | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; exact hder1 a b
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ h1 h2 =>
          obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
          exact ⟨c1 + c2, by change (_ : Matrix _ _ _) + _ = _; rw [hc1, hc2, add_smul]⟩
        | smul r _ _ h1 =>
          obtain ⟨c1, hc1⟩ := h1
          exact ⟨r * c1, by change r • (_ : Matrix _ _ _) = _; rw [hc1, mul_smul]⟩
      obtain ⟨c1, hc1⟩ := hmem u hu
      obtain ⟨c2, hc2⟩ := hmem v hv
      rw [LieSubmodule.mem_bot]
      apply Subtype.ext
      change ⁅(u : Matrix (Fin p) (Fin p) F), (v : Matrix (Fin p) (Fin p) F)⁆ = 0
      rw [hc1, hc2, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => exact Submodule.smul_mem _ c h1
  -- No common eigenvector of `x` and `y`!
  have hno_eig : ¬ ∃ (v : Fin p → F), v ≠ 0 ∧ (∃ a : F, (ex4_3X F p).mulVec v = a • v) ∧
      (∃ b : F, (ex4_3Y F p).mulVec v = b • v) := by
    rintro ⟨v, hv0, ⟨a, hxv⟩, ⟨b, hyv⟩⟩
    have hex : ∃ i : Fin p, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨i, hvi⟩ := hex
    have hyi : (i.1 : F) * v i = b * v i := by
      have := congrFun hyv i
      simpa [ex4_3Y, Matrix.mulVec_diagonal] using this
    have hb_eq : b = (i.1 : F) := (mul_right_cancel₀ hvi hyi).symm
    -- For every `j ≠ i`, `(j.1 : F) ≠ (i.1 : F)` in `CharP F p`, so `v j = 0`
    have hvj0 : ∀ j : Fin p, j ≠ i → v j = 0 := by
      intro j hji
      have hyj : (j.1 : F) * v j = (i.1 : F) * v j := by
        have := congrFun hyv j
        simpa [ex4_3Y, Matrix.mulVec_diagonal, hb_eq] using this
      have hdiff : ((j.1 : F) - (i.1 : F)) * v j = 0 := by linear_combination hyj
      have hne : (j.1 : F) - (i.1 : F) ≠ 0 := by
        intro h0
        have heq : (j.1 : F) = (i.1 : F) := sub_eq_zero.mp h0
        have hmod : j.1 % p = i.1 % p := (CharP.cast_eq_iff_mod_eq F p).mp heq
        rw [Nat.mod_eq_of_lt j.2, Nat.mod_eq_of_lt i.2] at hmod
        exact hji (Fin.ext hmod)
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    -- Compute `(x.mulVec v) j = v ⟨(j.1 + 1) % p, _⟩`
    have hxv_at : ∀ j : Fin p, (ex4_3X F p).mulVec v j =
        v ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by
      intro j
      simp only [Matrix.mulVec, dotProduct, ex4_3X, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Take `k` such that `(k + 1) % p = i` (so `k ≠ i` since `p ≥ 2`)
    let k : Fin p := ⟨(i.1 + p - 1) % p, Nat.mod_lt _ hp.pos⟩
    have hk_succ : (⟨(k.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = i := by
      apply Fin.ext
      dsimp [k]
      rw [Nat.mod_add_mod]
      have h1 : i.1 + p - 1 + 1 = i.1 + p := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hki : k ≠ i := by
      intro h
      have hv := congrArg Fin.val hk_succ
      rw [h] at hv
      have h1 : (i.1 + 1) % p = i.1 := hv
      by_cases hi1 : i.1 + 1 < p
      · rw [Nat.mod_eq_of_lt hi1] at h1; omega
      · have hieq : i.1 + 1 = p := by omega
        rw [hieq, Nat.mod_self] at h1; omega
    have hxk := congrFun hxv k
    rw [hxv_at k, hk_succ, Pi.smul_apply, smul_eq_mul, hvj0 k hki, mul_zero] at hxk
    exact hvi hxk
  exact ⟨hbr, hdim, hsol, hno_eig⟩

/-- **Exercise 4.4 (Part 1, `p = 2` via Ex. 3.3)** (Humphreys pp. 20–21): When `char F = 2`,
`sl(2, F)` is solvable yet its derived algebra contains the non-nilpotent endomorphism `h = I_2`. -/
theorem exercise_4_4_charTwo {F : Type*} [Field F] [CharP F 2] :
    LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 2) F) ∧
    ∃ x ∈ derivedSeries F (LieAlgebra.SpecialLinear.sl (Fin 2) F) 1,
      ¬ IsNilpotent (x : Matrix (Fin 2) (Fin 2) F) := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have : LieRing.IsNilpotent (LieAlgebra.SpecialLinear.sl (Fin 2) F) :=
    HumphreysCh1.exercise_3_3 h2
  refine ⟨inferInstance, sl2H F, ?_, ?_⟩
  · have hxy : ⁅sl2X F, sl2Y F⁆ = sl2H F := by
      apply Subtype.ext
      change (sl2X F : Matrix (Fin 2) (Fin 2) F) * (sl2Y F : Matrix (Fin 2) (Fin 2) F) -
        (sl2Y F : Matrix (Fin 2) (Fin 2) F) * (sl2X F : Matrix (Fin 2) (Fin 2) F) =
        (sl2H F : Matrix (Fin 2) (Fin 2) F)
      ext i j; fin_cases i <;> fin_cases j <;> simp [sl2X, sl2Y, sl2H]
    rw [← hxy, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  · rintro ⟨k, hk⟩
    have h1 : (sl2H F : Matrix (Fin 2) (Fin 2) F) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sl2H]
      have hneg1 : (-1 : F) = 1 := by
        have hadd : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
        exact eq_of_sub_eq_zero (by linear_combination -hadd)
      exact hneg1
    rw [h1, one_pow] at hk
    have h00 := congrFun (congrFun hk 0) 0
    simp at h00

/-- **Exercise 4.4 (Part 2, general prime `p`)** (Humphreys p. 21): The semidirect product
`M = L ⋉ F^p` where `L = span{x, y} ≤ gl(p, F)` from Exercise 4.3 acts on the abelian ideal `F^p`. -/
def Ex4_4Lie (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] : Type _ :=
  ex4_3Subalgebra F p × (Fin p → F)

section Ex4_4Instances

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [CharP F p]

instance : AddCommGroup (Ex4_4Lie F p) :=
  inferInstanceAs (AddCommGroup (ex4_3Subalgebra F p × (Fin p → F)))

instance : Module F (Ex4_4Lie F p) :=
  inferInstanceAs (Module F (ex4_3Subalgebra F p × (Fin p → F)))

instance : Bracket (Ex4_4Lie F p) (Ex4_4Lie F p) :=
  ⟨fun u v => (⁅u.1, v.1⁆, u.1.1.mulVec v.2 - v.1.1.mulVec u.2)⟩

instance : LieRing (Ex4_4Lie F p) where
  add_lie u v w := by
    apply Prod.ext
    · exact add_lie u.1 v.1 w.1
    · change (u.1.1 + v.1.1).mulVec w.2 - w.1.1.mulVec (u.2 + v.2) =
        (u.1.1.mulVec w.2 - w.1.1.mulVec u.2) + (v.1.1.mulVec w.2 - w.1.1.mulVec v.2)
      rw [Matrix.add_mulVec, Matrix.mulVec_add]; abel
  lie_add u v w := by
    apply Prod.ext
    · exact lie_add u.1 v.1 w.1
    · change u.1.1.mulVec (v.2 + w.2) - (v.1.1 + w.1.1).mulVec u.2 =
        (u.1.1.mulVec v.2 - v.1.1.mulVec u.2) + (u.1.1.mulVec w.2 - w.1.1.mulVec u.2)
      rw [Matrix.mulVec_add, Matrix.add_mulVec]; abel
  lie_self u := by
    apply Prod.ext
    · exact lie_self u.1
    · change u.1.1.mulVec u.2 - u.1.1.mulVec u.2 = 0; exact sub_self _
  leibniz_lie u v w := by
    apply Prod.ext
    · exact leibniz_lie u.1 v.1 w.1
    · change u.1.1.mulVec (v.1.1.mulVec w.2 - w.1.1.mulVec v.2) -
          (v.1.1 * w.1.1 - w.1.1 * v.1.1).mulVec u.2 =
        ((u.1.1 * v.1.1 - v.1.1 * u.1.1).mulVec w.2 - w.1.1.mulVec (u.1.1.mulVec v.2 - v.1.1.mulVec u.2)) +
        (v.1.1.mulVec (u.1.1.mulVec w.2 - w.1.1.mulVec u.2) - (u.1.1 * w.1.1 - w.1.1 * u.1.1).mulVec v.2)
      simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
      abel

instance : LieAlgebra F (Ex4_4Lie F p) where
  lie_smul c u v := by
    apply Prod.ext
    · exact lie_smul c u.1 v.1
    · change u.1.1.mulVec (c • v.2) - (c • v.1.1).mulVec u.2 =
        c • (u.1.1.mulVec v.2 - v.1.1.mulVec u.2)
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_sub]

end Ex4_4Instances

/-- **Exercise 4.4 (Part 2)** (Humphreys p. 21): For every prime `p`, `M = L ⋉ F^p` is solvable,
its derived algebra `[M, M]` equals `F · (x, 0) + ({0} × F^p)`, and `[M, M]` is NOT nilpotent. -/
theorem exercise_4_4 {F : Type*} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    LieAlgebra.IsSolvable (Ex4_4Lie F p) ∧
    (∀ u : Ex4_4Lie F p, u ∈ derivedSeries F (Ex4_4Lie F p) 1 ↔
      ∃ c : F, u.1.1 = c • ex4_3X F p) ∧
    ¬ LieRing.IsNilpotent (derivedSeries F (Ex4_4Lie F p) 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hbr := ex4_3_bracket (F := F) p
  let xL : ex4_3Subalgebra F p := ⟨ex4_3X F p, Submodule.subset_span (Set.mem_insert _ _)⟩
  let yL : ex4_3Subalgebra F p := ⟨ex4_3Y F p, Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  -- `x^p = 1`, so `x` is invertible (maps `F^p` surjectively onto `F^p`)
  have hxp_mul : ∀ v : Fin p → F, (ex4_3X F p).mulVec v =
      fun j => v ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by
    intro v; funext j
    simp only [Matrix.mulVec, dotProduct, ex4_3X, Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hx_surj : ∀ w : Fin p → F, ∃ v : Fin p → F, (ex4_3X F p).mulVec v = w := by
    intro w
    refine ⟨fun j => w ⟨(j.1 + p - 1) % p, Nat.mod_lt _ hp.pos⟩, ?_⟩
    rw [hxp_mul]
    funext j
    congr 1
    apply Fin.ext
    dsimp
    have hp1 : 1 ≤ p := hp.one_lt.le
    have h1 : (j.1 + 1) % p + p - 1 = (j.1 + 1) % p + (p - 1) := by omega
    rw [h1, Nat.mod_add_mod]
    have h2 : j.1 + 1 + (p - 1) = j.1 + p := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hL_br : ∀ a b : ex4_3Subalgebra F p, ∃ c : F, (⁅a, b⁆ : Matrix (Fin p) (Fin p) F) = c • ex4_3X F p := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    change ∃ c : F, ⁅a, b⁆ = c • ex4_3X F p
    induction ha using Submodule.span_induction with
    | mem u hu =>
      induction hb using Submodule.span_induction with
      | mem v hv =>
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact ⟨0, by rw [lie_self, zero_smul]⟩
        · exact ⟨1, by rw [hbr, one_smul]⟩
        · exact ⟨-1, by rw [← lie_skew, hbr, neg_one_smul]⟩
        · exact ⟨0, by rw [lie_self, zero_smul]⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ h1 h2 =>
        obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
        exact ⟨c1 + c2, by rw [lie_add, hc1, hc2, add_smul]⟩
      | smul r _ _ h1 =>
        obtain ⟨c1, hc1⟩ := h1
        exact ⟨r * c1, by rw [lie_smul, hc1, mul_smul]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h1 h2 =>
      obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
      exact ⟨c1 + c2, by rw [add_lie, hc1, hc2, add_smul]⟩
    | smul r _ _ h1 =>
      obtain ⟨c1, hc1⟩ := h1
      exact ⟨r * c1, by rw [smul_lie, hc1, mul_smul]⟩
  -- Characterize `[M, M]`
  have hder_iff : ∀ u : Ex4_4Lie F p, u ∈ derivedSeries F (Ex4_4Lie F p) 1 ↔
      ∃ c : F, u.1.1 = c • ex4_3X F p := by
    intro u
    constructor
    · intro hu
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
        ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | mem _ h => rcases h with ⟨a, -, b, -, rfl⟩; exact hL_br a.1 b.1
      | zero => exact ⟨0, by change (0 : Matrix _ _ _) = _; simp⟩
      | add _ _ _ _ h1 h2 =>
        obtain ⟨c1, hc1⟩ := h1; obtain ⟨c2, hc2⟩ := h2
        exact ⟨c1 + c2, by change (_ : Matrix _ _ _) + _ = _; rw [hc1, hc2, add_smul]⟩
      | smul r _ _ h1 =>
        obtain ⟨c1, hc1⟩ := h1
        exact ⟨r * c1, by change r • (_ : Matrix _ _ _) = _; rw [hc1, mul_smul]⟩
    · rintro ⟨c, hc⟩
      obtain ⟨v, hv⟩ := hx_surj u.2
      let xM0 : Ex4_4Lie F p := (xL, (0 : Fin p → F))
      let yM0 : Ex4_4Lie F p := (yL, (0 : Fin p → F))
      let vM0 : Ex4_4Lie F p := ((0 : ex4_3Subalgebra F p), v)
      have h1 : xM0 ∈ derivedSeries F (Ex4_4Lie F p) 1 := by
        have hxy : ⁅xM0, yM0⁆ = xM0 := by
          apply Prod.ext
          · apply Subtype.ext; exact hbr
          · change xL.1.mulVec 0 - yL.1.mulVec 0 = 0; simp
        rw [← hxy, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      let zeroV : Ex4_4Lie F p := ((0 : ex4_3Subalgebra F p), u.2)
      have h2 : zeroV ∈ derivedSeries F (Ex4_4Lie F p) 1 := by
        have hxv : ⁅xM0, vM0⁆ = zeroV := by
          apply Prod.ext
          · apply Subtype.ext
            change ⁅ex4_3X F p, (0 : Matrix (Fin p) (Fin p) F)⁆ = 0
            exact lie_zero _
          · change (ex4_3X F p).mulVec v - (0 : Matrix _ _ _).mulVec 0 = u.2
            simp [hv]
        rw [← hxv, derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
      have hu_eq : u = c • xM0 + zeroV := by
        apply Prod.ext
        · apply Subtype.ext
          change u.1.1 = c • ex4_3X F p + 0
          rw [add_zero]; exact hc
        · change u.2 = c • (0 : Fin p → F) + u.2; simp
      rw [hu_eq]
      exact (derivedSeries F (Ex4_4Lie F p) 1).add_mem
        ((derivedSeries F (Ex4_4Lie F p) 1).smul_mem c h1) h2
  -- Show `M` is solvable (derived length ≤ 3: `M^(2) ≤ {0} × F^p`, `M^(3) = 0`)
  have hsol : LieAlgebra.IsSolvable (Ex4_4Lie F p) := by
    have hder2 : ∀ u ∈ derivedSeries F (Ex4_4Lie F p) 2, u.1 = 0 := by
      intro u hu
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
      induction hu using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨a, ha, b, hb, rfl⟩
        obtain ⟨ca, hca⟩ := (hder_iff a).mp ha
        obtain ⟨cb, hcb⟩ := (hder_iff b).mp hb
        apply Subtype.ext
        change ⁅a.1.1, b.1.1⁆ = 0
        rw [hca, hcb, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]
      | zero => rfl
      | add _ _ _ _ h1 h2 => change _ + _ = 0; rw [h1, h2, add_zero]
      | smul r _ _ h1 => change r • _ = 0; rw [h1, smul_zero]
    refine LieAlgebra.IsSolvable.mk (R := F) (k := 3) ?_
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, eq_bot_iff]
    intro u hu
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hu
    induction hu using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨a, ha, b, hb, rfl⟩
      have ha1 := hder2 a ha
      have hb1 := hder2 b hb
      rw [LieSubmodule.mem_bot]
      apply Prod.ext
      · change ⁅a.1, b.1⁆ = 0; rw [ha1, zero_lie]
      · change a.1.1.mulVec b.2 - b.1.1.mulVec a.2 = 0
        rw [ha1, hb1]; simp
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
    | smul c _ _ h1 => exact Submodule.smul_mem _ c h1
  -- Show `[M, M]` is NOT nilpotent (`(ad (x, 0))^k (0, e_0)` is never `0`!)
  have hnot_nil : ¬ LieRing.IsNilpotent (derivedSeries F (Ex4_4Lie F p) 1) := by
    intro hnil
    have : FiniteDimensional F (Ex4_4Lie F p) :=
      inferInstanceAs (FiniteDimensional F (ex4_3Subalgebra F p × (Fin p → F)))
    let xM : derivedSeries F (Ex4_4Lie F p) 1 :=
      ⟨(xL, 0), (hder_iff (xL, 0)).mpr ⟨1, by simp [xL]⟩⟩
    obtain ⟨k, hk⟩ := (LieAlgebra.isNilpotent_iff_forall (R := F)).mp hnil xM
    -- Compute `((ad xM)^m (0, v)).1.2 = fun j => v ⟨(j + m) % p, _⟩`
    let mk0 : (Fin p → F) → derivedSeries F (Ex4_4Lie F p) 1 := fun v =>
      let w : Ex4_4Lie F p := ((0 : ex4_3Subalgebra F p), v)
      ⟨w, (hder_iff w).mpr ⟨0, by change (0 : Matrix (Fin p) (Fin p) F) = 0 • ex4_3X F p; simp⟩⟩
    have hpow : ∀ m : ℕ, ∀ v : Fin p → F,
        (((LieAlgebra.ad F _ xM ^ m) (mk0 v) : derivedSeries F (Ex4_4Lie F p) 1).1.2) =
        fun j : Fin p => v ⟨(j.1 + m) % p, Nat.mod_lt _ hp.pos⟩ := by
      intro m
      induction m with
      | zero =>
        intro v; funext j; simp [mk0, Nat.mod_eq_of_lt j.2]
      | succ m ihm =>
        intro v
        have hstep : ∀ w : derivedSeries F (Ex4_4Lie F p) 1,
            ((LieAlgebra.ad F _ xM w).1.2) =
              fun j : Fin p => w.1.2 ⟨(j.1 + 1) % p, Nat.mod_lt _ hp.pos⟩ := by
          intro w
          change (ex4_3X F p).mulVec w.1.2 - w.1.1.1.mulVec 0 = _
          rw [Matrix.mulVec_zero, sub_zero, hxp_mul]
        rw [pow_succ']
        change ((LieAlgebra.ad F _ xM ((LieAlgebra.ad F _ xM ^ m) (mk0 v))).1.2) = _
        rw [hstep, ihm]
        funext j
        dsimp only
        congr 1; apply Fin.ext; dsimp
        rw [Nat.mod_add_mod, add_assoc, add_comm 1 m, ← add_assoc]
    let e0 : Fin p → F := Pi.single ⟨0, hp.pos⟩ (1 : F)
    have hk0 := congrFun (congrArg (fun u : derivedSeries F (Ex4_4Lie F p) 1 => u.1.2)
      (LinearMap.congr_fun hk (mk0 e0)))
      ⟨(p - k % p) % p, Nat.mod_lt _ hp.pos⟩
    rw [hpow k e0] at hk0
    dsimp only at hk0
    have hidx' : (⟨(((p - k % p) % p) + k) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = ⟨0, hp.pos⟩ := by
      apply Fin.ext; dsimp
      rw [Nat.mod_add_mod]
      have hkm : k % p < p := Nat.mod_lt k hp.pos
      have h1 : (p - k % p + k) % p = (p - k % p + k % p) % p := by
        rw [Nat.add_mod, Nat.add_mod (p - k % p) (k % p), Nat.mod_mod]
      rw [h1, Nat.sub_add_cancel (le_of_lt hkm), Nat.mod_self]
    rw [hidx'] at hk0
    simp only [e0, Pi.single_eq_same] at hk0
    exact one_ne_zero hk0
  exact ⟨hsol, hder_iff, hnot_nil⟩

/-- **Exercise 4.5** (Humphreys p. 21): If `x, y ∈ End V` commute, then `(x + y)_s = x_s + y_s`
and `(x + y)_n = x_n + y_n`. This can fail if `x` and `y` do not commute (witnessed on `F²` in
every characteristic by `e₁₁` and `e₁₂`). -/
theorem exercise_4_5_commute {F V : Type*} [Field F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {x y : Module.End F V} (hxy : Commute x y) :
    jordanSemisimplePart (F := F) (x + y) =
      jordanSemisimplePart (F := F) x + jordanSemisimplePart (F := F) y ∧
    jordanNilpotentPart (F := F) (x + y) =
      jordanNilpotentPart (F := F) x + jordanNilpotentPart (F := F) y := by
  obtain ⟨hx_eq, hx_ss, hx_nil, hx_comm⟩ := jordanParts_spec (F := F) x
  obtain ⟨hy_eq, hy_ss, hy_nil, hy_comm⟩ := jordanParts_spec (F := F) y
  have hxs_y : Commute (jordanSemisimplePart (F := F) x) y :=
    ((proposition_4_2_b (F := F) x).2 y hxy).1
  have hxn_y : Commute (jordanNilpotentPart (F := F) x) y :=
    ((proposition_4_2_b (F := F) x).2 y hxy).2
  have hxs_ys : Commute (jordanSemisimplePart (F := F) x) (jordanSemisimplePart (F := F) y) :=
    ((proposition_4_2_b (F := F) y).2 _ hxs_y.symm).1.symm
  have hxs_yn : Commute (jordanSemisimplePart (F := F) x) (jordanNilpotentPart (F := F) y) :=
    ((proposition_4_2_b (F := F) y).2 _ hxs_y.symm).2.symm
  have hxn_ys : Commute (jordanNilpotentPart (F := F) x) (jordanSemisimplePart (F := F) y) :=
    ((proposition_4_2_b (F := F) y).2 _ hxn_y.symm).1.symm
  have hxn_yn : Commute (jordanNilpotentPart (F := F) x) (jordanNilpotentPart (F := F) y) :=
    ((proposition_4_2_b (F := F) y).2 _ hxn_y.symm).2.symm
  have hsum_ss : (jordanSemisimplePart (F := F) x + jordanSemisimplePart (F := F) y).IsSemisimple :=
    hx_ss.add_of_commute hxs_ys hy_ss
  have hsum_nil : IsNilpotent (jordanNilpotentPart (F := F) x + jordanNilpotentPart (F := F) y) :=
    hxn_yn.isNilpotent_add hx_nil hy_nil
  have hsum_comm : Commute (jordanSemisimplePart (F := F) x + jordanSemisimplePart (F := F) y)
      (jordanNilpotentPart (F := F) x + jordanNilpotentPart (F := F) y) :=
    (hx_comm.add_right hxs_yn).add_left (hxn_ys.symm.add_right hy_comm)
  have heq : x + y =
      (jordanSemisimplePart (F := F) x + jordanSemisimplePart (F := F) y) +
      (jordanNilpotentPart (F := F) x + jordanNilpotentPart (F := F) y) := by
    conv_lhs => rw [hx_eq, hy_eq]
    abel
  obtain ⟨hs, hn⟩ := jordanParts_unique (F := F) heq hsum_ss hsum_nil hsum_comm
  exact ⟨hs.symm, hn.symm⟩

theorem exercise_4_5_noncommute_counterexample (F : Type*) [Field F] [IsAlgClosed F] :
    ∃ x y : Module.End F (Fin 2 → F),
      jordanSemisimplePart (F := F) (x + y) ≠
        jordanSemisimplePart (F := F) x + jordanSemisimplePart (F := F) y ∧
      jordanNilpotentPart (F := F) (x + y) ≠
        jordanNilpotentPart (F := F) x + jordanNilpotentPart (F := F) y := by
  let x : Module.End F (Fin 2 → F) := Matrix.toLin' !![(1 : F), 0; 0, 0]
  let y : Module.End F (Fin 2 → F) := Matrix.toLin' !![(0 : F), 1; 0, 0]
  have hx_idem : x * x = x := by
    apply LinearMap.ext; intro v; funext i
    change x (x v) i = x v i
    fin_cases i <;> simp [x, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxy_idem : (x + y) * (x + y) = x + y := by
    apply LinearMap.ext; intro v; funext i
    change (x + y) ((x + y) v) i = (x + y) v i
    fin_cases i <;> simp [x, y, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
  have his_ss_of_idem : ∀ f : Module.End F (Fin 2 → F), f * f = f → f.IsSemisimple := by
    intro f hf
    let p : Polynomial F := Polynomial.X * (Polynomial.X - 1)
    have hsep : p.Separable := by
      have h1 : p = (Polynomial.X - Polynomial.C 0) * (Polynomial.X - Polynomial.C 1) := by
        simp [p]
      rw [h1]
      exact Polynomial.separable_X_sub_C.mul Polynomial.separable_X_sub_C
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (by simp))
    have hp0 : Polynomial.aeval f p = 0 := by
      simp only [p, map_mul, map_sub, Polynomial.aeval_X, map_one]
      rw [mul_sub, mul_one, hf, sub_self]
    exact Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree hp0
  have hx_ss : x.IsSemisimple := his_ss_of_idem x hx_idem
  have hxy_ss : (x + y).IsSemisimple := his_ss_of_idem (x + y) hxy_idem
  have hy_nil : IsNilpotent y := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext; intro v; funext i
    change y (y v) i = 0
    fin_cases i <;> simp [y, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hxs : jordanSemisimplePart (F := F) x = x :=
    (jordanParts_unique (F := F) (add_zero x).symm hx_ss IsNilpotent.zero (Commute.zero_right x)).1.symm
  have hxn : jordanNilpotentPart (F := F) x = 0 :=
    (jordanParts_unique (F := F) (add_zero x).symm hx_ss IsNilpotent.zero (Commute.zero_right x)).2.symm
  have hys : jordanSemisimplePart (F := F) y = 0 :=
    (jordanParts_unique (F := F) (zero_add y).symm Module.End.isSemisimple_zero hy_nil (Commute.zero_left y)).1.symm
  have hyn : jordanNilpotentPart (F := F) y = y :=
    (jordanParts_unique (F := F) (zero_add y).symm Module.End.isSemisimple_zero hy_nil (Commute.zero_left y)).2.symm
  have hxys : jordanSemisimplePart (F := F) (x + y) = x + y :=
    (jordanParts_unique (F := F) (add_zero (x + y)).symm hxy_ss IsNilpotent.zero (Commute.zero_right _)).1.symm
  have hxyn : jordanNilpotentPart (F := F) (x + y) = 0 :=
    (jordanParts_unique (F := F) (add_zero (x + y)).symm hxy_ss IsNilpotent.zero (Commute.zero_right _)).2.symm
  have hy_ne : y ≠ 0 := by
    intro h0
    have hval := congrFun (LinearMap.congr_fun h0 ![0, 1]) 0
    simp [y, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at hval
  refine ⟨x, y, ?_, ?_⟩
  · rw [hxys, hxs, hys, add_zero]
    intro h; exact hy_ne (by simpa using congrArg (fun f => f - x) h)
  · rw [hxyn, hxn, hyn, zero_add]
    exact hy_ne.symm

/-- **Exercise 4.6** (Humphreys p. 21): Verification of formula `(*)` at the end of §4.2. -/
theorem exercise_4_6 {K A : Type*} [CommRing K] [NonUnitalNonAssocRing A] [Module K A]
    [SMulCommClass K A A] [IsScalarTower K A A]
    (δ : Module.End K A) (hδ : ∀ u v : A, δ (u * v) = δ u * v + u * δ v)
    (a b : K) (n : ℕ) (x y : A) :
    ((δ - (a + b) • (1 : Module.End K A)) ^ n) (x * y) =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i) •
          (((δ - a • (1 : Module.End K A)) ^ (n - i)) x *
            ((δ - b • (1 : Module.End K A)) ^ i) y) :=
  formula_4_2_star δ hδ a b n x y

/-- **Exercise 4.7** (Humphreys p. 21): Converse of Theorem 4.3: if `L ≤ gl(V)` is solvable
(`V` finite-dimensional), then `Tr(xy) = 0` for all `x ∈ [LL]`, `y ∈ L`. -/
theorem exercise_4_7 {F V : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) [LieAlgebra.IsSolvable L] :
    ∀ x ∈ derivedSeries F L 1, ∀ y : L,
      LinearMap.trace F V ((x : Module.End F V) * (y : Module.End F V)) = 0 := by
  obtain ⟨b, hb⟩ := corollary_4_1A_matrix (F := F) L
  intro x hx y
  rw [LinearMap.trace_eq_matrix_trace F b, LinearMap.toMatrix_mul]
  -- Show `toMatrix b b x ∈ strictUpperTriangularLie` since `x ∈ [L, L]` and `[t, t] = n`
  have hx_strict : LinearMap.toMatrix b b (x : Module.End F V) ∈
      strictUpperTriangularLie (Module.finrank F V) F := by
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, -, v, -, rfl⟩
      have hcomm : LinearMap.toMatrix b b (⁅(u : Module.End F V), (v : Module.End F V)⁆) =
          ⁅LinearMap.toMatrix b b (u : Module.End F V),
           LinearMap.toMatrix b b (v : Module.End F V)⁆ := by
        change LinearMap.toMatrix b b (u.1 * v.1 - v.1 * u.1) = _
        rw [map_sub, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul]; rfl
      change LinearMap.toMatrix b b ⁅(u : Module.End F V), (v : Module.End F V)⁆ ∈ _
      rw [hcomm]
      have hmem : ⁅LinearMap.toMatrix b b (u : Module.End F V),
          LinearMap.toMatrix b b (v : Module.End F V)⁆ ∈
          commutatorSubmodule (upperTriangularLie (Module.finrank F V) F).toSubmodule
            (upperTriangularLie (Module.finrank F V) F).toSubmodule :=
        lie_mem_commutatorSubmodule (hb u) (hb v)
      rwa [commutator_upperTriangular_self] at hmem
    | zero => simp
    | add a c _ _ h1 h2 =>
      change LinearMap.toMatrix b b ((a : Module.End F V) + (c : Module.End F V)) ∈ _
      rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul c a _ h1 =>
      change LinearMap.toMatrix b b (c • (a : Module.End F V)) ∈ _
      rw [map_smul]; exact Submodule.smul_mem _ c h1
  -- Product of strictly upper triangular and upper triangular has zero diagonal, hence trace 0!
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hik : k ≤ i
  · rw [TauCeti.mem_strictUpperTriangular_iff.mp hx_strict i k hik, zero_mul]
  · rw [TauCeti.mem_upperTriangular_iff.mp (hb y) k i (not_le.mp hik), mul_zero]

/-- **Exercise 4.8 (Part 1 — Basis criteria for Theorem 4.3 & Corollary 4.3)** (Humphreys p. 21):
It suffices to check the trace condition on basis vectors (either `[b i, b j]` against `b k`, or
a basis of `[LL]` against a basis of `L`). -/
theorem exercise_4_8_basis_linear {F V ι : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L : LieSubalgebra F (Module.End F V)) (b : Module.Basis ι F L)
    (htr : ∀ i j k : ι,
      LinearMap.trace F V ((⁅b i, b j⁆ : Module.End F V) * (b k : Module.End F V)) = 0) :
    LieAlgebra.IsSolvable L := by
  refine theorem_4_3_cartan L fun x hx y => ?_
  have hy : y ∈ Submodule.span F (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, -, v, -, rfl⟩
      have hu : u ∈ Submodule.span F (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
      have hv : v ∈ Submodule.span F (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        induction hv using Submodule.span_induction with
        | mem v hv => obtain ⟨j, rfl⟩ := hv; exact htr i j k
        | zero => simp
        | add a c _ _ h1 h2 =>
          change LinearMap.trace F V ((⁅(b i : Module.End F V), (a : Module.End F V) + (c : Module.End F V)⁆) * _) = 0
          rw [lie_add, add_mul, map_add]
          erw [h1, h2]
          exact add_zero 0
        | smul c a _ h1 =>
          change LinearMap.trace F V ((⁅(b i : Module.End F V), c • (a : Module.End F V)⁆) * _) = 0
          rw [lie_smul, smul_mul_assoc, map_smul]
          erw [h1]
          exact smul_zero c
      | zero => simp
      | add a c _ _ h1 h2 =>
        change LinearMap.trace F V ((⁅(a : Module.End F V) + (c : Module.End F V), (v : Module.End F V)⁆) * _) = 0
        rw [add_lie, add_mul, map_add]
        erw [h1, h2]
        exact add_zero 0
      | smul c a _ h1 =>
        change LinearMap.trace F V ((⁅c • (a : Module.End F V), (v : Module.End F V)⁆) * _) = 0
        rw [smul_lie, smul_mul_assoc, map_smul]
        erw [h1]
        exact smul_zero c
    | zero => simp
    | add a c _ _ h1 h2 =>
      change LinearMap.trace F V (((a : Module.End F V) + (c : Module.End F V)) * _) = 0
      rw [add_mul, map_add, h1, h2, add_zero]
    | smul c a _ h1 =>
      change LinearMap.trace F V ((c • (a : Module.End F V)) * _) = 0
      rw [smul_mul_assoc, map_smul, h1, smul_zero]
  | zero => simp
  | add a c _ _ h1 h2 =>
    change LinearMap.trace F V (_ * ((a : Module.End F V) + (c : Module.End F V))) = 0
    rw [mul_add, map_add, h1, h2, add_zero]
  | smul c a _ h1 =>
    change LinearMap.trace F V (_ * (c • (a : Module.End F V))) = 0
    rw [mul_smul_comm, map_smul, h1, smul_zero]

theorem exercise_4_8_basis_ad {F L ι : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] (b : Module.Basis ι F L)
    (htr : ∀ i j k : ι,
      LinearMap.trace F L (LieAlgebra.ad F L ⁅b i, b j⁆ * LieAlgebra.ad F L (b k)) = 0) :
    LieAlgebra.IsSolvable L := by
  refine corollary_4_3 (F := F) (L := L) fun x hx y => ?_
  have hy : y ∈ Submodule.span F (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [derivedSeries_def, derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, -, v, -, rfl⟩
      have hu : u ∈ Submodule.span F (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
      have hv : v ∈ Submodule.span F (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        induction hv using Submodule.span_induction with
        | mem v hv => obtain ⟨j, rfl⟩ := hv; exact htr i j k
        | zero => simp
        | add _ _ _ _ h1 h2 => rw [lie_add, map_add, add_mul, map_add, h1, h2, add_zero]
        | smul c _ _ h1 => rw [lie_smul, map_smul, smul_mul_assoc, map_smul, h1, smul_zero]
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [add_lie, map_add, add_mul, map_add, h1, h2, add_zero]
      | smul c _ _ h1 => rw [smul_lie, map_smul, smul_mul_assoc, map_smul, h1, smul_zero]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [map_add, add_mul, map_add, h1, h2, add_zero]
    | smul c _ _ h1 => rw [map_smul, smul_mul_assoc, map_smul, h1, smul_zero]
  | zero => simp
  | add _ _ _ _ h1 h2 => rw [map_add, mul_add, map_add, h1, h2, add_zero]
  | smul c _ _ h1 => rw [map_smul, mul_smul_comm, map_smul, h1, smul_zero]

/-- **Exercise 4.8 (Part 2 — Exercise 1.2 via Cartan's Criterion)** (Humphreys p. 21):
Verify solvability of `Ex1_2Lie F` (`[x, y] = z`, `[x, z] = y`, `[y, z] = 0`) using Cartan's
Criterion on its standard basis `(x, y, z)`. -/
theorem exercise_4_8_ex1_2 {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] :
    LieAlgebra.IsSolvable (Ex1_2Lie F) := by
  let b : Module.Basis (Fin 3) F (Ex1_2Lie F) :=
    Module.Basis.ofEquivFun
      { toFun := fun u => (u : Fin 3 → F)
        invFun := fun u => (u : Ex1_2Lie F)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have : FiniteDimensional F (Ex1_2Lie F) := Module.Finite.of_basis b
  have hb_at : ∀ i r : Fin 3, b i r = (Pi.single i (1 : F) : Fin 3 → F) r := fun i r => by
    have h1 : b.repr (b i) r = (Finsupp.single i (1 : F)) r := by rw [b.repr_self]
    change b.repr (b i) r = _
    rw [h1, Finsupp.single_apply, Pi.single_apply]
    simp [eq_comm]
  have hb0 : b 0 = ex1_2X F := by
    ext r; rw [hb_at]; fin_cases r <;> simp
  have hb1 : b 1 = ex1_2Y F := by
    ext r; rw [hb_at]; fin_cases r <;> simp
  have hb2 : b 2 = ex1_2Z F := by
    ext r; rw [hb_at]; fin_cases r <;> simp
  have hrepr : ∀ u : Ex1_2Lie F, ∀ r : Fin 3, b.repr u r = u r := fun _ _ => rfl
  refine exercise_4_8_basis_ad b fun i j k => ?_
  rw [LinearMap.trace_eq_matrix_trace F b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr, Fin.sum_univ_three,
    mul_apply_eq_comp, LieAlgebra.ad_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [hb0, hb1, hb2]

end Sec4_Exercises

end HumphreysCh2
