import Mathlib
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.CyclotomicLevel
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RaySubgroup
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.ConductorDiscriminant
import TauCeti.NumberTheory.NumberField.Discriminant.Relative
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Relative
import TauCeti.NumberTheory.NumberField.Global.RayClass.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Conductors, norm limitation, and real cyclotomic ray class fields (Marcus, Ex. 8.28–8.31)

General conductor computations and ray class field tools supporting `Marcus.X61`:

* `Marcus.Aux.ch8_x61_cond.mem_abelianConductor_infinitePart_iff`: for a finite abelian extension
  `L/K`, a real place `v` of `K` lies in the infinite part of `abelianConductor K L` iff some
  infinite place of `L` above `v` is ramified.
* `Marcus.X61.prime_degree_conductor`: for an abelian extension `L/K` of prime degree `p`, the
  conductor–discriminant formula simplifies to `relDiscr (𝓞 K) (𝓞 L) = 𝔣(L/K)₀ ^ (p - 1)`.
* `Marcus.X61.quadratic_conductor`: for any quadratic field `K/ℚ` of discriminant `D`, the
  conductor of `K/ℚ` is `(|D|)` if `D > 0` and `(|D|)·∞` if `D < 0`, and `|D|` is the least
  cyclotomic level containing `K`.
* `Marcus.X61.real_cyclotomic`: for `n > 2`, the ray class field of `ℚ` for the finite modulus
  `(n)` (without `∞`) is the maximal real cyclotomic subfield `ℚ(ζ_n)⁺`, with ray class group
  `(ℤ/n)ˣ / {±1}` of order `φ(n) / 2` and conductor `(n)` whenever `n > 4` and `n ≢ 2 (mod 4)`.
* `Marcus.Aux.ch8_x61_cond.range_ideleClassNormMap_eq_of_card_abelianization` and
  `range_ideleClassNormMap_eq_top_of_coprime_degree`: norm-limitation helpers for Galois and
  non-Galois extensions (e.g. dihedral closures and non-Galois subfields).
-/

open IsDedekindDomain NumberField NumberField.InfinitePlace TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields
open scoped NumberField nonZeroDivisors

namespace Marcus

namespace Aux.ch8_x61_cond

/-! ### Invariance and infinite places of the conductor -/

/-- The conductor is invariant under `K`-algebra isomorphisms. -/
theorem abelianConductor_eq_of_algEquiv {K L M : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [Field M] [NumberField M] [Algebra K M]
    (e : L ≃ₐ[K] M) :
    abelianConductor K L = abelianConductor K M := by
  have hr := range_ideleClassNormMap_eq_of_algEquiv (K := K) e
  apply Modulus.dvd_antisymm <;>
    rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff]
  · rw [hr]; exact isAdmissibleModulus_abelianConductor K M
  · rw [← hr]; exact isAdmissibleModulus_abelianConductor K L

/-- Multiplying a congruence idele by `-1` at a real place `v` flips the sign at `v` and leaves
all finite components and all other infinite components unchanged. -/
private theorem ofCompletion_neg_one_mul_mem_ideleCongruenceSubgroup
    {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}
    {v : {w : InfinitePlace K // w.IsReal}} {x : IdeleGroup (𝓞 K) K}
    (hfin : ∀ u : HeightOneSpectrum (𝓞 K), ¬ u.asIdeal ∣ 𝔪.finitePart →
      Valued.v (u.ideleFiniteCoord x : u.adicCompletion K) = 1)
    (hfin' : ∀ u : HeightOneSpectrum (𝓞 K), u.asIdeal ∣ 𝔪.finitePart →
      Valued.v ((u.ideleFiniteCoord x : u.adicCompletion K) - 1) ≤
        WithZero.exp (-(𝔪.exponent u : ℤ)))
    (hinf : ∀ w ∈ 𝔪.infinitePart, w ≠ v →
      0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal w.2
        (w.1.ideleInfiniteCoord x : w.1.Completion))
    (hneg : InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2
      (v.1.ideleInfiniteCoord x : v.1.Completion) < 0) :
    IdeleGroup.ofCompletion (𝓞 K) K v.1 (-1) * x ∈ ideleCongruenceSubgroup 𝔪 := by
  rw [mem_ideleCongruenceSubgroup_iff]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · rw [map_mul, HeightOneSpectrum.ideleFiniteCoord_ofCompletion, one_mul]
    exact hfin u hu
  · rw [map_mul, HeightOneSpectrum.ideleFiniteCoord_ofCompletion, one_mul]
    exact hfin' u hu
  · by_cases hwv : w = v
    · subst hwv
      rw [map_mul, ideleInfiniteCoord_ofCompletion_self, Units.val_mul, Units.val_neg,
        Units.val_one, neg_one_mul, map_neg]
      linarith
    · have hne : w.1 ≠ v.1 := fun h ↦ hwv (Subtype.ext h)
      rw [map_mul, ideleInfiniteCoord_ofCompletion_of_ne _ hne, one_mul]
      exact hinf w hw hwv

/-- **The infinite part of the conductor consists of the ramified real places.** For a finite
abelian extension `L/K` and a real place `v` of `K`, `v` lies in the infinite part of
`abelianConductor K L` if and only if some infinite place of `L` above `v` is ramified. -/
theorem mem_abelianConductor_infinitePart_iff {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L]
    (v : {w : InfinitePlace K // w.IsReal}) :
    v ∈ (abelianConductor K L).infinitePart ↔
      ∃ (w : InfinitePlace L) (_ : w.LiesOver v.1), w.IsRamified K := by
  classical
  constructor
  · intro hv
    by_contra hno
    push Not at hno
    -- Every place `w` of `L` above `v.1` is unramified over `K`.
    have hunr : ∀ (w : InfinitePlace L) [w.LiesOver v.1], w.IsUnramified K :=
      fun w hw ↦ hno w hw
    -- Remove `v` from the infinite part of the conductor; the smaller modulus is still admissible.
    let 𝔫 : Modulus K :=
      { finitePart := (abelianConductor K L).finitePart
        finitePart_ne_bot := (abelianConductor K L).finitePart_ne_bot
        infinitePart := (abelianConductor K L).infinitePart.erase v }
    have hadm : IsAdmissibleModulus K L 𝔫 := by
      rw [isAdmissibleModulus_iff]
      intro c hc
      obtain ⟨x, hx, rfl⟩ := mem_raySubgroup_iff.mp hc
      have hx' := mem_ideleCongruenceSubgroup_iff.mp hx
      have hne0 : InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2
          (v.1.ideleInfiniteCoord x : v.1.Completion) ≠ 0 := by
        rw [Ne, map_eq_zero]
        exact (v.1.ideleInfiniteCoord x).ne_zero
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · -- Flip the sign at `v` using `e = ofCompletion v (-1)`.
        set e : IdeleGroup (𝓞 K) K := IdeleGroup.ofCompletion (𝓞 K) K v.1 (-1)
        have hex : e * x ∈ ideleCongruenceSubgroup (abelianConductor K L) :=
          ofCompletion_neg_one_mul_mem_ideleCongruenceSubgroup hx'.1 hx'.2.1
            (fun w hw hwv ↦ hx'.2.2 w (Finset.mem_erase.mpr ⟨hwv, hw⟩)) hneg
        have hex_norm : ((e * x : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) ∈
            (ideleClassNormMap K L :
              IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range :=
          isAdmissibleModulus_abelianConductor K L (mem_raySubgroup_iff.mpr ⟨e * x, hex, rfl⟩)
        -- Since `v` is unramified in `L/K`, the local Artin symbol of `(-1)_v` is trivial,
        -- so `[e]` is a norm from `L`.
        obtain ⟨w, hw⟩ := InfinitePlace.comap_surjective (K := L) v.1
        have : w.LiesOver v.1 := ⟨by rw [← hw]; rfl⟩
        have he_norm : ((e : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) ∈
            (ideleClassNormMap K L :
              IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range := by
          rw [← globalArtinMap_eq_zero_iff K L IsSepClosed.lift]
          rw [show ((e : IdeleGroup (𝓞 K) K) : IdeleClassGroup (𝓞 K) K) =
              ((IdeleGroup.ofCompletion (𝓞 K) K v.1 (-1) : IdeleGroup (𝓞 K) K) :
                IdeleClassGroup (𝓞 K) K) from rfl,
            globalArtinMap_infiniteLocal, ofMul_eq_zero]
          exact infiniteLocalArtinAt_eq_one_of_isUnramified v.1 w (hunr w) (-1)
        have hmul := Subgroup.mul_mem _ (Subgroup.inv_mem _ he_norm) hex_norm
        simpa [map_mul] using hmul
      · have hx_cond : x ∈ ideleCongruenceSubgroup (abelianConductor K L) := by
          rw [mem_ideleCongruenceSubgroup_iff]
          refine ⟨hx'.1, hx'.2.1, fun w hw ↦ ?_⟩
          by_cases hwv : w = v
          · subst hwv; exact hpos
          · exact hx'.2.2 w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
        exact isAdmissibleModulus_abelianConductor K L (mem_raySubgroup_iff.mpr ⟨x, hx_cond, rfl⟩)
    have hdvd : abelianConductor K L ∣ 𝔫 :=
      (isAdmissibleModulus_iff_abelianConductor_dvd 𝔫).mp hadm
    have hv' : v ∈ 𝔫.infinitePart := (Modulus.dvd_iff.mp hdvd).2 hv
    exact (Finset.mem_erase.mp hv').1 rfl
  · rintro ⟨w, hw, hram⟩
    by_contra hnot
    have hfor : ∀ v' ∈ (abelianConductor K L).infinitePart, (v' : InfinitePlace K) ≠ v.1 :=
      fun v' hv' heq ↦ hnot (Subtype.ext heq ▸ hv')
    exact hram ((isAdmissibleModulus_abelianConductor K L).isUnramified_of_forall_ne hfor w)

/-- If `L/K` is finite abelian and unramified at all infinite places (e.g. `K` is totally complex,
`L` is totally real, or `[L : K]` is odd), the conductor has empty infinite part. -/
theorem abelianConductor_infinitePart_eq_empty_of_isUnramifiedAtInfinitePlaces
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L] [IsUnramifiedAtInfinitePlaces K L] :
    (abelianConductor K L).infinitePart = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨w, _, hram⟩ := (mem_abelianConductor_infinitePart_iff v).mp hv
  exact hram (IsUnramifiedAtInfinitePlaces.isUnramified w)

/-! ### Prime-degree cyclic conductor–discriminant formula -/

open scoped IsMulCommutative in
/-- For a finite abelian extension `L/K` of prime degree `p`, every nontrivial character of
`Gal(L/K)` has trivial kernel, so the conductor–discriminant formula gives
`relDiscr (𝓞 K) (𝓞 L) = (abelianConductor K L).finitePart ^ (p - 1)`. -/
theorem relDiscr_eq_abelianConductor_pow_pred {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] {p : ℕ}
    (hp : p.Prime) (hdeg : Module.finrank K L = p) :
    TauCeti.relDiscr (𝓞 K) (𝓞 L) = (abelianConductor K L).finitePart ^ (p - 1) := by
  classical
  have hcardG : Nat.card Gal(L/K) = p := (IsGalois.card_aut_eq_finrank K L).trans hdeg
  have : Fintype (Gal(L/K) →* ℂˣ) := Fintype.ofFinite _
  have : NeZero (Monoid.exponent Gal(L/K)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  -- Count the characters of `Gal(L/K)` into `ℂˣ`: there are `p` of them.
  have hcard_chars : Fintype.card (Gal(L/K) →* ℂˣ) = p := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Gal(L/K) ℂ,
      hcardG]
  -- Evaluate the conductor of `L^{ker χ}` for every character `χ`.
  have hker_one : (abelianConductor K (IntermediateField.fixedField
      (1 : Gal(L/K) →* ℂˣ).ker)).finitePart = ⊤ := by
    have hbot : IntermediateField.fixedField (1 : Gal(L/K) →* ℂˣ).ker = ⊥ := by
      rw [MonoidHom.ker_one, ← IntermediateField.fixingSubgroup_bot (F := K) (E := L),
        IsGalois.fixedField_fixingSubgroup]
    have heq : abelianConductor K (IntermediateField.fixedField (1 : Gal(L/K) →* ℂˣ).ker) =
        abelianConductor K K :=
      abelianConductor_eq_of_algEquiv
        ((IntermediateField.equivOfEq hbot).trans (IntermediateField.botEquiv K L))
    rw [heq, abelianConductor_self, Modulus.one_finitePart]
  have hker_ne : ∀ χ : Gal(L/K) →* ℂˣ, χ ≠ 1 →
      (abelianConductor K (IntermediateField.fixedField χ.ker)).finitePart =
        (abelianConductor K L).finitePart := by
    intro χ hχ
    have hker : χ.ker = ⊥ := by
      have hdiv : Nat.card χ.ker ∣ p := hcardG ▸ Subgroup.card_subgroup_dvd_card χ.ker
      rcases (Nat.dvd_prime hp).mp hdiv with h1 | hp'
      · rw [Subgroup.eq_bot_iff_forall]
        intro g hg
        have hsub : Subsingleton χ.ker := Finite.card_le_one_iff_subsingleton.mp h1.le
        exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : χ.ker) 1)
      · exfalso
        have htop : χ.ker = ⊤ := Subgroup.eq_top_of_card_eq χ.ker (hp'.trans hcardG.symm)
        exact hχ (MonoidHom.ker_eq_top_iff.mp htop)
    have htop : IntermediateField.fixedField χ.ker = ⊤ := by
      rw [hker]
      exact IntermediateField.fixedField_bot
    have heq : abelianConductor K (IntermediateField.fixedField χ.ker) = abelianConductor K L :=
      abelianConductor_eq_of_algEquiv
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
    rw [heq]
  rw [relDiscr_eq_finprod_finitePart_abelianConductor ℂ, finprod_eq_prod_of_fintype,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (1 : Gal(L/K) →* ℂˣ)),
    hker_one, Ideal.top_mul]
  rw [Finset.prod_congr rfl fun χ hχ ↦ hker_ne χ (Finset.ne_of_mem_erase hχ),
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_chars]

/-! ### Norm-limitation helpers for Galois and non-Galois extensions -/

/-- The index of the idele-class norm group of a finite Galois extension `L/K` is the order of the
abelianization of `Gal(L/K)`. -/
theorem index_range_ideleClassNormMap_eq_card_abelianization (K L : Type) [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range.index =
      Nat.card (Abelianization Gal(L/K)) := by
  let ι : L →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let e := globalArtinEquiv K L ι
  rw [Subgroup.index]
  exact Nat.card_congr ((Additive.ofMul.trans e.toEquiv).trans Additive.toMul)

open scoped IsMulCommutative in
/-- **Norm limitation in concrete form**: if `L/K` is finite Galois, `M/K` is a finite abelian
subextension (embedded via `f : M →ₐ[K] L`), and `|Gal(L/K)^ab| = [M : K]`, then `L/K` and `M/K`
have the same idele-class norm group and the same conductor. -/
theorem range_ideleClassNormMap_eq_of_card_abelianization {K L M : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (f : M →ₐ[K] L) (hcard : Nat.card (Abelianization Gal(L/K)) = Module.finrank K M) :
    (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
      (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range ∧
    abelianConductor K L = abelianConductor K M := by
  have hle : (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range ≤
      (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range :=
    range_ideleClassNormMap_le_of_algHom f
  have hindL : (ideleClassNormMap K L :
      IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range.index = Module.finrank K M :=
    (index_range_ideleClassNormMap_eq_card_abelianization K L).trans hcard
  have hindM : (ideleClassNormMap K M :
      IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range.index = Module.finrank K M := by
    rw [index_range_ideleClassNormMap_eq_card_abelianization K M,
      Nat.card_congr (Abelianization.equivOfComm : Gal(M/K) ≃* Abelianization Gal(M/K)).symm.toEquiv,
      IsGalois.card_aut_eq_finrank K M]
  have heq : (ideleClassNormMap K L : IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range =
      (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range := by
    have hmul := Subgroup.relIndex_mul_index hle
    rw [hindL, hindM] at hmul
    have hrel1 : (ideleClassNormMap K L :
        IdeleClassGroup (𝓞 L) L →* IdeleClassGroup (𝓞 K) K).range.relIndex
        (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range = 1 :=
      Nat.eq_of_mul_eq_mul_right Module.finrank_pos (hmul.trans (one_mul _).symm)
    exact le_antisymm hle (Subgroup.relIndex_eq_one.mp hrel1)
  refine ⟨heq, Modulus.dvd_antisymm ?_ ?_⟩ <;>
    rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff]
  · rw [heq]; exact isAdmissibleModulus_abelianConductor K M
  · rw [← heq]; exact isAdmissibleModulus_abelianConductor K L

open scoped IsMulCommutative in
/-- **Norm surjectivity for non-Galois extensions of coprime degree**: if `K ⊆ E ⊆ L` with `L/K`
Galois, `K ⊆ M ⊆ L` with `M/K` abelian and `|Gal(L/K)^ab| = [M : K]`, and
`gcd([E : K], [M : K]) = 1`, then every idele class of `K` is a norm from `E` and
`abelianConductor K E = 1`. -/
theorem range_ideleClassNormMap_eq_top_of_coprime_degree {K E L M : Type}
    [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [Field M] [NumberField M] [Algebra K M] [IsAbelianGalois K M]
    (fE : E →ₐ[K] L) (fM : M →ₐ[K] L)
    (hcard : Nat.card (Abelianization Gal(L/K)) = Module.finrank K M)
    (hcop : Nat.Coprime (Module.finrank K E) (Module.finrank K M)) :
    (ideleClassNormMap K E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 K) K).range = ⊤ ∧
    abelianConductor K E = Modulus.one K := by
  set NE := (ideleClassNormMap K E : IdeleClassGroup (𝓞 E) E →* IdeleClassGroup (𝓞 K) K).range
  set NM := (ideleClassNormMap K M : IdeleClassGroup (𝓞 M) M →* IdeleClassGroup (𝓞 K) K).range
  have hLM := (range_ideleClassNormMap_eq_of_card_abelianization fM hcard).1
  have hNM_le_NE : NM ≤ NE := hLM.symm.trans_le (range_ideleClassNormMap_le_of_algHom fE)
  have hindM : NM.index = Module.finrank K M := by
    rw [index_range_ideleClassNormMap_eq_card_abelianization K M,
      Nat.card_congr (Abelianization.equivOfComm : Gal(M/K) ≃* Abelianization Gal(M/K)).symm.toEquiv,
      IsGalois.card_aut_eq_finrank K M]
  have : Finite (IdeleClassGroup (𝓞 K) K ⧸ NM) :=
    Nat.finite_of_card_ne_zero (by rw [← Subgroup.index, hindM]; exact Module.finrank_pos.ne')
  let _ : Fintype (IdeleClassGroup (𝓞 K) K ⧸ NM) := Fintype.ofFinite _
  have htop : NE = ⊤ := by
    rw [eq_top_iff]
    intro c _
    have hE : c ^ Module.finrank K E ∈ NE :=
      ⟨ideleClassExtension K E c, ideleClassNormMap_ideleClassExtension K E c⟩
    have hM : c ^ Module.finrank K M ∈ NE := by
      apply hNM_le_NE
      have hq : (QuotientGroup.mk c : IdeleClassGroup (𝓞 K) K ⧸ NM) ^ Module.finrank K M = 1 := by
        rw [← hindM, Subgroup.index, Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    -- Bezout combination of `c ^ [E : K]` and `c ^ [M : K]`.
    have hbez : (1 : ℤ) =
        (Module.finrank K E : ℤ) * Nat.gcdA (Module.finrank K E) (Module.finrank K M) +
          (Module.finrank K M : ℤ) * Nat.gcdB (Module.finrank K E) (Module.finrank K M) := by
      have h := Nat.gcd_eq_gcd_ab (Module.finrank K E) (Module.finrank K M)
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      exact h
    have hc : c = (c ^ Module.finrank K E) ^ Nat.gcdA (Module.finrank K E) (Module.finrank K M) *
        (c ^ Module.finrank K M) ^ Nat.gcdB (Module.finrank K E) (Module.finrank K M) := by
      calc c = c ^ (1 : ℤ) := (zpow_one c).symm
        _ = c ^ ((Module.finrank K E : ℤ) * Nat.gcdA (Module.finrank K E) (Module.finrank K M) +
              (Module.finrank K M : ℤ) * Nat.gcdB (Module.finrank K E) (Module.finrank K M)) := by
            rw [← hbez]
        _ = (c ^ Module.finrank K E) ^ Nat.gcdA (Module.finrank K E) (Module.finrank K M) *
              (c ^ Module.finrank K M) ^ Nat.gcdB (Module.finrank K E) (Module.finrank K M) := by
            rw [zpow_add, zpow_mul c, zpow_mul c, zpow_natCast, zpow_natCast]
    rw [hc]
    exact NE.mul_mem (NE.zpow_mem hE _) (NE.zpow_mem hM _)
  refine ⟨htop, Modulus.eq_one_of_dvd_one ?_⟩
  rw [← isAdmissibleModulus_iff_abelianConductor_dvd, isAdmissibleModulus_iff]
  change raySubgroup (Modulus.one K) ≤ NE
  rw [htop]
  exact le_top

/-! ### Helpers for `ℚ` discriminants and finite cyclotomic moduli -/

/-- The absolute norm of the principal ideal `(n)` of `𝓞 ℚ` is `n`. -/
theorem absNorm_span_natCast_rat (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  have hmap : (Ideal.span {(n : 𝓞 ℚ)}).map Rat.ringOfIntegersEquiv = Ideal.span {(n : ℤ)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  rw [← Ideal.absNorm_map_of_ringEquiv Rat.ringOfIntegersEquiv, hmap,
    Ideal.absNorm_span_singleton, Algebra.norm_self]
  simp

/-- The finite part of the conductor of a quadratic field `K/ℚ` is `(|discr K|)`. -/
theorem finitePart_abelianConductor_quadratic (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    (abelianConductor ℚ K).finitePart = Ideal.span {((NumberField.discr K).natAbs : 𝓞 ℚ)} := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have : IsGalois ℚ K := Algebra.IsQuadraticExtension.isGalois ℚ K
  have hcyc : IsCyclic Gal(K/ℚ) := isCyclic_of_prime_card
    (p := 2) (hp := ⟨Nat.prime_two⟩) ((IsGalois.card_aut_eq_finrank ℚ K).trans hK)
  have : IsAbelianGalois ℚ K := ⟨⟩
  have hrel := relDiscr_eq_abelianConductor_pow_pred (K := ℚ) (L := K) Nat.prime_two hK
  rw [show 2 - 1 = 1 by rfl, pow_one] at hrel
  have hnorm : Ideal.absNorm (abelianConductor ℚ K).finitePart = (NumberField.discr K).natAbs := by
    rw [← hrel, TauCeti.relDiscr_def, Ideal.absNorm_relNorm,
      TauCeti.differentIdeal_ringOfIntegers_rat_eq_int, NumberField.absNorm_differentIdeal K (𝓞 K)]
  rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (abelianConductor ℚ K).finitePart, hnorm]

/-- For `n > 4` with `n ≢ 2 (mod 4)`, `n.totient ≥ 4`. -/
theorem four_le_totient_of_four_lt {n : ℕ} (h4 : 4 < n) (hmod : n % 4 ≠ 2) :
    4 ≤ n.totient := by
  -- Use `Nat.totient_le_iff`? Instead split by whether `n` has a prime factor `≥ 5`,
  -- or is `2^a * 3^b` with `n > 4, n % 4 ≠ 2`.
  by_cases h5 : ∃ p, p.Prime ∧ 5 ≤ p ∧ p ∣ n
  · obtain ⟨p, hp, hp5, hpn⟩ := h5
    have hdiv : p.totient ∣ n.totient := Nat.totient_dvd_of_dvd hpn
    have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    have hle : p.totient ≤ n.totient := Nat.le_of_dvd hpos hdiv
    rw [Nat.totient_prime hp] at hle
    omega
  · push Not at h5
    -- Every prime factor of `n` is `2` or `3`.
    have honly : ∀ p, p.Prime → p ∣ n → p = 2 ∨ p = 3 := by
      intro p hp hpn
      have hp5 : p < 5 := by
        by_contra hge
        exact h5 p hp (by omega) hpn
      have hp2 := hp.two_le
      interval_cases p
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hp (by decide)
    -- So `n` is divisible by `8`, `9`, or `12`.
    have hcase : 8 ∣ n ∨ 9 ∣ n ∨ 12 ∣ n := by
      by_contra hnone
      push Not at hnone
      obtain ⟨h8, h9, h12⟩ := hnone
      have ha : n.factorization 2 ≤ 2 := by
        by_contra hge
        have h3 : 3 ≤ n.factorization 2 := by omega
        exact h8 (show 2 ^ 3 ∣ n from (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr h3)
      have hb : n.factorization 3 ≤ 1 := by
        by_contra hge
        have h2 : 2 ≤ n.factorization 3 := by omega
        exact h9 (show 3 ^ 2 ∣ n from
          ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega)).mpr h2)
      have hsub : n.primeFactors ⊆ {2, 3} := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact honly p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      have hn_eq : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization (show n ≠ 0 by omega)]
        rw [Finset.prod_subset hsub (fun p _ hp ↦ by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero])]
        simp [Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
      have hfac2 : n.factorization 2 < 3 := by omega
      have hfac3 : n.factorization 3 < 2 := by omega
      interval_cases ha' : n.factorization 2 <;> interval_cases hb' : n.factorization 3
      all_goals
        norm_num at hn_eq
        omega
    have hpos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
    rcases hcase with h8 | h9 | h12
    · exact le_trans (by decide : 4 ≤ (8 : ℕ).totient) (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h8))
    · exact le_trans (by decide : 4 ≤ (9 : ℕ).totient) (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h9))
    · exact le_trans (by decide : 4 ≤ (12 : ℕ).totient) (Nat.le_of_dvd hpos (Nat.totient_dvd_of_dvd h12))

end Aux.ch8_x61_cond

/-! ### Headline theorems for `X61` (general conductors & real cyclotomic ray class fields) -/

open Aux.ch8_x61_cond

/-- **`X61`** (prime-degree conductor–discriminant) — Marcus, Exercises 8.28–8.31 (pp. 175–176).
For any finite abelian extension `L/K` of prime degree `p`, the relative discriminant of `L/K` is
the `(p - 1)`-st power of the finite part of its conductor: `𝔡_{L/K} = 𝔣(L/K)₀^{p-1}`. -/
theorem X61.prime_degree_conductor (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsAbelianGalois K L] {p : ℕ}
    (hp : p.Prime) (hdeg : Module.finrank K L = p) :
    TauCeti.relDiscr (𝓞 K) (𝓞 L) = (abelianConductor K L).finitePart ^ (p - 1) :=
  relDiscr_eq_abelianConductor_pow_pred hp hdeg

/-- **`X61`** (quadratic conductors over `ℚ`) — Marcus, Exercises 8.28–8.31 (pp. 175–176).
For any quadratic number field `K/ℚ` of discriminant `D`: its conductor is `(|D|)` if `K` is real
(`D > 0`) and `(|D|)·∞` if `K` is imaginary (`D < 0`), and `|D|` is the least positive integer `n`
such that `K` embeds in `ℚ(ζ_n)`. -/
theorem X61.quadratic_conductor (K : Type) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    (0 < NumberField.discr K →
      abelianConductor ℚ K =
        ratFiniteModulus (NumberField.discr K).natAbs
          (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))) ∧
    (NumberField.discr K < 0 →
      abelianConductor ℚ K =
        ratModulus (NumberField.discr K).natAbs
          (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))) ∧
    IsLeast {n : ℕ | n ≠ 0 ∧ Nonempty (K →ₐ[ℚ] CyclotomicField n ℚ)}
      (NumberField.discr K).natAbs := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have : IsGalois ℚ K := Algebra.IsQuadraticExtension.isGalois ℚ K
  have hcyc : IsCyclic Gal(K/ℚ) := isCyclic_of_prime_card
    (p := 2) (hp := ⟨Nat.prime_two⟩) ((IsGalois.card_aut_eq_finrank ℚ K).trans hK)
  have : IsAbelianGalois ℚ K := ⟨⟩
  have hfin := finitePart_abelianConductor_quadratic K hK
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_, ?_⟩
  · -- Real quadratic (`D > 0`): `K` is totally real, hence unramified at `∞`.
    have hC : nrComplexPlaces K = 0 := by
      have hcard := card_add_two_mul_card_eq_rank K
      have hsign := NumberField.sign_discr K
      have hle : nrComplexPlaces K ≤ 1 := by omega
      interval_cases h : nrComplexPlaces K
      · rfl
      · exfalso
        norm_num at hsign
        have hpos_sign : (NumberField.discr K).sign = 1 := Int.sign_eq_one_of_pos hpos
        omega
    have : IsTotallyReal K := nrComplexPlaces_eq_zero_iff.mp hC
    have : IsUnramifiedAtInfinitePlaces ℚ K := ⟨fun w ↦ by
      rw [InfinitePlace.isUnramified_iff]
      exact Or.inl (IsTotallyReal.isReal w)⟩
    exact Modulus.ext (by rw [hfin, ratFiniteModulus_finitePart])
      (by rw [abelianConductor_infinitePart_eq_empty_of_isUnramifiedAtInfinitePlaces,
        ratFiniteModulus_infinitePart])
  · -- Imaginary quadratic (`D < 0`): `K` has a complex place, so `∞` ramifies.
    have hC : nrComplexPlaces K = 1 :=
      InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hneg (by omega)
    have : IsTotallyComplex K := by
      rw [← nrRealPlaces_eq_zero_iff]
      have := card_add_two_mul_card_eq_rank K
      omega
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hw_ram : w.IsRamified ℚ := by
      rw [InfinitePlace.isRamified_iff]
      exact ⟨IsTotallyComplex.isComplex w, by
        rw [Subsingleton.elim (w.comap (algebraMap ℚ K)) Rat.infinitePlace]
        exact Rat.isReal_infinitePlace⟩
    have : w.LiesOver Rat.infinitePlace :=
      ⟨by rw [← Subsingleton.elim (w.comap (algebraMap ℚ K)) Rat.infinitePlace]; rfl⟩
    have hmem : ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ ∈
        (abelianConductor ℚ K).infinitePart :=
      (mem_abelianConductor_infinitePart_iff _).mpr ⟨w, inferInstance, hw_ram⟩
    refine Modulus.ext (by rw [hfin, ratModulus_finitePart]) ?_
    rw [ratModulus_infinitePart]
    ext v
    simp only [Finset.mem_singleton]
    exact ⟨fun _ ↦ Subtype.ext (Subsingleton.elim _ _), fun hv ↦ hv ▸ hmem⟩
  · -- Least cyclotomic level is `absNorm (abelianConductor ℚ K).finitePart = |D|`.
    have hleast := isLeast_absNorm_abelianConductor_finitePart K
    have habs : Ideal.absNorm (abelianConductor ℚ K).finitePart = (NumberField.discr K).natAbs := by
      rw [hfin, absNorm_span_natCast_rat]
    rwa [habs] at hleast

/-- **`X61`** (real cyclotomic ray class fields) — Marcus, Exercises 8.28–8.31 (pp. 175–176).
For `n > 2` and the finite modulus `(n)` of `ℚ` (omitting `∞`), the ray class group is
`(ℤ/n)ˣ / {±1}` of order `φ(n) / 2`, the ray class field `ℚ_{(n)}` is the maximal real subfield
`ℚ(ζ_n)⁺` of `ℚ(ζ_n)`, and for `n > 4` with `n ≢ 2 (mod 4)` the conductor of `ℚ(ζ_n)⁺ / ℚ` is
precisely `(n)`. -/
theorem X61.real_cyclotomic (n : ℕ) (h2 : 2 < n) (F : Type) [Field F] [NumberField F]
    [IsCyclotomicExtension {n} ℚ F]
    (ι : (maximalRealSubfield F) →ₐ[ℚ] SeparableClosure ℚ) :
    let hn : n ≠ 0 := by omega
    Nonempty (RayClassGroup (ratFiniteModulus n hn) ≃* (ZMod n)ˣ ⧸ Subgroup.zpowers (-1)) ∧
    2 * Nat.card (RayClassGroup (ratFiniteModulus n hn)) = n.totient ∧
    ι.fieldRange = rayClassField (ratFiniteModulus n hn) ∧
    (4 < n → n % 4 ≠ 2 →
      abelianConductor ℚ (maximalRealSubfield F) = ratFiniteModulus n hn) := by
  intro hn
  have : NeZero n := ⟨hn⟩
  have : IsAbelianGalois ℚ F := IsCyclotomicExtension.isAbelianGalois {n} ℚ F
  have : IsCMField F := IsCyclotomicExtension.Rat.isCMField F ⟨n, Set.mem_singleton n, h2⟩
  have : NumberField (maximalRealSubfield F) := NumberField.of_subfield (maximalRealSubfield F)
  have : IsAbelianGalois ℚ (maximalRealSubfield F) :=
    IsAbelianGalois.tower_bot ℚ (maximalRealSubfield F) F
  have : IsUnramifiedAtInfinitePlaces ℚ (maximalRealSubfield F) := ⟨fun w ↦ by
    rw [InfinitePlace.isUnramified_iff]
    exact Or.inl (IsTotallyReal.isReal w)⟩
  -- Conductor of `F⁺/ℚ` divides `(n)·∞` and has empty infinite part, hence divides `(n)`.
  have hdvd_full : abelianConductor ℚ (maximalRealSubfield F) ∣ ratModulus n hn :=
    Modulus.dvd_trans
      (abelianConductor_dvd_abelianConductor (K := ℚ) (L := maximalRealSubfield F) (M := F))
      ((isAdmissibleModulus_iff_abelianConductor_dvd _).mp (isAdmissibleModulus_ratModulus n F))
  have hdvd_fin : abelianConductor ℚ (maximalRealSubfield F) ∣ ratFiniteModulus n hn := by
    rw [Modulus.dvd_iff, ratFiniteModulus_finitePart, ratFiniteModulus_infinitePart,
      abelianConductor_infinitePart_eq_empty_of_isUnramifiedAtInfinitePlaces]
    exact ⟨(Modulus.dvd_iff.mp hdvd_full).1, Finset.Subset.refl _⟩
  have hle : ι.fieldRange ≤ rayClassField (ratFiniteModulus n hn) :=
    (isAdmissibleModulus_iff_le_rayClassField (ratFiniteModulus n hn) ι).mp
      ((isAdmissibleModulus_iff_abelianConductor_dvd _).mpr hdvd_fin)
  -- Degree comparison: `2 * [F⁺ : ℚ] = [F : ℚ] = φ(n) = 2 * [ℚ_{(n)} : ℚ]`.
  have hdegF : Module.finrank ℚ F = n.totient :=
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat (by omega))
  have hdeg_plus : 2 * Module.finrank ℚ (maximalRealSubfield F) = n.totient := by
    rw [← hdegF, ← Module.finrank_mul_finrank ℚ (maximalRealSubfield F) F, mul_comm,
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield F) F]
  have hdeg_ray : 2 * Module.finrank ℚ (rayClassField (ratFiniteModulus n hn)) = n.totient := by
    rw [finrank_rayClassField]
    exact two_mul_card_rayClassGroup_ratFiniteModulus h2
  have hdeg_eq : Module.finrank ℚ ι.fieldRange =
      Module.finrank ℚ (rayClassField (ratFiniteModulus n hn)) := by
    rw [← ι.equivFieldRange.toLinearEquiv.finrank_eq]
    omega
  have heq : ι.fieldRange = rayClassField (ratFiniteModulus n hn) :=
    IntermediateField.eq_of_le_of_finrank_eq hle hdeg_eq
  refine ⟨⟨ratFiniteModulusEquivZMod n hn⟩, two_mul_card_rayClassGroup_ratFiniteModulus h2, heq,
    fun h4 hmod ↦ ?_⟩
  -- Conductor of `F⁺/ℚ` equals that of `rayClassField (ratFiniteModulus n hn)`, hence is the
  -- conductor of `⊥ ≤ RayClassGroup (ratFiniteModulus n hn)`.
  have hcond_eq : abelianConductor ℚ (maximalRealSubfield F) =
      Subgroup.rayClassConductor (⊥ : Subgroup (RayClassGroup (ratFiniteModulus n hn))) := by
    have h1 : abelianConductor ℚ (maximalRealSubfield F) =
        abelianConductor ℚ (rayClassField (ratFiniteModulus n hn)) :=
      abelianConductor_eq_of_algEquiv (ι.equivFieldRange.trans (IntermediateField.equivOfEq heq))
    rw [h1]
    exact abelianConductor_eq_rayClassConductor_bot_of_range_eq
      (range_ideleClassNormMap_rayClassField (ratFiniteModulus n hn))
  rw [hcond_eq]
  set 𝔣 := Subgroup.rayClassConductor (⊥ : Subgroup (RayClassGroup (ratFiniteModulus n hn)))
  have h𝔣_dvd : 𝔣 ∣ ratFiniteModulus n hn := Subgroup.rayClassConductor_dvd ⊥
  have hd : Ideal.absNorm 𝔣.finitePart ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.mpr 𝔣.finitePart_ne_bot
  set d := Ideal.absNorm 𝔣.finitePart
  have hdn : d ∣ n := by
    have := (Modulus.dvd_iff.mp h𝔣_dvd).1
    rw [ratFiniteModulus_finitePart, ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self 𝔣.finitePart,
      Ideal.span_singleton_dvd_span_singleton_iff_dvd,
      NumberField.RingOfIntegers.natCast_dvd_natCast] at this
    exact this
  have h𝔣_eq : 𝔣 = ratFiniteModulus d hd := Modulus.ext
    (by rw [ratFiniteModulus_finitePart, Rat.RingOfIntegers.ideal_span_absNorm_eq_self])
    (by rw [ratFiniteModulus_infinitePart]
        exact Finset.subset_empty.mp ((Modulus.dvd_iff.mp h𝔣_dvd).2))
  -- The transition map from `(n)` to `(d)` is injective and surjective, so their ray class
  -- groups have the same order.
  have hker : (classMap h𝔣_dvd).ker = ⊥ :=
    le_bot_iff.mp (Subgroup.ker_classMap_rayClassConductor_le ⊥)
  have hcard_eq : Nat.card (RayClassGroup (ratFiniteModulus n hn)) =
      Nat.card (RayClassGroup (ratFiniteModulus d hd)) := by
    have hbij : Function.Bijective (classMap h𝔣_dvd) :=
      ⟨(MonoidHom.ker_eq_bot_iff _).mp hker, classMap_surjective h𝔣_dvd⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij), h𝔣_eq]
  -- Since `n > 4` and `n ≢ 2 (mod 4)`, `φ(n) ≥ 4`, so `d > 2`, hence `φ(d) = φ(n)`, forcing `d = n`.
  have hφ4 : 4 ≤ n.totient := four_le_totient_of_four_lt h4 hmod
  have hd2 : 2 < d := by
    by_contra hle2
    push Not at hle2
    have hcard_d : Nat.card (RayClassGroup (ratFiniteModulus d hd)) = 1 := by
      have htot : d.totient = 1 := Nat.totient_eq_one_iff.mpr (by omega)
      have hsurj : Function.Surjective
          (classMap (ratFiniteModulus_dvd_ratModulus (n := d) (hn := hd))) :=
        classMap_surjective _
      have hle1 : Nat.card (RayClassGroup (ratFiniteModulus d hd)) ≤ 1 := by
        calc Nat.card (RayClassGroup (ratFiniteModulus d hd))
            ≤ Nat.card (RayClassGroup (ratModulus d hd)) :=
              Nat.card_le_card_of_surjective _ hsurj
          _ = d.totient := card_rayClassGroup_ratModulus hd
          _ = 1 := htot
      exact le_antisymm hle1 Nat.card_pos
    have h2n := two_mul_card_rayClassGroup_ratFiniteModulus (hn := hn) h2
    rw [hcard_eq, hcard_d, mul_one] at h2n
    omega
  have hφ_eq : d.totient = n.totient := by
    have h2d := two_mul_card_rayClassGroup_ratFiniteModulus (hn := hd) hd2
    have h2n := two_mul_card_rayClassGroup_ratFiniteModulus (hn := hn) h2
    omega
  rcases Nat.eq_or_eq_of_totient_eq_totient hdn hφ_eq with hdn' | hnd
  · exact h𝔣_eq.trans (Modulus.ext (by simp [hdn']) rfl)
  · have hodd : Odd d := Nat.not_even_iff_odd.mp fun heven ↦ by
      have := heven.eq_of_totient_eq_totient hdn hφ_eq
      omega
    obtain ⟨k, hk⟩ := hodd
    omega

end Marcus
