module

public import AtiyahMacdonald.Chapter03Zero
public import AtiyahMacdonald.Chapter03Images
public import Mathlib.Topology.Spectral.ConstructibleTopology

/-! # Constructible topology (Exercises 27–30) -/

public section

namespace AtiyahMacdonald.Chapter03

open PrimeSpectrum TopologicalSpace Chapter02.Exercises.Family
open scoped Topology

universe u

variable {R : Type u} [CommRing R]

@[instance_reducible] def patch (R : Type*) [CommRing R] : TopologicalSpace (PrimeSpectrum R) :=
  generateFrom {s | ∃ a : R, s = basicOpen a ∨ s = (basicOpen a : Set (PrimeSpectrum R))ᶜ}

theorem patchClopen (a : R) : IsClopen[patch R] (basicOpen a : Set (PrimeSpectrum R)) := by
  let := patch R
  exact ⟨⟨GenerateOpen.basic _ ⟨a, Or.inr rfl⟩⟩, GenerateOpen.basic _ ⟨a, Or.inl rfl⟩⟩

theorem patchFiner (R : Type*) [CommRing R] : patch R ≤ zariskiTopology := by
  rw [isTopologicalBasis_basic_opens.eq_generateFrom]
  apply le_generateFrom
  rintro _ ⟨a, rfl⟩
  exact (patchClopen a).2

theorem patchCompact (R : Type*) [CommRing R] : @CompactSpace _ (patch R) := by
  have h : constructibleTopology (PrimeSpectrum R) ≤ patch R := by
    apply le_generateFrom
    rintro _ ⟨a, rfl | rfl⟩
    · exact (isCompact_basicOpen a).isOpen_constructibleTopology_of_isOpen (basicOpen a).isOpen
    · exact @IsClosed.isOpen_compl _ (constructibleTopology (PrimeSpectrum R)) _
        ((isCompact_basicOpen a).isClosed_constructibleTopology_of_isOpen (basicOpen a).isOpen)
  have hc : Continuous[_, patch R] (WithTopology.ofTopology (t := constructibleTopology (PrimeSpectrum R))) := by
    apply continuous_def.mpr
    intro s hs
    exact (WithConstructibleTopology.isOpen_iff).mpr (h s hs)
  exact @Function.Surjective.compactSpace _ _ _ (patch R) _ hc
    (compactSpace_withConstructibleTopology (X := PrimeSpectrum R))
    (fun x => ⟨WithTopology.toTopology _ x, rfl⟩)

theorem patchSeparated (R : Type*) [CommRing R] : @TotallySeparatedSpace _ (patch R) := by
  let := patch R
  apply totallySeparatedSpace_iff_exists_isClopen.mpr
  intro x y h
  by_contra hn
  apply h
  apply PrimeSpectrum.ext
  ext a
  constructor
  · intro ha
    by_contra hb
    exact hn ⟨_, (patchClopen a).compl, not_not_intro ha, not_not_intro hb⟩
  · intro ha
    by_contra hb
    exact hn ⟨_, patchClopen a, hb, not_not_intro ha⟩

theorem patchHausdorff (R : Type*) [CommRing R] : @T2Space _ (patch R) :=
  @TotallySeparatedSpace.t2Space _ (patch R) (patchSeparated R)

theorem exercise29 {S : Type*} [CommRing S] (f : R →+* S) :
    Continuous[patch S, patch R] (comap f) ∧
    @IsClosedMap _ _ (patch S) (patch R) (comap f) := by
  let := patch R
  let := patch S
  have hc : Continuous[patch S, patch R] (comap f) := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨a, rfl | rfl⟩
    · exact (patchClopen (f a)).isOpen
    · exact (patchClopen (f a)).isClosed.isOpen_compl
  exact ⟨hc, @Continuous.isClosedMap _ _ _ _ (patchCompact S) (patchHausdorff R) _ hc⟩

/-- One universe suffices to witness every closed set. -/
def SpectralImage (s : Set (PrimeSpectrum R)) : Prop :=
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B), Set.range (comap (algebraMap R B)) = s

theorem imageInter {ι : Type u} (s : ι → Set (PrimeSpectrum R))
    (h : ∀ i, SpectralImage (s i)) : SpectralImage (⋂ i, s i) := by
  unfold SpectralImage at h
  choose B b a ha using h
  exact ⟨Product R B, inferInstance, inferInstance,
    (exercise27Tensor R B).trans (congrArg Set.iInter (funext ha))⟩

theorem imageUnion (s t : Set (PrimeSpectrum R)) (hs : SpectralImage s)
    (ht : SpectralImage t) : SpectralImage (s ∪ t) := by
  let U := fun i : Bool => if i then s else t
  have h : ∀ i, SpectralImage (U i) := by rintro (_ | _) <;> assumption
  unfold SpectralImage at h
  choose B b a ha using h
  refine ⟨∀ i, B i, inferInstance, inferInstance,
    (exercise27Product R B).trans ((congrArg Set.iUnion (funext ha)).trans ?_)⟩
  ext; simp [U, Bool.exists_bool, or_comm]

theorem imageOfClosed {s : Set (PrimeSpectrum R)} (hs : IsClosed s) : SpectralImage s := by
  obtain ⟨t, rfl⟩ := (isClosed_iff_zeroLocus _).mp hs
  refine ⟨R ⧸ Ideal.span t, inferInstance, inferInstance, ?_⟩
  rw [Ideal.Quotient.algebraMap_eq, range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, zeroLocus_span]

theorem imageOfOpenCompl {s : Set (PrimeSpectrum R)} (hs : IsOpen[patch R] s) :
    SpectralImage sᶜ := by
  change GenerateOpen _ s at hs
  induction hs with
  | basic _ h =>
    obtain ⟨a, rfl | rfl⟩ := h
    · exact imageOfClosed (basicOpen a).isOpen.isClosed_compl
    · rw [compl_compl]
      exact ⟨Localization.Away a, inferInstance, inferInstance, localization_away_comap_range _ a⟩
  | univ => exact imageOfClosed isOpen_univ.isClosed_compl
  | inter s t _ _ hs ht =>
    rw [Set.compl_inter]
    exact imageUnion _ _ hs ht
  | sUnion S _ ih =>
    have e : (⋃₀ S)ᶜ = ⋂ s : S, s.valᶜ := by ext; simp
    rw [e]
    exact imageInter _ fun i => ih i.val i.property

theorem exercise28 (s : Set (PrimeSpectrum R)) :
    IsClosed[patch R] s ↔ SpectralImage s := by
  constructor
  · intro h
    simpa using imageOfOpenCompl h.isOpen_compl
  · rintro ⟨B, _, _, rfl⟩
    rw [← Set.image_univ]
    exact (exercise29 _).2 _ (@isClosed_univ _ (patch B))

theorem exercise28Identity (t : TopologicalSpace (PrimeSpectrum R))
    (ht : ∀ s, IsClosed[t] s ↔ SpectralImage s) :
    @IsHomeomorph _ _ t (patch R) id := by
  have he : t = patch R := by
    apply TopologicalSpace.ext
    funext s
    apply propext
    exact (@isClosed_compl_iff _ t s).symm.trans
      ((ht _).trans ((exercise28 _).symm.trans (@isClosed_compl_iff _ (patch R) s)))
  subst t
  let := patch R
  exact (Homeomorph.refl _).isHomeomorph

theorem patchDisconnected (R : Type*) [CommRing R] :
    @TotallyDisconnectedSpace _ (patch R) := by
  let := patch R
  have := patchSeparated R
  infer_instance

theorem exercise30 (R : Type*) [CommRing R] :
    patch R = zariskiTopology ↔ Chapter02.Exercises.AbsolutelyFlat (R ⧸ nilradical R) := by
  have e : T2Space (PrimeSpectrum R) ↔ Chapter02.Exercises.AbsolutelyFlat (R ⧸ nilradical R) :=
    (exercise11 R).out 4 1
  rw [← e]
  constructor
  · intro h
    exact t2Space_antitone h.ge (patchHausdorff R)
  · intro h
    refine le_antisymm (patchFiner R) (le_generateFrom ?_)
    rintro _ ⟨a, rfl | rfl⟩
    · exact (basicOpen a).isOpen
    · exact (isCompact_basicOpen a).isClosed.isOpen_compl

end AtiyahMacdonald.Chapter03
