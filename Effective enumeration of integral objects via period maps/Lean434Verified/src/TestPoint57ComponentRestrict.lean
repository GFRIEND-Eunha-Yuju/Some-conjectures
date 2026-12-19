import OAI.NumberTheory.Transcendence.Geo.Resolution.Output
import OAI.NumberTheory.Transcendence.Geo.Smooth.Split
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! # Restricting the given resolution, without choosing another resolution

The underlying scheme is literally the inverse open. The boundary is pulled back
and split (so that no empty label is kept). The map over the restricted open is
still the base change of the original open immersion. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 5000
namespace Positive.Point57

variable {I X : Scheme.{0}}

private theorem restrict_range (i : I ⟶ X) (C : X.Opens) :
    range (i ∣_ C) = C.ι ⁻¹' range i := by
  simpa only [preimage_univ, image_univ] using
    Scheme.image_preimage_eq_of_isPullback (isPullback_morphismRestrict i C).flip Set.univ

/-- The parameter open remains dense after passage to any open subscheme. -/
theorem restrict_dense {i : I ⟶ X} (hd : DenseRange i) (C : X.Opens) :
    DenseRange (i ∣_ C) := by
  rw [DenseRange, restrict_range]
  exact (show Dense (range i) from hd).preimage C.ι.isOpenEmbedding.isOpenMap

variable {k : Type} [Field k] {π : X ⟶ Sp k} {i : I ⟶ X}
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    (hp : P.Resolves i π p) (C : X.Opens)

/-- `P.j` on the inverse open, using the actual domain of `i ∣_ C`. -/
private def restrictJ (hp : P.Resolves i π p) (C : X.Opens) :
    (i ⁻¹ᵁ C).toScheme ⟶ (p ⁻¹ᵁ C).toScheme :=
  IsOpenImmersion.lift (p ⁻¹ᵁ C).ι ((i ⁻¹ᵁ C).ι ≫ P.j) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨u,rfl⟩
    change p (P.j u.val) ∈ C
    rw [← Scheme.Hom.comp_apply, hp.comm]
    exact u.property)

include hp in
private theorem restrictJ_fac :
    restrictJ hp C ≫ (p ⁻¹ᵁ C).ι = (i ⁻¹ᵁ C).ι ≫ P.j :=
  IsOpenImmersion.lift_fac ..

include hp in
private theorem restrictJ_comm : restrictJ hp C ≫ (p ∣_ C) = i ∣_ C := by
  rw [← cancel_mono C.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    restrictJ_fac, Category.assoc, hp.comm, morphismRestrict_ι]

include hp in
private theorem restrictJ_range :
    range (restrictJ hp C) = (p ⁻¹ᵁ C).ι ⁻¹' range P.j := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, restrictJ_fac, Scheme.Hom.comp_apply]
    exact mem_range_self _
  · rintro ⟨u,hu⟩
    have h : u ∈ i ⁻¹ᵁ C := by
      change i u ∈ C
      rw [← hp.comm, Scheme.Hom.comp_apply, hu]
      exact y.property
    refine ⟨⟨u,h⟩,(p ⁻¹ᵁ C).ι.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun f : (i ⁻¹ᵁ C).toScheme ⟶ P.Y ↦ f ⟨u,h⟩) (restrictJ_fac hp C)).trans hu

/-- Only the SNC labels need to be chosen, not the scheme or the morphisms. -/
abbrev restrictModel (hp : P.Resolves i π p) (C : X.Opens) :
    Resolution.Model ((i ∣_ C) ≫ (C.ι ≫ π)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have : IsNoetherian P.Y := {}
  have := IsQuasiProjective.of_isImmersion (p ⁻¹ᵁ C).ι
  have := QuasiCompact.compactSpace_of_compactSpace (p ⁻¹ᵁ C).ι
  have : IsOpenImmersion (restrictJ hp C ≫ (p ⁻¹ᵁ C).ι) := by
    rw [restrictJ_fac]; infer_instance
  have := IsOpenImmersion.of_comp (restrictJ hp C) (p ⁻¹ᵁ C).ι
  let split := (P.snc.precomp (p ⁻¹ᵁ C).ι).split
  let data := split.choose_spec.choose_spec.choose_spec
  exact {
    Y := (p ⁻¹ᵁ C).toScheme
    π := (p ⁻¹ᵁ C).ι ≫ P.π
    j := restrictJ hp C
    «over» := by
      rw [← Category.assoc, restrictJ_fac, Category.assoc, P.over, ← Category.assoc (i ∣_ C),
        morphismRestrict_ι, Category.assoc]
    dense := by
      rw [DenseRange, restrictJ_range]
      exact (show Dense (range P.j) from P.dense).preimage (p ⁻¹ᵁ C).ι.isOpenEmbedding.isOpenMap
    n := split.choose
    V := split.choose_spec.choose
    snc := data.1
    irreducible := data.2.1
    range := fun y ↦ by
      rw [restrictJ_range, Set.mem_preimage, P.range, ← data.2.2.forall_notMem]
      simp only [Scheme.IdealSheafData.support_comap]
      rfl }

/-- Both arrows in the original resolution square are just restricted. -/
theorem restrictModel_j (hp : P.Resolves i π p) (C : X.Opens) :
    (restrictModel hp C).j ≫ (p ⁻¹ᵁ C).ι = (i ⁻¹ᵁ C).ι ≫ P.j := restrictJ_fac hp C

/-- Includes the entire inverse image and the Cartesian square required by `Resolves`. -/
theorem restrict_resolves [IsOpenImmersion i] (hp : P.Resolves i π p) (C : X.Opens) :
    (restrictModel hp C).Resolves (i ∣_ C) (C.ι ≫ π) (p ∣_ C) := by
  have : IsProjective (p ∣_ C) := MorphismProperty.of_isPullback (P := @IsProjective)
    (isPullback_morphismRestrict p C).flip hp.projective
  refine (restrictModel hp C).resolves_of ?_ (restrictJ_comm hp C) ?_
  · change (p ∣_ C) ≫ C.ι ≫ π = (p ⁻¹ᵁ C).ι ≫ P.π
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hp.over]
  · change (p ∣_ C) ⁻¹' range (i ∣_ C) ⊆ range (restrictJ hp C)
    rw [restrictJ_range, ← hp.preimage, restrict_range]
    intro y hy
    change C.ι ((p ∣_ C) y) ∈ range i at hy
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι] at hy
    exact hy

#print axioms restrict_dense
#print axioms restrictModel
#print axioms restrictModel_j
#print axioms restrict_resolves
end Positive.Point57
