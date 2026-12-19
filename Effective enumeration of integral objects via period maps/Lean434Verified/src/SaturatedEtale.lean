import MinimalPart
import GenericEtale
import ComponentLaws

noncomputable section
open Set Topology TopologicalSpace AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S : Scheme.{0}} {A : Atlas S} {J : ComplexAtlas A}

open TensorProduct

private theorem descend_flat (R B T : Type) [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    [Module.FaithfullyFlat B T] [Module.Flat R T] : Module.Flat R B := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  change Function.Injective (f.baseChange B)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective B T]
  let u := AlgebraTensorModule.cancelBaseChange R B B T N
  let v := AlgebraTensorModule.cancelBaseChange R B B T P
  have e : (f.baseChange B).lTensor T =
      v.symm.toLinearMap ∘ₗ ((f.baseChange T).restrictScalars B) ∘ₗ u.toLinearMap := by
    ext x y
    simp [u, v]
  rw [e]
  exact v.symm.injective.comp ((Module.Flat.lTensor_preserves_injective_linearMap
    (M := T) f hf).comp u.injective)

private theorem descend_unramified (R B T : Type) [CommRing R] [CommRing B] [CommRing T]
    [Algebra R B] [Algebra B T] [Algebra R T] [IsScalarTower R B T]
    [Module.FaithfullyFlat B T] [Algebra.FormallyEtale B T] [Algebra.FormallyEtale R T] :
    Algebra.FormallyUnramified R B := by
  constructor
  apply (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right B T).mp
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R B T).injective.subsingleton

private theorem descend_stalk {R B T : Type} [CommRing R] [CommRing B] [CommRing T]
    [IsLocalRing B] [IsLocalRing T] (a : R →+* B) (b : B →+* T) [IsLocalHom b]
    (hb : b.Flat) (he : b.FormallyEtale) (hf : (b.comp a).Flat)
    (hc : (b.comp a).FormallyEtale) : a.Flat ∧ a.FormallyUnramified := by
  let := a.toAlgebra
  let := b.toAlgebra
  let := (b.comp a).toAlgebra
  have : IsScalarTower R B T := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.FaithfullyFlat B T :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ hb ‹IsLocalHom b›
  have : Module.Flat R T := hf
  have : Algebra.FormallyEtale B T := he
  have : Algebra.FormallyEtale R T := hc
  exact ⟨descend_flat R B T, descend_unramified R B T⟩

section Descent
variable {X Y Z : Scheme.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {x : X}

private theorem descend_at (hf : f.EtaleAt x) (h : (f ≫ g).EtaleAt x) :
    (g.mapOs (f x)).Flat ∧ (g.mapOs (f x)).FormallyUnramified := by
  have he := h.formal
  have hflat := h.smoothAt.flat
  rw [Scheme.Hom.comp_mapOs] at he hflat
  exact descend_stalk _ _ hf.smoothAt.flat hf.formal hflat he

/-- Cancel an étale cover on the source. Local finite presentation is
required only for the map that is to be proved étale. -/
theorem etale_of_precomp (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [Surjective f]
    [LocallyOfFinitePresentation g] [Etale (f ≫ g)] : Etale g := by
  have h (y : Y) : (g.mapOs y).Flat ∧ (g.mapOs y).FormallyUnramified := by
    obtain ⟨x, rfl⟩ := f.surjective y
    exact descend_at (f.etaleAt x) ((f ≫ g).etaleAt x)
  exact Etale.iff_flat_and_formallyUnramified.mpr
    ⟨Flat.of_stalkMap _ fun y ↦ (h y).1,
      Scheme.Hom.formallyUnramified_iff_forall_mapOs.mpr fun y ↦ (h y).2, inferInstance⟩

/-- Pointwise cancellation. No surjectivity is needed. We take the open
image of the common étale neighbourhood and descend at each of its points. -/
theorem etaleAt_of_precomp (hf : f.EtaleAt x) (h : (f ≫ g).EtaleAt x)
    (hp : g.FPAt (f x)) : g.EtaleAt (f x) := by
  obtain ⟨U, hx, hu⟩ := hf.nhds
  let L := (f ≫ g).etaleLocus
  let V : Y.Opens := ⟨(U.ι ≫ f) '' (U.ι ⁻¹' (L : Set X)),
    (U.ι ≫ f).isOpenMap _ (L.isOpen.preimage U.ι.continuous)⟩
  have hxV : f x ∈ V := ⟨⟨x,hx⟩, h, rfl⟩
  obtain ⟨W, hWV, hxW, hW⟩ := hp.shrink hxV
  have hw (y : W) : (g.mapOs (W.ι y)).Flat ∧ (g.mapOs (W.ι y)).FormallyUnramified := by
    obtain ⟨z,hz,e⟩ := hWV y.property
    rw [W.ι_apply, ← e]
    exact descend_at (f := f) (g := g) (x := U.ι z) ((U.ι ≫ f).etaleAt z).of_open hz
  have he : Etale (W.ι ≫ g) := by
    apply Etale.iff_flat_and_formallyUnramified.mpr
    refine ⟨Flat.of_stalkMap _ fun y ↦ ?_,
      Scheme.Hom.formallyUnramified_iff_forall_mapOs.mpr fun y ↦ ?_, hW⟩
    · change ((W.ι ≫ g).mapOs y).Flat
      rw [Scheme.Hom.comp_mapOs]
      exact (hw y).1.comp (W.ι.etaleAt y).smoothAt.flat
    · rw [Scheme.Hom.comp_mapOs]
      exact (hw y).2.comp (W.ι.etaleAt y).formal.formallyUnramified
  exact ((W.ι ≫ g).etaleAt ⟨f x,hxW⟩).of_open
end Descent

/-- The actual one-step saturation of an open by the arrows of `A`. -/
def saturateOpen (A : Atlas S) (V : A.U.Opens) : A.U.Opens :=
  ⟨A.t '' (A.s ⁻¹' (V : Set A.U)), A.t.isOpenMap _ (V.isOpen.preimage A.s.continuous)⟩

theorem le_saturateOpen (A : Atlas S) (V : A.U.Opens) : V ≤ saturateOpen A V := by
  intro x hx
  refine ⟨A.unit x, ?_, ?_⟩
  · change A.s (A.unit x) ∈ V
    rwa [← Scheme.Hom.comp_apply, A.unit_s]
  · rw [← Scheme.Hom.comp_apply, A.unit_t]
    rfl

/-- The endpoint equations suffice. A point of the pullback of the two
arrows supplies their composite, even over non-closed points. -/
theorem saturateOpen_saturated (A : Atlas S) (V : A.U.Opens) :
    ∀ r : A.R, A.s r ∈ saturateOpen A V ↔ A.t r ∈ saturateOpen A V := by
  have forward (r : A.R) (hr : A.s r ∈ saturateOpen A V) : A.t r ∈ saturateOpen A V := by
    obtain ⟨q,hq,e⟩ := hr
    obtain ⟨z,hz,hz'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := A.t) (g := A.s) q r e
    refine ⟨A.mul z, ?_, ?_⟩
    · change A.s (A.mul z) ∈ V
      rw [← Scheme.Hom.comp_apply, A.mul_s, Scheme.Hom.comp_apply, hz]
      exact hq
    · rw [← Scheme.Hom.comp_apply, A.mul_t, Scheme.Hom.comp_apply, hz']
  intro r
  refine ⟨forward r, fun hr ↦ ?_⟩
  have hs : A.s (A.inv r) = A.t r := by rw [← Scheme.Hom.comp_apply, A.inv_s]
  have ht : A.t (A.inv r) = A.s r := by rw [← Scheme.Hom.comp_apply, A.inv_t]
  rw [← ht]
  exact forward _ (by rwa [hs])

/-- Minimal even among arbitrary saturated subsets. -/
theorem saturateOpen_minimal (A : Atlas S) (V : A.U.Opens) {W : Set A.U}
    (h : (V : Set A.U) ⊆ W) (hs : ∀ r : A.R, A.s r ∈ W ↔ A.t r ∈ W) :
    (saturateOpen A V : Set A.U) ⊆ W := by
  rintro _ ⟨r,hr,rfl⟩
  exact (hs r).mp (h hr)

/-- The entire étale locus is invariant under the two étale endpoints. -/
theorem etaleLocus_saturated (A : Atlas S) {Z : Scheme.{0}} (c : A.U ⟶ Z)
    [LocallyOfFinitePresentation c] (hover : A.s ≫ c = A.t ≫ c) (r : A.R) :
    A.s r ∈ c.etaleLocus ↔ A.t r ∈ c.etaleLocus := by
  have cancel (f : A.R ⟶ A.U) [Etale f] :
      f r ∈ c.etaleLocus ↔ (f ≫ c).EtaleAt r :=
    ⟨(f.etaleAt r).comp, fun h ↦ etaleAt_of_precomp (f.etaleAt r) h (c.fpAt _)⟩
  rw [cancel A.s, cancel A.t, hover]

theorem etale_saturateOpen (A : Atlas S) {Z : Scheme.{0}} (c : A.U ⟶ Z)
    [LocallyOfFinitePresentation c] (hover : A.s ≫ c = A.t ≫ c)
    (V : A.U.Opens) (he : Etale (V.ι ≫ c)) : Etale ((saturateOpen A V).ι ≫ c) := by
  apply (c.le_etaleLocus_iff _).mp
  exact saturateOpen_minimal A V ((c.le_etaleLocus_iff _).mpr he)
    (etaleLocus_saturated A c hover)

/-- On a saturated-connected atlas with domain stalks every nonempty open
has dense saturation. -/
theorem SaturatedConnected.dominant_saturateOpen (hc : SaturatedConnected J)
    (hd : ∀ x : A.U, IsDomain (A.U.Os x)) (V : A.U.Opens) (hne : (V : Set A.U).Nonempty) :
    IsDominant (saturateOpen A V).ι := by
  rw [isDominant_iff, DenseRange, (saturateOpen A V).range_ι]
  exact hc.dense_of_isOpen hd (saturateOpen A V).isOpen (hne.mono (le_saturateOpen A V))
    (saturateOpen_saturated A V)

namespace SaturatedConnected
variable (hc : SaturatedConnected J)
include hc

/-- A nonempty étale open on a complex node gives an explicit dense étale
open containing it, saturated for the given source and target maps. -/
theorem dense_etale_saturation (hd : ∀ x : A.U, IsDomain (A.U.Os x))
    {Z : SchFT ℂ} (c : J.obj ⟶ Z) (hover : A.s ≫ c.hom = A.t ≫ c.hom)
    (V : A.U.Opens) (hne : (V : Set A.U).Nonempty) (he : Etale (V.ι ≫ c.hom)) :
    V ≤ saturateOpen A V ∧ IsDominant (saturateOpen A V).ι ∧
      Etale ((saturateOpen A V).ι ≫ c.hom) ∧
      (∀ r : A.R, A.s r ∈ saturateOpen A V ↔ A.t r ∈ saturateOpen A V) := by
  have : LocallyOfFinitePresentation c.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  exact ⟨le_saturateOpen A V, hc.dominant_saturateOpen hd V hne,
    etale_saturateOpen A c.hom hover V he, saturateOpen_saturated A V⟩

/-- Equivalently, the maximal étale locus is dense as soon as it contains
one nonempty open. -/
theorem dominant_etaleLocus_of_open (hd : ∀ x : A.U, IsDomain (A.U.Os x))
    {Z : SchFT ℂ} (c : J.obj ⟶ Z) (hover : A.s ≫ c.hom = A.t ≫ c.hom)
    (V : A.U.Opens) (hne : (V : Set A.U).Nonempty) (he : Etale (V.ι ≫ c.hom)) :
    IsDominant c.hom.etaleLocus.ι := by
  have : LocallyOfFinitePresentation c.hom :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  rw [isDominant_iff, DenseRange, c.hom.etaleLocus.range_ι]
  exact hc.dense_of_isOpen hd c.hom.etaleLocus.isOpen
    (hne.mono ((c.hom.le_etaleLocus_iff V).mpr he)) (etaleLocus_saturated A c.hom hover)

/-- Generic étaleness and saturation together need only dominance of the
whole map. In particular the components need not be treated separately. -/
theorem dominant_etaleLocus (hn : nnNormal A.U) {Z : SchFT ℂ}
    [AlgebraicGeometry.IsReduced Z.X] (c : J.obj ⟶ Z) [IsDominant c.hom]
    [LocallyQuasiFinite c.hom] (hover : A.s ≫ c.hom = A.t ≫ c.hom) :
    IsDominant c.hom.etaleLocus.ι := by
  have : AlgebraicGeometry.IsIntegral Z.X := hc.integral_coarse hn c.hom hover
  have : AlgebraicGeometry.IsReduced J.obj.X := by
    refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
    have : IsDomain (A.U.presheaf.stalk x) := (hn x).1
    infer_instance
  obtain ⟨V,hne,he⟩ := c.exists_nonempty_etale_open
  exact hc.dominant_etaleLocus_of_open (fun x ↦ (hn x).1) c hover V hne he

/-- A locally quasi-finite coequalizer already supplies dominance and
integrality. -/
theorem dominant_etaleLocus_of_coequalizer (hn : nnNormal A.U) {Z : SchFT ℂ}
    (c : J.obj ⟶ Z) [LocallyQuasiFinite c.hom] (h : J.src ≫ c = J.tgt ≫ c)
    (hq : IsColimit (Cofork.ofπ c h)) : IsDominant c.hom.etaleLocus.ι := by
  have := schemeDominant_of_coequalizer c h hq
  have := hc.integral_of_coequalizer hn c h hq
  exact hc.dominant_etaleLocus hn c (congrArg (fun b : J.arr ⟶ Z ↦ b.hom) h)
end SaturatedConnected

#print axioms SaturatedConnected.dense_etale_saturation
#print axioms SaturatedConnected.dominant_etaleLocus_of_coequalizer
end Positive.Active
end
