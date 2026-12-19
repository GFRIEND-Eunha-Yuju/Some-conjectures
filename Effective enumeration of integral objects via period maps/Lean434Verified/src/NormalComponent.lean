import NormalizationAtlas

/-! # A minimal positive-dimensional part over the original atlas

The open and closed immersion, its positivity, and the two Cartesian
squares are constructed from the normalization action. Minimality is
relative to saturation, not to the topology of the object scheme alone.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.PathGeneration
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S B : Scheme.{0}} {D : Atlas S} {A : Atlas B} {W : SchFT ℂ}

/-- A component of an atlas, selected before taking a quotient. -/
structure Part (J : ComplexAtlas A) where
  X : SchFT ℂ
  e : X ⟶ J.obj
  op : IsOpenImmersion e.hom
  cl : IsClosedImmersion e.hom
  sat : A.s ⁻¹' Set.range e.hom = A.t ⁻¹' Set.range e.hom
  pos : 0 < topologicalKrullDim X.X
  minimal : ∀ Y : Set A.U, IsClopen Y → (∀ r : A.R, A.s r ∈ Y ↔ A.t r ∈ Y) →
    Y ⊆ Set.range e.hom → Y.Nonempty → Y = Set.range e.hom

attribute [instance] Part.op Part.cl

/-- Existence uses Noetherianity and a point above a strict specialization. -/
theorem exists_part (J : ComplexAtlas A) (hd : 0 < topologicalKrullDim A.U) : Nonempty (Part J) := by
  obtain ⟨V,_,_,hc,hs,_,hp,hm⟩ := exists_positive_saturated_part J hd
  have : IsSFT J.base := J.objFT
  have : IsSFT (V.ι ≫ J.base) := by constructor
  let X : SchFT ℂ := ⟨_,V.ι ≫ J.base⟩
  let e : X ⟶ J.obj := ⟨V.ι,rfl⟩
  have hr : Set.range e.hom = (V : Set A.U) := V.range_ι
  refine ⟨⟨X,e,inferInstanceAs (IsOpenImmersion V.ι),hc,?_,hp,?_⟩⟩
  · rw [hr]
    exact Set.ext hs
  · rw [hr]; exact hm

namespace Part
variable {J : ComplexAtlas A} (C : Part J)
abbrev atlas := RestrictedAtlas.atlas J C.e C.sat
abbrev complex := RestrictedAtlas.complex J C.e C.sat
abbrev map := RestrictedAtlas.map J C.e C.sat
abbrev inc : C.complex.obj ⟶ J.obj := C.e

theorem target {l : A.R ⟶ D.R} {b : A.U ⟶ D.U} (pb : IsPullback l A.t D.t b) :
    IsPullback (C.map ≫ l) C.atlas.t D.t (C.e.hom ≫ b) :=
  (RestrictedAtlas.target J C.e C.sat).paste_horiz pb

theorem source {l : A.R ⟶ D.R} {b : A.U ⟶ D.U} (pb : IsPullback l A.s D.s b) :
    IsPullback (C.map ≫ l) C.atlas.s D.s (C.e.hom ≫ b) :=
  (RestrictedAtlas.source_isPullback J C.e C.sat).paste_horiz pb
end Part

/-- The comparison squares over the original atlas after restriction. -/
theorem selected_component [S.IsSeparated] (U : W.X.Opens) [QuasiCompact U.ι]
    [IsFinite U.ι.fromNormalization] [IsDominant U.ι] (hd : 0 < topologicalKrullDim W.X)
    (hn : nnNormal U.ι.normalization) (a : W.X ⟶ D.U) [Mono (prod.lift W.π a)]
    (h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization)
    (hb : h ≫ U.ι.fromNormalization ≫ W.π =
      pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π)
    (hs : h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s) :
    ∃ (R : Atlas (Sp ℂ)) (J : ComplexAtlas R) (e : J.obj ⟶ normScheme W U)
      (l : R.R ⟶ D.R), IsOpenImmersion e.hom ∧ IsClosedImmersion e.hom ∧
      0 < topologicalKrullDim R.U ∧
      IsPullback l R.t D.t ((e ≫ normMap W U).hom ≫ a) ∧
      IsPullback l R.s D.s ((e ≫ normMap W U).hom ≫ a) := by
  have : AlgebraicGeometry.IsReduced U.ι.normalization := by
    refine @isReduced_of_isReduced_stalk _ fun x => ?_
    have : IsDomain (U.ι.normalization.presheaf.stalk x) := (hn x).1
    infer_instance
  obtain ⟨C⟩ := exists_part (NormAction.complex D U a h hb hs) (positive_normalization U hd)
  refine ⟨C.atlas,C.complex,C.inc,C.map ≫ NormAction.map D U a h hb hs,C.op,C.cl,C.pos,?_,?_⟩
  · have ht := C.target (NormAction.target D U a h hb hs)
    rw [← Category.assoc] at ht
    exact ht
  · have ht := C.source (NormAction.source D U a h hb hs)
    rw [← Category.assoc] at ht
    exact ht

#print axioms exists_part
#print axioms selected_component
end Positive.Active
end
