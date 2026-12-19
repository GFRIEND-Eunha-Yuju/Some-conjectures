import TestComponent54Place
import TestSplit54Node
import TestComponent52Apply

/-! # Actual diagram over a finite extension of the field of definition
Resolve the ambient reduced atlas only. The arithmetic groupoid acts on the
refinement, not on the chosen resolution. Normalize the strict transform of
the node to get the comparison map to the smooth scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
open Q478.Res.Glue Q478.Cover
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open AtlasAction AtlasAction.ArithmeticStage
variable {S X Z : Scheme.{0}} {D : Atlas S} {K : IntermediateField ℚ ℂ}
  [NumberField K] [GroupoidLaws D] [QuasiCompact D.t]
  {b : Sp K ⟶ S} {a : X ⟶ D.U} {π : X ⟶ Sp K} [LocallyOfFiniteType π] [IsAffineHom π]
  [AlgebraicGeometry.IsReduced X] {B : AtlasAction D a π}
  {c : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z] [IsAffineHom z]
  [AlgebraicGeometry.IsReduced Z] {A : AtlasAction D c z}

/-- A single choice of field suffices for both the modification and the
smooth comparison. Connectedness is only used *before* this extension. -/
theorem ambient_diagram (e : π ≫ b = a ≫ D.p) {i : Z ⟶ X} [IsClosedImmersion i]
    (hi : A.Equivariant B i) (w : i ≫ π = z) (hc : A.SaturatedConnected)
    (pos : 0 < topologicalKrullDim Z) (hf : (closedPoints X \ (π.smoothLocus : Set X)).Finite) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F)
      (W : Scheme.{0}) (v : W ⟶ Z) (y : W ⟶ Sp F) (_ : LocallyOfFiniteType y)
      (s : IsPullback v y z (Sp.map (IntermediateField.inclusion h).toRingHom))
      (O : W.Opens) (N : Scheme.{0}) (q : N ⟶ W) (H : AtlasAction D (q ≫ v ≫ c) (q ≫ y))
      (Y : Scheme.{0}) (σ : Y ⟶ Sp F) (f : Y ⟶ D.U) (m : N ⟶ Y),
      O ≤ y.smoothLocus ∧ Dense (O : Set W) ∧ (A.baseChange s).Saturated O ∧
      nnNormal N ∧ IsProjective q ∧ IsIso (q ∣_ O) ∧ Dense ((q ⁻¹ᵁ O : N.Opens) : Set N) ∧
      H.Equivariant (A.baseChange s) q ∧ Smooth σ ∧
      σ ≫ Sp.map (IntermediateField.inclusion h).toRingHom ≫ b = f ≫ D.p ∧
      m ≫ σ = q ≫ y ∧ m ≫ f = q ≫ v ≫ c := by
  have : IsSFT z := {}
  have := LocallyOfFiniteType.jacobsonSpace π
  have ds := dense_node_preimage hc pos i _ hf
  obtain ⟨F,hF,h,res⟩ := arithmetic_resolution B e hf
  let j := Sp.map (IntermediateField.inclusion h).toRingHom
  let u := pullback.fst π j
  let t := pullback.snd π j
  have sx : IsPullback u t π j := IsPullback.of_hasPullback π j
  let l := pullback.snd i u
  let v := pullback.fst i u
  let y := l ≫ t
  have si : IsPullback v l i u := IsPullback.of_hasPullback i u
  have s : IsPullback v y z j := by rw [← w]; exact si.paste_vert sx
  have := isReduced_field_baseChange s
  have : IsAffineHom y := MorphismProperty.of_isPullback (P := @IsAffineHom) s inferInstance
  have := isAffine_of_isAffineHom y
  have equiv : (A.baseChange s).Equivariant (B.baseChange sx) l := by
    intro P r x x' hx
    apply (B.carries_baseChange_iff sx).mpr
    constructor
    · simpa only [Category.assoc,si.w] using hi (A.baseChange_equivariant s hx)
    · simpa only [Category.assoc] using ((A.baseChange s).ends hx).2.2
  have d : Dense ((l ⁻¹ᵁ t.smoothLocus : (pullback i u).Opens) : Set (pullback i u : Scheme.{0})) := by
    rw [← smoothLocus_field_pullback sx,← Scheme.Hom.comp_preimage,← si.w,Scheme.Hom.comp_preimage]
    exact modification_dense_baseChange (O := i ⁻¹ᵁ π.smoothLocus) s ds
  obtain ⟨P,p,L,k,hp,_,_,hk⟩ := res u t sx
  obtain ⟨do',so,N,q,g,H,hn,pr,_,_,iso,dq,_,_,sq,hq,_⟩ :=
    Split54.node_strict_transform L.eqv equiv (IsolatedCentre.smooth_open (B.baseChange sx)) d
  refine ⟨F,hF,h,_,v,y,inferInstance,s,_,N,q,H,P.Y,P.π,p ≫ u ≫ a,g ≫ k,
    inf_le_right,do',so,hn,pr,iso,dq,hq,inferInstance,?_,?_,?_⟩
  · rw [← hp.over,Category.assoc,← Category.assoc t,← sx.w,Category.assoc,e]
    simp only [Category.assoc]
  · rw [← hp.over,Category.assoc,← Category.assoc k,hk,← Category.assoc,sq,Category.assoc]
  · rw [Category.assoc,← Category.assoc k,hk,← Category.assoc,sq,Category.assoc,
      ← Category.assoc l,← si.w,Category.assoc,hi.anchor]

#print axioms ambient_diagram
end Positive.Whole.Component52
end
