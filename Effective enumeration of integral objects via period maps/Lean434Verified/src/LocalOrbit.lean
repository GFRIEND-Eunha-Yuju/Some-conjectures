import ComponentLaws
import MinimalPart

/-! # A coarse chart only on a nonempty saturated open (§4.2)

No morphism to a scheme on the complement is used. Invariance on the
restricted relation gives density, irreducibility, and the algebraic action.
The orbit test for the analytic window is only on complex rational points.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive Positive.PathGeneration
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O T : SchFT ℂ}

/-- A quotient on an open subatlas. The first two conditions involve only
that open. In the second condition the equality is scheme-theoretic. -/
structure LocalOrbit (J : ComplexAtlas R) (v : T ⟶ J.obj) (g : T ⟶ O) : Prop where
  sat : ∀ r : R.R, R.s r ∈ range v.hom ↔ R.t r ∈ range v.hom
  inv : ∀ {Y : Scheme.{0}} (r : Y ⟶ R.R) (x y : Y ⟶ T.X),
    r ≫ R.s = x ≫ v.hom → r ≫ R.t = y ≫ v.hom → x ≫ g.hom = y ≫ g.hom
  orbit : ∀ x y : T.ratPt, g.pt x = g.pt y →
    ∃ r, J.source r = v.pt x ∧ J.target r = v.pt y

namespace LocalOrbit
variable {v : T ⟶ J.obj} {g : T ⟶ O} (Q : LocalOrbit J v g)
include Q

/-- Lift the source across the open immersion using saturation. -/
theorem action [IsOpenImmersion v.hom] : HasAction R v.hom g.hom := by
  let r := pullback.fst R.t v.hom
  let y := pullback.snd R.t v.hom
  have ht : r ≫ R.t = y ≫ v.hom := pullback.condition
  have hr : range (r ≫ R.s) ⊆ range v.hom := by
    rintro _ ⟨z,rfl⟩
    apply (Q.sat (r z)).mpr
    exact ⟨y z, congrArg (fun k => k z) ht.symm⟩
  let x := IsOpenImmersion.lift v.hom (r ≫ R.s) hr
  have hs : x ≫ v.hom = r ≫ R.s := IsOpenImmersion.lift_fac ..
  exact ⟨x,Q.inv r x y hs.symm ht,hs⟩

/-- Inverse images from the quotient are saturated in the full atlas. -/
theorem saturated [IsOpenImmersion v.hom] (A : Set O.X) (r : R.R) :
    R.s r ∈ v.hom '' (g.hom ⁻¹' A) ↔ R.t r ∈ v.hom '' (g.hom ⁻¹' A) := by
  obtain ⟨a,hg,hu⟩ := Q.action
  have back (b : R.R) (hb : R.t b ∈ v.hom '' (g.hom ⁻¹' A)) :
      R.s b ∈ v.hom '' (g.hom ⁻¹' A) := by
    obtain ⟨y,hy,he⟩ := hb
    obtain ⟨z,hz,hy'⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := R.t) (g := v.hom) b y he.symm
    refine ⟨a z,?_,?_⟩
    · change g.hom (a z) ∈ A
      rwa [← Scheme.Hom.comp_apply,hg,Scheme.Hom.comp_apply,hy']
    · rw [← Scheme.Hom.comp_apply,hu,Scheme.Hom.comp_apply,hz]
  refine ⟨?_,back r⟩
  intro h
  have hs : R.s (R.inv r) = R.t r := by rw [← Scheme.Hom.comp_apply,R.inv_s]
  have ht : R.t (R.inv r) = R.s r := by rw [← Scheme.Hom.comp_apply,R.inv_t]
  rw [← hs]
  exact back _ (by rwa [ht])

theorem dense [IsOpenImmersion v.hom] [Nonempty T.X]
    (hc : SaturatedConnected J) (hn : nnNormal R.U) : DenseRange v.hom :=
  hc.dense_of_isOpen (fun x => (hn x).1) v.hom.isOpenMap.isOpen_range (range_nonempty _) Q.sat

/-- The coarse open is irreducible even if the object scheme is reducible. -/
theorem irreducible [IsOpenImmersion v.hom] [Surjective g.hom] [Nonempty T.X]
    (hc : SaturatedConnected J) (hn : nnNormal R.U) : IrreducibleSpace O.X := by
  have : PreirreducibleSpace O.X := by
    apply (preirreducibleSpace_iff_open_dense O.X).mpr
    intro A ho hne
    have hn' := hne.preimage g.hom.surjective
    have hd := hc.dense_of_isOpen (fun x => (hn x).1)
      (v.hom.isOpenMap _ (ho.preimage g.hom.continuous)) (hn'.image v.hom) (Q.saturated A)
    have ht : Dense (g.hom ⁻¹' A) := by
      have h := hd.preimage v.hom.isOpenMap
      rwa [Set.preimage_image_eq _ v.hom.isOpenEmbedding.injective] at h
    exact (g.hom.surjective.denseRange.dense_image g.hom.continuous ht).mono
      (image_preimage_subset _ _)
  exact ⟨(inferInstance : Nonempty T.X).map g.hom⟩

/-- No comparison with a global coarse scheme is needed for descent. -/
theorem window [IsOpenImmersion v.hom] [Etale g.hom] [Surjective g.hom] :
    ∃ B : Window J.source J.target T.ratPt O.ratPt,
      B.obj = v.pt ∧ B.base = g.pt ∧ IsOpenMap B.obj ∧ B.RespectsArrows := by
  let B : Window J.source J.target T.ratPt O.ratPt :=
    ⟨g.pt,v.pt,v.continuous_pt _,HolIsoAt.isLocalHomeomorph g.holIsoAt_pt,g.ac_surjective,Q.orbit⟩
  exact ⟨B,rfl,rfl,(v.isOpenEmbedding_pt _).isOpenMap,
    J.respectsArrows_of_hasAction v g Q.action B rfl rfl⟩

end LocalOrbit
#print axioms LocalOrbit.action
#print axioms LocalOrbit.saturated
#print axioms LocalOrbit.dense
#print axioms LocalOrbit.irreducible
#print axioms LocalOrbit.window
end Positive.Active
end
