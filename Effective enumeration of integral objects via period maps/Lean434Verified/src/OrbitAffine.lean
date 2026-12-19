import OrbitRestriction
import FiniteShrink

/-! # Use an affine groupoid with finite source on just one saturated open

The algebraic quotient need only separate pairs of maps out of `Spec ℂ`.
We automatically transfer the groupoid laws to the restricted atlas, obtain
finiteness by base change, and test the comparison on its complex fibre.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive Positive.PathGeneration
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {A : Atlas (Sp ℂ)} {J : ComplexAtlas A}

/-- Lift a pair of complex points, maintaining the structure over the field. -/
theorem complex_orbits_of_pair_lifts (J : ComplexAtlas A) {Z : SchFT ℂ} (c : J.obj ⟶ Z)
    (ho : ∀ x y : Sp ℂ ⟶ A.U, x ≫ c.hom = y ≫ c.hom → ∃ r, r ≫ A.s = x ∧ r ≫ A.t = y) :
    ∀ x y : J.obj.ratPt, c.pt x = c.pt y → ∃ r, J.source r = x ∧ J.target r = y := by
  intro x y he
  obtain ⟨r,hs,ht⟩ := ho x.val.hom y.val.hom (congrArg (fun a : Z.ratPt ↦ a.val.hom) he)
  refine ⟨⟨⟨r⟩,?_⟩,Subtype.ext (Scheme.pt.ext hs),Subtype.ext (Scheme.pt.ext ht)⟩
  apply Scheme.pt.ext
  change r ≫ A.s ≫ J.base = _
  rw [← Category.assoc,hs]
  exact congrArg Scheme.pt.hom x.property

/-- The affine comparison is used only for groupoids with finite source. -/
theorem LocalSeparation.of_affine_open [GroupoidLaws A] (hp : J.base = A.p)
    (V : A.U.Opens) (hn : (V : Set A.U).Nonempty) (ha : IsAffineOpen V)
    (hs : A.s ⁻¹ᵁ V = A.t ⁻¹ᵁ V) (hf : IsFinite (A.s ∣_ V))
    (q : ∀ (B : Atlas (Sp ℂ)) [GroupoidLaws B] [IsAffine B.U] [IsFinite B.s] [IsSFT B.p],
      ∃ (Z : SchFT ℂ) (f : B.U ⟶ Z.X), f ≫ Z.π = B.p ∧ B.s ≫ f = B.t ≫ f ∧
        ∀ x y : Sp ℂ ⟶ B.U, x ≫ f = y ≫ f → ∃ r, r ≫ B.s = x ∧ r ≫ B.t = y) :
    LocalSeparation J := by
  have : IsSFT J.base := J.objFT
  have : IsAffine V.toScheme := ha
  have : IsSFT (V.ι ≫ J.base) := by constructor
  let X : SchFT ℂ := ⟨_, V.ι ≫ J.base⟩
  let e : X ⟶ J.obj := ⟨V.ι,rfl⟩
  have he : IsOpenImmersion e.hom := inferInstanceAs (IsOpenImmersion V.ι)
  have h : A.s ⁻¹' range e.hom = A.t ⁻¹' range e.hom := FiniteShrink.saturated_range hs
  let B := RestrictedAtlas.atlas J e h
  let K := RestrictedAtlas.complex J e h
  have hb : K.base = B.p := restriction_base hp e h
  have : GroupoidLaws B := restriction_laws e h
  have : IsAffine B.U := ha
  have : IsFinite B.s := FiniteShrink.finite_of_square hf V.range_ι.le
    (RestrictedAtlas.source_isPullback J e h)
  have : IsSFT B.p := by rw [← hb]; exact K.objFT
  obtain ⟨Z,f,hf',hi,ho⟩ := q B
  let c : K.obj ⟶ Z := ⟨f,hf'.trans hb.symm⟩
  obtain ⟨x,hx⟩ := hn
  exact ⟨X,Z,e,he,⟨⟨x,hx⟩⟩,h,c,hi,complex_orbits_of_pair_lifts K c ho⟩

#print axioms complex_orbits_of_pair_lifts
#print axioms LocalSeparation.of_affine_open
end Positive.Active
end
