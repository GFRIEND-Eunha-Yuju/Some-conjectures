import NormalComponent
import LiftedGroupoid

/-! # Groupoid structure and the dense isomorphism locus of a chosen component -/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.PathGeneration
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
variable {S B : Scheme.{0}} {A : Atlas B} {W : SchFT ℂ}

/-- Restrict all five laws to the chosen part. -/
theorem Part.laws {J : ComplexAtlas A} (C : Part J) [GroupoidLaws A] : GroupoidLaws C.atlas :=
  GroupoidLaws.of_target_isPullback_join (RestrictedAtlas.target J C.e C.sat)
    (RestrictedAtlas.source J C.e C.sat) (RestrictedAtlas.unit_map J C.e C.sat)
    (RestrictedAtlas.inv_map J C.e C.sat) (RestrictedAtlas.join_map J C.e C.sat)

/-- Lift all five laws through the target Cartesian square. -/
theorem NormAction.laws [S.IsSeparated] (D : Atlas S) [GroupoidLaws D]
    (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    [AlgebraicGeometry.IsReduced U.ι.normalization] (a : W.X ⟶ D.U) [Mono (prod.lift W.π a)]
    (h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization)
    (hb : h ≫ U.ι.fromNormalization ≫ W.π =
      pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π)
    (hs : h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s) :
    GroupoidLaws (atlas D U a h hb hs) := by
  apply GroupoidLaws.of_target_isPullback (target D U a h hb hs) (source D U a h hb hs).w.symm
  · exact pullback.lift_fst ..
  · exact pullback.lift_fst ..
  · exact pullback.lift_fst ..

/-- On every open part the preimage of the locus used for normalization
is dense. Thus no avoidance or generic-image condition on a quotient is
needed in order to choose this locus. -/
theorem part_dense {X : SchFT ℂ} (U : W.X.Opens) [QuasiCompact U.ι]
    [IsFinite U.ι.fromNormalization] (e : X ⟶ normScheme W U) [IsOpenImmersion e.hom] :
    Dense ((e ≫ normMap W U).hom ⁻¹' (U : Set W.X)) :=
  (norm_dense U).preimage e.hom.isOpenMap

/-- The good locus is saturated, using the action on the original open.
Only the source and target equations for the comparison are needed. -/
theorem part_good_saturated {D : Atlas S} (J : ComplexAtlas A) (w : J.obj ⟶ W)
    {a : W.X ⟶ D.U} [Mono (prod.lift W.π a)] (U : W.X.Opens)
    (ha : HasAction D (U.ι ≫ a) (U.ι ≫ W.π)) (l : A.R ⟶ D.R)
    (ht : l ≫ D.t = A.t ≫ w.hom ≫ a) (hs : A.s ≫ w.hom ≫ a = l ≫ D.s) :
    ∀ r : A.R, w.hom (A.s r) ∈ U ↔ w.hom (A.t r) ∈ U := by
  obtain ⟨h,hb,hc⟩ := ha
  let V := (A.t ≫ w.hom) ⁻¹ᵁ U
  let v := IsOpenImmersion.lift U.ι (V.ι ≫ A.t ≫ w.hom) (by
    rw [U.range_ι]; rintro _ ⟨x,rfl⟩; exact x.property)
  have hv : v ≫ U.ι = V.ι ≫ A.t ≫ w.hom := IsOpenImmersion.lift_fac ..
  let r := pullback.lift (V.ι ≫ l) v (show (V.ι ≫ l) ≫ D.t = v ≫ U.ι ≫ a by
    rw [Category.assoc, ht, ← Category.assoc v, hv, Category.assoc, Category.assoc])
  have ew : w.hom ≫ W.π = J.base := w.over
  have eq : (r ≫ h) ≫ U.ι = V.ι ≫ A.s ≫ w.hom := by
    apply (cancel_mono (prod.lift W.π a)).mp
    apply prod.hom_ext
    · simp only [Category.assoc,prod.lift_fst,hb,ew,J.compat]
      rw [← Category.assoc r, pullback.lift_snd, ← Category.assoc v,hv,Category.assoc,
        Category.assoc,ew]
    · simp only [Category.assoc,prod.lift_snd,hc,hs]
      rw [← Category.assoc r, pullback.lift_fst, Category.assoc]
  have back (x : A.R) (hx : w.hom (A.t x) ∈ U) : w.hom (A.s x) ∈ U := by
    change (V.ι ≫ A.s ≫ w.hom) (⟨x,hx⟩ : V) ∈ U
    rw [← eq]
    exact ((r ≫ h) (⟨x,hx⟩ : V)).property
  intro x
  refine ⟨?_,back x⟩
  intro hx
  have hs' : A.s (A.inv x) = A.t x := by rw [← Scheme.Hom.comp_apply,A.inv_s]
  have ht' : A.t (A.inv x) = A.s x := by rw [← Scheme.Hom.comp_apply,A.inv_t]
  rw [← hs']
  exact back _ (by rwa [ht'])

#print axioms NormAction.laws
#print axioms Part.laws
#print axioms part_dense
#print axioms part_good_saturated
end Positive.Active
end
