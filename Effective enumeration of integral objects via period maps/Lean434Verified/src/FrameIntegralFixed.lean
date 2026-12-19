import FrameIntegral
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

theorem integral_frame_fixed
    (x : Spec (CommRingCat.of O) ⟶ D.U) (z : Spec (CommRingCat.of O) ⟶ A)
    (h : x ≫ D.p = z ≫ a)
    (F : d.Frame ((Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ z) ≫ a))
    (hs : F.anchor = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ x)
    (σ : O →+* O) (τ : K →+* K)
    (hx : Spec.map (CommRingCat.ofHom σ) ≫ x = x)
    (hr : (residue O).comp σ = residue O)
    (hc : (algebraMap O K).comp σ = τ.comp (algebraMap O K))
    (hb : Spec.map (CommRingCat.ofHom τ) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ z) ≫ a =
      (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ z) ≫ a) :
    F.restrict (Spec.map (CommRingCat.ofHom τ)) hb = F := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap O K))
  have hz : Spec.map (CommRingCat.ofHom σ) ≫ z = z := by
    apply Q478.External.etale_rigid a
    · rw [Category.assoc, ← h, ← Category.assoc, hx]
    · rw [← Category.assoc, ← Spec.map_comp]
      exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ z) hr
  have e : Spec.map (CommRingCat.ofHom τ) ≫ j =
      j ≫ Spec.map (CommRingCat.ofHom σ) := by
    unfold j
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) hc.symm
  have hk : Spec.map (CommRingCat.ofHom τ) ≫ j ≫ z = j ≫ z := by
    rw [← Category.assoc, e, Category.assoc, hz]
  apply fixed_of_arrow (j ≫ z) F _ hk
  apply integral_arrow_fixed D x (z ≫ d.obj) (by rw [Category.assoc, d.over, h])
    _ _ _ σ τ hx hr hc
  · rw [← F.anchor_restrict, Category.id_comp, hs]
  · rw [F.target, Category.assoc]

#print axioms integral_frame_fixed
end Bridge434.Cech.Datum.Frame
