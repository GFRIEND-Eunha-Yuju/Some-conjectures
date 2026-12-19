import FrameFixed
import EtaleExtend
import EtaleRigid

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
namespace Bridge434.Cech
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} (D : Atlas S)
  {O K : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

theorem integral_arrow_fixed
    (x y : Spec (CommRingCat.of O) ⟶ D.U) (h : x ≫ D.p = y ≫ D.p)
    (u : Spec (CommRingCat.of K) ⟶ D.R)
    (hs : u ≫ D.s = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ x)
    (ht : u ≫ D.t = Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ y)
    (σ : O →+* O) (τ : K →+* K)
    (hx : Spec.map (CommRingCat.ofHom σ) ≫ x = x)
    (hr : (residue O).comp σ = residue O)
    (hc : (algebraMap O K).comp σ = τ.comp (algebraMap O K)) :
    Spec.map (CommRingCat.ofHom τ) ≫ u = u := by
  let j := Spec.map (CommRingCat.ofHom (algebraMap O K))
  let f := pullback.lift D.s D.t D.over
  have hu : u ≫ f = j ≫ pullback.lift x y h := by
    apply pullback.hom_ext
    · simpa only [f, Category.assoc, pullback.lift_fst] using hs
    · simpa only [f, Category.assoc, pullback.lift_snd] using ht
  obtain ⟨v,hv,hvf⟩ := Q478.External.extend_generic_arrow f u _ hu
  have vs : v ≫ D.s = x := by
    simpa only [f, Category.assoc, pullback.lift_fst] using
      congrArg (fun a => a ≫ pullback.fst D.p D.p) hvf
  have he : Spec.map (CommRingCat.ofHom σ) ≫ v = v := by
    apply Q478.External.etale_rigid D.s
    · rw [Category.assoc, vs, hx]
    · rw [← Category.assoc, ← Spec.map_comp]
      exact congrArg (fun r => Spec.map (CommRingCat.ofHom r) ≫ v) hr
  have e : Spec.map (CommRingCat.ofHom τ) ≫ j =
      j ≫ Spec.map (CommRingCat.ofHom σ) := by
    unfold j
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) hc.symm
  rw [← hv, ← Category.assoc, e, Category.assoc, he]

#print axioms integral_arrow_fixed
end Bridge434.Cech
