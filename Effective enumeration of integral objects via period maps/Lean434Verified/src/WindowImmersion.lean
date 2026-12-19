import CoarseOpen
import RelativeDiagonal

/-! # Immersion of the chosen normalized window in the original complex atlas -/
noncomputable section
open Set AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.PathGeneration
namespace Positive.Active
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

/-- The normalization projection is an open immersion on any open window
whose image is contained in the original open. -/
theorem window_open_of_normalization {X W : Scheme.{0}} (U : W.Opens) [QuasiCompact U.ι]
    (z : X ⟶ U.ι.normalization) [IsOpenImmersion z]
    (good : range (z ≫ U.ι.fromNormalization) ⊆ range U.ι) :
    IsOpenImmersion (z ≫ U.ι.fromNormalization) := by
  let i := IsOpenImmersion.lift U.ι (z ≫ U.ι.fromNormalization) good
  have hi : i ≫ U.ι = z ≫ U.ι.fromNormalization := IsOpenImmersion.lift_fac ..
  let k := pullback.lift z i hi.symm
  have hk : IsOpenImmersion (k ≫ pullback.fst U.ι.fromNormalization U.ι) := by
    rw [show k ≫ _ = z from pullback.lift_fst ..]
    infer_instance
  have : IsOpenImmersion k := IsOpenImmersion.of_comp k (pullback.fst U.ι.fromNormalization U.ι)
  have := norm_open U.ι
  rw [← hi, ← show k ≫ pullback.snd U.ι.fromNormalization U.ι = i from pullback.lift_snd ..]
  infer_instance

variable {S S₀ : Scheme.{0}} {D : Atlas S} {σ : Sp ℂ ⟶ S} {R₀ : Atlas S₀}
    {J₀ : ComplexAtlas R₀} {W X T : SchFT ℂ} {a : W.X ⟶ D.U}

/-- On the prescribed window the comparison factors as an open immersion
into the node followed by its closed immersion into the chosen fibre. -/
theorem RelativeScalarAtlas.window_immersion (P : RelativeScalarAtlas D σ J₀)
    (hσ : W.π ≫ σ = a ≫ D.p) (hc : IsClosedImmersion (prod.lift W.π a))
    (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    (e : X ⟶ normScheme W U) [IsOpenImmersion e.hom]
    (v : T ⟶ X) [IsOpenImmersion v.hom] (f : X ⟶ J₀.obj)
    (hu : f.hom ≫ P.u = (e ≫ normMap W U).hom ≫ a)
    (good : range ((v ≫ e) ≫ normMap W U).hom ⊆ range U.ι) :
    IsImmersion (v ≫ f).hom := by
  let w := ((v ≫ e) ≫ normMap W U).hom
  have : IsOpenImmersion (v ≫ e).hom := inferInstanceAs (IsOpenImmersion (v.hom ≫ e.hom))
  have : IsOpenImmersion w := window_open_of_normalization U (v ≫ e).hom good
  have := RelativeDiagonal.closed_lift hσ.symm hc
  let j := pullback.lift W.π a hσ ≫ P.base.isoPullback.inv
  have hjπ : j ≫ J₀.base = W.π := by
    unfold j
    rw [Category.assoc, P.base.isoPullback_inv_fst, pullback.lift_fst]
  have hju : j ≫ P.u = a := by
    unfold j
    rw [Category.assoc, P.base.isoPullback_inv_snd, pullback.lift_snd]
  have heq : (v ≫ f).hom = w ≫ j := by
    apply P.base.hom_ext
    · rw [Category.assoc, hjπ]
      exact (v ≫ f).over.trans ((v ≫ e) ≫ normMap W U).over.symm
    · change (v.hom ≫ f.hom) ≫ P.u = (w ≫ j) ≫ P.u
      rw [Category.assoc, hu, Category.assoc w, hju]
      change v.hom ≫ (e.hom ≫ (normMap W U).hom) ≫ a =
        ((v.hom ≫ e.hom) ≫ (normMap W U).hom) ≫ a
      simp only [Category.assoc]
  rw [heq]
  unfold j
  infer_instance

#print axioms window_open_of_normalization
#print axioms RelativeScalarAtlas.window_immersion
end Positive.Active
end
