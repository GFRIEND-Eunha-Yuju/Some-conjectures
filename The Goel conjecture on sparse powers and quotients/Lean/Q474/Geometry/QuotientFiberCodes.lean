import Q474.Geometry.StandardFiber
import Q474.Geometry.EffectiveFiberChart
import Q474.Geometry.StandardCode

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP Q474.Decision.FieldCode
noncomputable section

variable {K : Type} [Field K] {X Y : SchFT K} {s t : Shape}

private theorem eq_of_hom_eq {u v : Y ⟶ X} (h : u.hom = v.hom) : u = v := by
  exact SFT.Hom.ext h

theorem quotientMap_shape (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (p : Y ⟶ X) : quotientMap (shapeEmbedding f hf) p = p ≫ f := by
  apply eq_of_hom_eq
  change prod.lift Y.π (p.hom ≫ f.hom ≫ prod.snd) = p.hom ≫ f.hom
  have h : f.hom ≫ prod.fst = X.π := by simpa [target, base] using f.over
  apply prod.hom_ext
  · rw [prod.lift_fst,Category.assoc,h,p.over]
  · rw [prod.lift_snd,Category.assoc]

theorem quotient_fiber_of_codes (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (p : Y ⟶ X) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
    (k : Fin s.n) (j : Fin t.n) {ps : List (MvPolynomial (Fin s.n ⊕ Fin t.n) K)}
    (hc : Codes (equations ps) (fiberPred (standardAP K s k) (standardAP K t j)
      (standardMap K s k) (p ≫ f) (standardMap K t j) g)) :
    FiberChart (standardAP K (quotientShape (shapeEmbedding f hf)) k)
      (standardMap K (quotientShape (shapeEmbedding f hf)) k)
      (quotientMap (shapeEmbedding f hf) p) (shapeEmbedding g hg) j ps := by
  rw [quotientMap_shape]
  exact fiberChart_of_codes (standardAP K s k) (standardMap K s k) (p ≫ f) g hg j hc

attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
  fiberPred_epp

def quotientFiberCodes (f : X ⟶ target s (base (Sp K))) (p : Y ⟶ X)
    (g : Y ⟶ target t (base (Sp K))) (k : Fin s.n)
    (ps : Fin t.n → List (MvPolynomial (Fin s.n ⊕ Fin t.n) K)) : Prop :=
  ∀ j, Codes (equations (ps j)) (fiberPred (standardAP K s k) (standardAP K t j)
    (standardMap K s k) (p ≫ f) (standardMap K t j) g)

set_option maxHeartbeats 2400000 in
theorem semi_quotientFiberCodes :
    Can (EFIELD L, ESCH L U V, INPUT (a b : Shape)
      (f : U ⟶ target a (base (Sp L))) (p : V ⟶ U) (g : V ⟶ target b (base (Sp L)))
      (k : Fin a.n) (ps : Fin b.n → List (MvPolynomial (Fin a.n ⊕ Fin b.n) L)),
      semi (quotientFiberCodes f p g k ps)) := by
  eff_intro' L U V a b f p g k ps
  unfold quotientFiberCodes
  eff

set_option maxHeartbeats 2600000 in
theorem effective_quotientFiberCodes :
    Can (EFIELD L, ESCH L U V, INPUT (a b : Shape)
      (f : U ⟶ target a (base (Sp L))) (p : V ⟶ U) (g : V ⟶ target b (base (Sp L)))
      (k : Fin a.n), ALL (_ : IsClosedImmersion g.hom),
      FIND ps, quotientFiberCodes f p g k ps) := by
  eff_intro' L U V a b f p g k hg
  unfold quotientFiberCodes
  eff_apply can_choose_find (Fin b.n)
    (fun _ => List (MvPolynomial (Fin a.n ⊕ Fin b.n) L))
    (fun j l => Codes (equations l) (fiberPred (standardAP L a k) (standardAP L b j)
      (standardMap L a k) (p ≫ f) (standardMap L b j) g))
  · eff
  eff_intro j
  eff_apply fiber_equations L (target a (base (Sp L))) V (standardAP L a k)
    (standardAP L b j) (standardMap L a k) (p ≫ f) b (standardMap L b j) g hg <;> eff

end
end Q474.Geometry


