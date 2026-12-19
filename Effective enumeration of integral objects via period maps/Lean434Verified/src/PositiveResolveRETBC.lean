import OAI.NumberTheory.Transcendence.Geo.Topos.PushBCSingle
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst

open OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
variable {X Y X' Y' : Site} {j : Geom X' X} {f : Geom X Y}
    {i : Geom Y' Y} {g : Geom X' Y'}

def retBCEquiv (w : i.comp g = f.comp j) (C : Cx)
    (lo : (CxSh.const X C).IsGE 0) (hi : (CxSh.const X C).IsLE 0)
    (p : Y'.pt) (h : Function.Bijective (((Geom.bcArrow w (CxSh.const X C)).app p).H 0)) :
    ((f.pushCx (CxSh.const X C)).stalk (i p)).E 0 ≃
      ((g.pushCx (CxSh.const X' C)).stalk p).E 0 := by
  let u := CxSh.Arrow.const j (.id C)
  have hb := Geom.PushBaseChange.of_single w lo hi p h
  have hu := u.hom.push_bijective (CxSh.Arrow.isPull_const_id j C) g p 0
  exact (Equiv.ofBijective _ hb).trans (Equiv.ofBijective _ hu)

#print axioms retBCEquiv
end
end Positive
