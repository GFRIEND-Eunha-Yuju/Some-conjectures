import TestThick60DoubleExact

/-! # A class restricted along a flag

The comparison uses base change only for the adjunction unit on stalks,
not base change for cohomology. No flatness or closedness is needed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 650000

variable {X Y Z : Scheme.{0}} (i : Y ⟶ X) (j : Z ⟶ Y) (N : ModSh.{0,0,0} X.𝒪)

/-- The actual class on the intersection can equally be tested with the
single pullback from the ambient space or with two successive pullbacks. -/
theorem unit_comp_nonzero_iff (q : ℤ) (a : N.H q) :
    ((j ≫ i).map𝒪.unitMod N).H q a ≠ 0 ↔
      (j.map𝒪.unitMod (i.map𝒪.pullMod N)).H q ((i.map𝒪.unitMod N).H q a) ≠ 0 := by
  let u := j.map𝒪.unitMod (i.map𝒪.pullMod N)
  let v := i.map𝒪.unitMod N
  let c := u.topComp v
  have b : c.IsBC := fun z ↦
    (j.map𝒪.isBC_unitMod _ z).comp (i.map𝒪.isBC_unitMod N (j z))
  have e : ((j.map𝒪.topComp i.map𝒪).unitMod N).postcomp c.fromPull = c := by
    apply ModSh.Map.ext
    funext z
    exact LinearMap.ext (c.fromPull_unitMod z)
  have hi := (c.fromPull.bijective_H (c.isBC_iff_bijective_fromPull.mp b) q).1
  have he : c.H q = (u.H q).comp (v.H q) :=
    (ModSh.Map.H_congr c (u.comp v) (TopSite.map_comp i.cts j.cts) (fun _ ↦ rfl) q).trans
      (ModSh.Map.comp_H u v q)
  rw [Scheme.Hom.map𝒪_comp]
  change _ ↔ ((u.H q).comp (v.H q)) a ≠ 0
  rw [← he, ← e, ModSh.Map.postcomp_H, AddMonoidHom.comp_apply,
    ← map_zero (c.fromPull.H q), ne_eq, ne_eq, hi.eq_iff]

#print axioms unit_comp_nonzero_iff
end Q478.Power60
