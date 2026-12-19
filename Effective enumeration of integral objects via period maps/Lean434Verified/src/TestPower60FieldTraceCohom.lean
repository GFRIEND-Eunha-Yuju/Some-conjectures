import TestPower60FieldTraceSheaf
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-! Projection formula and affine comparison for the actual pullback maps.
The general form allows a different model for the pullback, e.g. `pullMod`. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 550000

variable {X Y : Scheme.{0}}

/-- A splitting of the adjunct yields a splitting on cohomology, since the
counit from the actual direct image induces the affine comparison isomorphism. -/
theorem split_H {f : Y ⟶ X} [IsAffineHom f] {M : ModSh X.𝒪} {N : ModSh Y.𝒪}
    (u : ModSh.Map f.map𝒪 M N) (hN : N.QC)
    (hs : ∃ r : (f.map𝒪.pushMod N).Hom M, r.comp u.transpose = ModSh.Hom.id M) (q : ℤ) :
    ∃ r : N.H q →+ M.H q, LeftInverse r (u.H q) := by
  obtain ⟨r,hr⟩ := hs
  let c := f.map𝒪.counitMod N
  let e := AddEquiv.ofBijective (c.H q) ((f.map𝒪.isPush_counitMod N).bijective_H_affine hN q)
  have he : c.precomp u.transpose = u := by ext; exact u.counitMod_transpose ..
  refine ⟨(r.H q).comp e.symm.toAddMonoidHom, fun a => ?_⟩
  have ha : u.H q a = e (u.transpose.H q a) := by
    exact (congrArg (fun v : ModSh.Map f.map𝒪 M N => v.H q a) he.symm).trans
      (by rw [ModSh.Map.precomp_H]; rfl)
  change r.H q (e.symm (u.H q a)) = a
  rw [ha, e.symm_apply_apply, ← AddMonoidHom.comp_apply, ← ModSh.Hom.comp_H, hr,
    ModSh.Hom.id_H, AddMonoidHom.id_apply]

variable [IsIntegral X] [IsIntegral Y] (π : X ⟶ Sp ℂ) (f : Y ⟶ X)
  [IsDominant f] [IsFinite f] (hn : ∀ x : X, IsIntegrallyClosed (X.Os x))

include π hn in
theorem split_structure : ∃ r : (f.map𝒪.pushMod Y.𝒪.self).Hom X.𝒪.self,
    r.comp f.map𝒪.toMod.transpose = ModSh.Hom.id X.𝒪.self :=
  ⟨retraction π f hn, retraction_comp π f hn⟩

include π hn in
private theorem split_twist (L : X.Line) {N : ModSh Y.𝒪}
    (u : ModSh.Map f.map𝒪 (X.𝒪.self.twist L) N) (hu : u.IsBC) :
    ∃ r : (f.map𝒪.pushMod N).Hom (X.𝒪.self.twist L),
      r.comp u.transpose = ModSh.Hom.id _ := by
  let c := (f.map𝒪.counitMod Y.𝒪.self).twist L
  have hc : c.IsPush := Q478.Kodaira60.push_twist (f.map𝒪.isPush_counitMod Y.𝒪.self) L
  let i := f.map𝒪.toMod.transpose.twist L
  let v := c.precomp i
  let d := f.map𝒪.counitMod N
  let w := d.postcomp (hu.lift v)
  have hw : (hc.lift w).comp u.transpose = i := by
    apply hc.ext_hom
    intro y a
    change c y (hc.lift w (f y) (u.transpose (f y) a)) = v y a
    rw [hc.lift_apply]
    change hu.lift v y (f.map𝒪.counitMod N y (u.transpose (f y) a)) = v y a
    rw [u.counitMod_transpose, hu.lift_apply]
  refine ⟨((retraction π f hn).twist L).comp (hc.lift w), ?_⟩
  rw [ModSh.Hom.comp_assoc, hw]
  exact congrArg (fun g => ModSh.Hom.twist g L) (retraction_comp π f hn)

include π hn in
/-- The direct-image retraction for any line, with no choice of pullback model. -/
theorem split_line (L : X.Line) {N : ModSh Y.𝒪} (u : ModSh.Map f.map𝒪 L.toMod N) (hu : u.IsBC) :
    ∃ r : (f.map𝒪.pushMod N).Hom L.toMod, r.comp u.transpose = ModSh.Hom.id _ := by
  have e : X.𝒪.self.twist L = L.toMod := by
    change (L * 1).toMod = _
    rw [mul_one]
  revert hu u
  rw [← e]
  exact split_twist π f hn L

include π hn in
/-- Split injectivity for the natural map to the cohomology of `f.lineMap L`. -/
theorem line_H_split (L : X.Line) (q : ℤ) :
    ∃ r : (f.lineMap L).toMod.H q →+ L.toMod.H q,
      LeftInverse r ((f.map𝒪.mapLine L).H q) :=
  split_H _ (f.lineMap L).qc (split_line π f hn L _ (f.map𝒪.isBC_mapLine L)) q

include π hn in
theorem line_H_injective (L : X.Line) (q : ℤ) :
    Injective ((f.map𝒪.mapLine L).H q) :=
  (line_H_split π f hn L q).choose_spec.injective

include π hn in
theorem unit_H_injective (L : X.Line) (q : ℤ) :
    Injective ((f.map𝒪.unitMod L.toMod).H q) := by
  have hu := f.map𝒪.isBC_unitMod L.toMod
  exact (split_H _ (hu.qc L.qc) (split_line π f hn L _ hu) q).choose_spec.injective

#print axioms split_structure
#print axioms split_line
#print axioms line_H_split
#print axioms line_H_injective
#print axioms unit_H_injective
end Q478.Power60.FieldTrace
