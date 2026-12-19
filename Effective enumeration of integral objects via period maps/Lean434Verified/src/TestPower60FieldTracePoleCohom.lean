import TestPower60FieldTracePoleSheaf
import TestPower60FieldTraceCohom

/-! Twist the split inclusion by an arbitrary line and use the affine
comparison on the given cohomology map, including its factorisation through
ordinary pullback. No splitting or cohomological assumptions on the inputs. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000

section Projection
variable {S T : Scheme.{0}}

/-- The unitor is identity on the actual stalks, avoiding transports of germs. -/
def lineUnit (L : S.Line) : L.toMod.Equiv (S.𝒪.self.twist L) := by
  let g := fun x => LinearMap.id (R := S.𝒪 x) (M := S.𝒪 x)
  have hg : L.toMod.HomRegOn (S.𝒪.self.twist L) Set.univ g := by
    intro x _ s hs
    change (L * 1).RegAt x s
    rw [mul_one]
    exact hs
  exact ModSh.Equiv.ofBijective hg.hom (fun _ => bijective_id)

/-- Tensor an inclusion O → N by L. -/
def lineInclusion {N : ModSh S.𝒪} (v : S.𝒪.self.Hom N) (L : S.Line) :
    L.toMod.Hom (N.twist L) := (v.twist L).comp (lineUnit L).toHom

/-- Projection formula for a split inclusion, keeping the factorisation
through the canonical `mapLine` rather than just a map between isomorphic groups. -/
theorem lineInclusion_split {p : T ⟶ S} {N : ModSh T.𝒪} (v : T.𝒪.self.Hom N)
    (r : (p.map𝒪.pushMod N).Hom S.𝒪.self)
    (hr : r.comp (p.map𝒪.toMod.postcomp v).transpose = ModSh.Hom.id S.𝒪.self) (L : S.Line) :
    ∃ b : (p.map𝒪.pushMod (N.twist (p.lineMap L))).Hom L.toMod,
      b.comp ((p.map𝒪.mapLine L).postcomp (lineInclusion v (p.lineMap L))).transpose =
        ModSh.Hom.id L.toMod := by
  let u := p.map𝒪.toMod.postcomp v
  let w := (p.map𝒪.mapLine L).postcomp (lineInclusion v (p.lineMap L))
  let e := lineUnit L
  let c := (p.map𝒪.counitMod N).twist L
  have hc : c.IsPush := Q478.Kodaira60.push_twist (p.map𝒪.isPush_counitMod N) L
  let d := p.map𝒪.counitMod (N.twist (p.lineMap L))
  let i := u.transpose.twist L
  have hi : (hc.lift d).comp w.transpose = i.comp e.toHom := by
    apply hc.ext_hom
    intro y a
    change c y (hc.lift d (p y) (w.transpose (p y) a)) = c y (i (p y) (e (p y) a))
    rw [hc.lift_apply]
    change p.map𝒪.counitMod _ y (w.transpose (p y) a) = p.map𝒪.counitMod N y (u.transpose (p y) a)
    rw [w.counitMod_transpose, u.counitMod_transpose]
    rfl
  have hs : (r.twist L).comp i = ModSh.Hom.id _ :=
    congrArg (fun f => ModSh.Hom.twist f L) hr
  refine ⟨e.symm.toHom.comp ((r.twist L).comp (hc.lift d)), ?_⟩
  rw [ModSh.Hom.comp_assoc, ModSh.Hom.comp_assoc, hi, ← ModSh.Hom.comp_assoc (r.twist L), hs]
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro a
  exact (e x).symm_apply_apply a
end Projection

variable {X Y : ComplexVariety} (p : Y.scheme ⟶ X.scheme)
    (hy : Y.IsNormal) (A : WeilDivisor Y.scheme) (ha : ∀ F, 0 ≤ A F)

abbrev poleLineMap (L : X.scheme.Line) := (p.map𝒪.mapLine L).postcomp
  (lineInclusion (toPole hy A ha) (p.lineMap L))

lemma poleLineMap_val (L : X.scheme.Line) (y : Y.scheme) (a : X.scheme.Os (p y)) :
    (poleLineMap p hy A ha L y a).val = Y.scheme.toFn y (p.mapOs y a) :=
  toPole_val hy A ha y _

variable [IsFinite p] [IsDominant p] [Smooth X.structural] (D : WeilDivisor X.scheme)
    {m : ℕ} (hm : 0 < m) (hd : ∀ P, D P ≤ 1) (hb : PoleBound p A D m)

include hm hd hb in
theorem pole_line_split (L : X.scheme.Line) :
    ∃ b : (p.map𝒪.pushMod ((divMod Y hy A).twist (p.lineMap L))).Hom L.toMod,
      b.comp (poleLineMap p hy A ha L).transpose = ModSh.Hom.id L.toMod :=
  lineInclusion_split (toPole hy A ha) (poleTrace p hy A D hm hd hb)
    (poleTrace_comp p hy A ha D hm hd hb) L

variable [Smooth Y.structural]
include hm hd hb in
theorem pole_line_H_split (L : X.scheme.Line) (q : ℤ) :
    ∃ r : ((divMod Y hy A).twist (p.lineMap L)).H q →+ L.toMod.H q,
      LeftInverse r ((poleLineMap p hy A ha L).H q) := by
  have hq : (divMod Y hy A).QC := fun y => (line Y hy A (smooth_equation Y A) y).qcAt
  exact split_H _ (hq.twist _) (pole_line_split p hy A ha D hm hd hb L) q

include hm hd hb in
theorem pole_line_H_injective (L : X.scheme.Line) (q : ℤ) :
    Injective ((poleLineMap p hy A ha L).H q) :=
  (pole_line_H_split p hy A ha D hm hd hb L q).choose_spec.injective

include hm hd hb in
/-- The explicit two-step cohomology arrow. -/
theorem pole_comp_H_injective (L : X.scheme.Line) (q : ℤ) :
    Injective (((lineInclusion (toPole hy A ha) (p.lineMap L)).H q).comp
      ((p.map𝒪.mapLine L).H q)) := by
  rw [← ModSh.Map.postcomp_H]
  exact pole_line_H_injective p hy A ha D hm hd hb L q

#print axioms lineInclusion_split
#print axioms poleLineMap_val
#print axioms pole_line_split
#print axioms pole_line_H_split
#print axioms pole_line_H_injective
#print axioms pole_comp_H_injective
end Q478.Power60.FieldTrace
