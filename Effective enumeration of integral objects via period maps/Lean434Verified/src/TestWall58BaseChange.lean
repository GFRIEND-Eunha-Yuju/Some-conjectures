import TestWall58Pull
import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-! Passage to the wall quotient under finite étale pullback. The construction
uses the semilinear map on actual stalks, not a prescribed isomorphism. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
section
variable {X Y : Site} {R : RingSh X} {S : RingSh Y} {f : Geom Y X} {φ : RingSh.Map f R S}
    {A B : ModSh R} {A' B' : ModSh S} (i : A.Hom B) (j : A'.Hom B')
    (a : ModSh.Map φ A A') (b : ModSh.Map φ B B')
    (sq : ∀ y x, j y (a y x) = b y (i (f y) x))

include a sq in
lemma image_le (y : Y.pt) : i.range (f y) ≤ (j.range y).comap (b y) := by
  rintro x ⟨z,rfl⟩
  exact ⟨a y z, sq y z⟩

def cokerMap (sq : ∀ y x, j y (a y x) = b y (i (f y) x)) :
    ModSh.Map φ i.range.quotient j.range.quotient where
  stalk y := (i.range (f y)).mapQ (j.range y) (b y) (image_le i j a b sq y)
  good := (f.pull_map i.range.mkQ.good).of_surjective (fun y ↦ i.range.mkQ_surjective (f y))
    (b.postcomp j.range.mkQ).good

theorem cokerMap_bc (ha : a.IsBC) (hb : b.IsBC) : (cokerMap i j a b sq).IsBC := by
  intro y
  exact OAI.NumberTheory.Transcendence.IsBC.of_right_exact (i (f y)) (i.range.mkQ (f y))
    (j y) (j.range.mkQ y) (a y) (b y) (cokerMap i j a b sq y) (sq y) (fun _ ↦ rfl)
    (fun x ↦ Submodule.Quotient.mk_eq_zero _) (i.range.mkQ_surjective (f y))
    (fun x ↦ Submodule.Quotient.mk_eq_zero _) (j.range.mkQ_surjective y) (ha y) (hb y)
end

variable (V W : ComplexVariety) (hn : V.IsNormal) (hw : W.IsNormal)
  (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] (D C : WeilDivisor V.scheme)
  (h : ∀ E, C E ≤ D E)

/-- Both equations and the comparison map are supplied downstairs. -/
theorem wall_bc (hd : HasEquations V D) (hc : HasEquations V C) :
    ∃ u : ModSh.Map p.map𝒪 (wall V hn D C h)
      (wall W hw (lift p D) (lift p C) (fun F ↦ h (down p F))), u.IsBC := by
  let i := inc V hn D C h
  let j := inc W hw (lift p D) (lift p C) (fun F ↦ h (down p F))
  exact ⟨_, cokerMap_bc i j (pullDiv V W hn hw p C) (pullDiv V W hn hw p D)
    (fun _ _ ↦ rfl) (pullDiv_bc V W hn hw p C hc) (pullDiv_bc V W hn hw p D hd)⟩

#print axioms cokerMap_bc
#print axioms wall_bc
end Q478.Wall58
