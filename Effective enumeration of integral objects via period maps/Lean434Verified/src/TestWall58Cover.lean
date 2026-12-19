import TestWall58BaseChange
import TestTwist58Wall
import TestPrincipal58Regular
import TestVanish57Log

/-! The degree divides the Euler characteristic of the actual upstairs wall.
Only upstairs positive cohomology can obstruct divisibility of the first jump.
The downstairs higher cohomology and its Euler characteristic are unrestricted. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Principal58 Q478.Twist58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {X : ComplexVariety} (Y : BirationalModel X) [IsProjective Y.morphism]
  [Smooth Y.variety.structural] (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
  (D C : WeilDivisor Y.variety.scheme) (h : ∀ E, C E ≤ D E)
  (step : ∀ E : PrimeDivisor Y.variety.scheme,
    D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x))
  (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (hstruct : W.structural = p ≫ Y.variety.structural)
include hx step hstruct

theorem cover_euler :
    wallEuler W (wall W hw (lift p D) (lift p C) (fun F ↦ h (down p F))) =
      (sheetDegree p : ℤ) * wallEuler Y.variety (wall Y.variety Y.normal D C h) := by
  have hd : HasEquations Y.variety D := smooth_equation Y.variety D
  have hc : HasEquations Y.variety C := smooth_equation Y.variety C
  obtain ⟨u,hu⟩ := wall_bc Y.variety W Y.normal hw p D C h hd hc
  exact wall_euler_lift_bc Y x hx D C h step hd hc W hw p hstruct hu

theorem jump_dvd (hi : ∀ j : ℕ, 0 < j → Function.Bijective
      ((inc W hw (lift p D) (lift p C) (fun F ↦ h (down p F))).H j)) :
    sheetDegree p ∣ jumpRank W (lift p D) (lift p C) := by
  have e := cover_euler Y x hx D C h step W hw p hstruct
  rw [wall_euler _ _ _ _ _ hi] at e
  have : (sheetDegree p : ℤ) ∣ (jumpRank W (lift p D) (lift p C) : ℤ) := ⟨_,e⟩
  exact_mod_cast this

include h in
theorem cover_defect (hr : 0 < jumpRank W (lift p D) (lift p C))
    (hlt : jumpRank W (lift p D) (lift p C) < sheetDegree p) :
    ∃ j : ℕ, 0 < j ∧ ¬ Function.Bijective
      ((inc W hw (lift p D) (lift p C) (fun F ↦ h (down p F))).H j) := by
  by_contra! hi
  exact hlt.not_ge (Nat.le_of_dvd hr (jump_dvd Y x hx D C h step W hw p hstruct hi))

#print axioms cover_euler
#print axioms jump_dvd
#print axioms cover_defect
end Q478.Wall58
