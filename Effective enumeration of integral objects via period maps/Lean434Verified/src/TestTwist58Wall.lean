import TestTwist58Reduced
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Wall58 Q478.Discrepancy56 Q478.Vanish57

/-! Apply the proper-support formula to the actual order-defined quotient.
Only the birational morphism must be projective; the variety need not be.
In particular, neither ambient section space is assumed finite-dimensional. -/
variable {X : ComplexVariety} (Y : BirationalModel X) [IsProjective Y.morphism]
  (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
  (D C : WeilDivisor Y.variety.scheme) (h : ∀ E, C E ≤ D E)
  (step : ∀ E : PrimeDivisor Y.variety.scheme,
    D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x))
  (hd : HasEquations Y.variety D) (hc : HasEquations Y.variety C)
include hx step hd hc

theorem wall_euler_bc {Z : Scheme.{0}} [IsIntegral Z]
    (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    {N : ModSh.{0,0,0} Z.𝒪} {u : Map p.map𝒪 (wall Y.variety Y.normal D C h) N}
    (hu : u.IsBC) : chi (p ≫ Y.variety.structural) N =
      (sheetDegree p : ℤ) * wallEuler Y.variety (wall Y.variety Y.normal D C h) := by
  have hj : IsProjective (embed D C ≫ Y.variety.structural) := by
    rw [← Y.over_base]
    exact difference_projective D C Y.morphism X.structural x hx
      (fun E he => ((step E).resolve_left he).2)
  have hm := wall_fp Y.variety Y.normal D C h hd hc
  have hs := wall_on_difference Y.variety Y.normal D C h (fun E => (step E).imp id And.left)
  exact chi_supported p (embed D C) Y.variety.structural hm.qc
    (((embed D C).map𝒪.isBC_unitMod _).fp hm) hs hu

theorem wall_euler_pull {Z : Scheme.{0}} [IsIntegral Z]
    (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p] :
    chi (p ≫ Y.variety.structural) (p.map𝒪.pullMod (wall Y.variety Y.normal D C h)) =
      (sheetDegree p : ℤ) * wallEuler Y.variety (wall Y.variety Y.normal D C h) :=
  wall_euler_bc Y x hx D C h step hd hc p (p.map𝒪.isBC_unitMod _)

variable (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (hstruct : W.structural = p ≫ Y.variety.structural)
include hstruct

theorem wall_euler_lift_bc
    {u : Map p.map𝒪 (wall Y.variety Y.normal D C h)
      (wall W hw (lift p D) (lift p C) (fun F => h (down p F)))} (hu : u.IsBC) :
    wallEuler W (wall W hw (lift p D) (lift p C) (fun F => h (down p F))) =
      (sheetDegree p : ℤ) * wallEuler Y.variety (wall Y.variety Y.normal D C h) := by
  have e := wall_euler_bc Y x hx D C h step hd hc p hu
  rw [← hstruct] at e
  exact e

theorem jump_lift_bc
    {u : Map p.map𝒪 (wall Y.variety Y.normal D C h)
      (wall W hw (lift p D) (lift p C) (fun F => h (down p F)))} (hu : u.IsBC)
    (hi : ∀ j : ℕ, 0 < j → Bijective ((inc Y.variety Y.normal D C h).H j))
    (hi' : ∀ j : ℕ, 0 < j → Bijective
      ((inc W hw (lift p D) (lift p C) (fun F => h (down p F))).H j)) :
    jumpRank W (lift p D) (lift p C) = sheetDegree p * jumpRank Y.variety D C := by
  have e := wall_euler_lift_bc Y x hx D C h step hd hc W hw p hstruct hu
  rw [wall_euler _ _ _ _ _ hi',wall_euler _ _ _ _ _ hi] at e
  exact_mod_cast e

#print axioms wall_euler_bc
#print axioms wall_euler_pull
#print axioms wall_euler_lift_bc
#print axioms jump_lift_bc
end Q478.Twist58
