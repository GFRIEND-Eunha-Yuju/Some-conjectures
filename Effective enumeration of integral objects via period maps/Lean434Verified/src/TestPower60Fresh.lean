import TestPower60Supply

/-! # An ample system detecting failure on the original finite étale cover

The same effective divisor and coefficient work at both first-wall times.
In particular the vertical sheaf in the stable obstruction does not change. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} {Y : BirationalModel X} {x : X.scheme} {s n : ℕ}
    {S : Fin s → Y.variety.scheme.IdealSheafData} {E : WeilDivisor Y.variety.scheme}
    {W : ComplexVariety} {hw : W.IsNormal} {p : W.scheme ⟶ Y.variety.scheme} [IsFinite p] [Etale p]
    {hX : X.IsNormal} {hx : IsClosed ({x} : Set X.scheme)}
    {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)}
    {KY M Bt Lt Bc Lc : WeilDivisor Y.variety.scheme} {t c u : ℚ} {l i : ℕ}
    {T : Fin l → Y.variety.scheme.IdealSheafData}

/-- The initial changes use a single perturbation on both sides of the jump.
Neither the index nor the input divisor is reselected upstairs. -/
theorem Supply.prepare (a : Supply Y x S E n)
    (first : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
    (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    let k := n * Fraction60.common hQ t c
    let A := discrepancy hX K hQ Y KY
    let P := shiftBy (pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ)
      (lift p E) k
    ∀ u : ℚ, (u = t ∨ u = c) → ∃ B L,
      Cleared W (lift p KY) (lift p M) (lift p (rounded A M u)) P u k B L ∧ AmpleMove W L := by
  have := dominant p
  intro k A P u hu
  obtain ⟨amp,he,hs,_⟩ := a.up hw p
  have pair := first.pair.cover hX Y.morphism hQ Y.normal hw p
  rcases hu with rfl | rfl
  · exact ⟨_,_,initial_ample hw pair.left amp he a.pos hs⟩
  · exact ⟨_,_,initial_ample hw pair.right amp he a.pos hs⟩

variable [IsAffine X.scheme] [IsProjective Y.morphism]

theorem Supply.fresh (a : Supply Y x S E n)
    (first : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
    (log : LogPoint Y x hx) (hg : genericPoint X.scheme ≠ x)
    (dim : topologicalKrullDim X.scheme = d) (hs : W.structural = p ≫ Y.variety.structural)
    (hu : u = t ∨ u = c)
    (stable : Stable ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ) (X.scheme.toSpecΓ x).asIdeal
      (divMod W hw (lift p (rounded (discrepancy hX K hQ Y KY) M u))) i) :
    letI := dominant p
    let k := n * Fraction60.common hQ t c
    let P := shiftBy (pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ)
      (lift p E) k
    rounded (rationalize W.scheme (lift p KY) - P) (lift p M) u =
      lift p (rounded (discrepancy hX K hQ Y KY) M u) ∧
    AmpleTrace Y x W hw p P KY M u i d k := by
  have := dominant p
  intro k P
  obtain ⟨_,_,clr,amp⟩ := a.prepare first hw p u hu
  obtain ⟨snc,off⟩ := a.support_shift first hw hs k
  have pos : 0 < u := first.ht.trans_le (hu.elim (fun e ↦ e.ge) (fun e ↦ first.pair.lt.le.trans_eq e.symm))
  exact ⟨clr.wall,reselect first log hg dim hs pos snc off clr amp stable⟩

#print axioms Supply.prepare
#print axioms Supply.fresh
end Q478.Power60
