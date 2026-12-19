import TestPower60Visible
import TestFraction60Root

/-! # The labelled obstruction on the fixed log model of the given chart -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60 Positive.TheoremSix.Descent56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

def FixedLoss : Prop :=
  ∃ hx : IsClosed ({x} : Set X.scheme), genericPoint X.scheme ≠ x ∧
    IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧ LogPoint Y x hx ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
      (KY M : WeilDivisor Y.variety.scheme) (t c : ℚ) (n : ℕ)
      (T : Fin n → Y.variety.scheme.IdealSheafData) (Bt Lt Bc Lc : WeilDivisor Y.variety.scheme),
      First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc ∧
      ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z)
        (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
        letI := Y.proper
        let W := overBase (p ≫ Y.morphism)
        let A := discrepancy hX K hQ Y KY
        let r := Nat.card (branches (p ≫ Y.morphism) x)
        0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p ∧
        jumpRank W (lift p (rounded A M t)) (lift p (rounded A M c)) = r ∧
        ∃ (hw : W.IsNormal) (i : ℕ) (u : ℚ), (u = t ∨ u = c) ∧
          let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
          let I := (X.scheme.toSpecΓ x).asIdeal
          let N := divMod W hw (lift p (rounded A M u))
          Stable f I N i ∧ ¬ DiesNear f I N i ∧
          letI := dominant p
          Visible Y x W hw p (rationalize Z (lift p KY) -
            pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ) M u i d T

theorem fixed_loss (bad : LogLossAt hX Y x) : FixedLoss hX Y x := by
  obtain ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,hk,KY,M,c,t,hKY,hM,ht,htc,⟨n,T,snc,ir,off⟩,lo,bef,crit,
    step,rk,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,conn⟩ := prime_loss hX Y x bad
  have := Y.proper
  have := dominant p
  let W := overBase (p ≫ Y.morphism)
  have hs : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  obtain ⟨Bt,Lt,Bc,Lc,first⟩ := on_fixed hk log hKY hM ht htc snc ir off lo bef crit step rk
  refine ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,?_⟩
  exact visible Y x W hw p _ M u i d T hx hg dim hs snc (fun E h ↦ (off E h).2)
    (fun E ↦ (hM E).2.2.mp) conn

omit [IsAffine X.scheme] in
/-- Exclude every component whose dimension is too small for a positive-degree
class. The bound uses the original affine component, not any compactification. -/
theorem two_le_of_fixed_loss (h : FixedLoss hX Y x) : 2 ≤ topologicalKrullDim X.scheme := by
  obtain ⟨_,_,_,_,_,d,dim,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,i,_,_,_,_,vis⟩ := h
  have hlt : i + 1 < d := vis.1
  have le : 2 ≤ d := by omega
  rw [dim]
  exact_mod_cast le

#print axioms FixedLoss
#print axioms fixed_loss
#print axioms two_le_of_fixed_loss
end Q478.Power60
