import TestPower60Routed
import TestPower60Fixed

/-! The routing argument applies to the very same chart, rank, point,
cover, parameters and positive degree as the failure of descent. -/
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

def RoutedLoss : Prop :=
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
            pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ) M u i d T ∧
          RoutedTrace Y x W hw p
            (pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ)
            KY M u i d hQ.data.index

theorem FixedLoss.routed (h : FixedLoss hX Y x) : RoutedLoss hX Y x := by
  obtain ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,vis⟩ := h
  have := Y.proper
  have := dominant p
  let W := overBase (p ≫ Y.morphism)
  have hs : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  refine ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,vis,?_⟩
  exact route_trace first dim hs (full_trace first log hu hs vis)

omit [IsAffine X.scheme] in
theorem RoutedLoss.fixed (h : RoutedLoss hX Y x) : FixedLoss hX Y x := by
  obtain ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,vis,_⟩ := h
  exact ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,vis⟩

theorem fixed_iff_routed : FixedLoss hX Y x ↔ RoutedLoss hX Y x :=
  ⟨FixedLoss.routed hX Y x,RoutedLoss.fixed hX Y x⟩

#print axioms RoutedLoss
#print axioms FixedLoss.routed
#print axioms RoutedLoss.fixed
#print axioms fixed_iff_routed
end Q478.Power60
