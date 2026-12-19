import TestVanish57Fixed
import TestVanish57Refine

/-! Keep the form and the all-model condition together with the actual wall.
An old `JumpLoss` supplies only a finite étale cover with a numerical defect;
its choice of canonical divisor or threshold is deliberately not reused. -/
noncomputable section
namespace Positive.TheoremSix.Descent56
open AlgebraicGeometry CategoryTheory Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

/-- The witness `ω,K,hQ` is bound once for BOTH the all-model inequalities
and the uniform wall. In particular this is not `ZeroKlt ∧ JumpLoss`. -/
def LogLossAt : Prop :=
  ∃ hx : IsClosed ({x} : Set X.scheme), genericPoint X.scheme ≠ x ∧
    IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧ LogPoint Y x hx ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      FixedKlt hX d ω K hQ ∧ UniformWall hX Y x d ω K hQ ∧
      ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z)
          (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
        let r := Nat.card (branches (p ≫ Y.morphism) x)
        0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p

/-- Unmarked geometric obstruction for use independently of the atlas. -/
def LogLoss : Prop :=
  ∃ (B : ComplexVariety) (_ : IsAffine B.scheme) (hB : B.IsNormal)
    (W : BirationalModel B) (z : B.scheme), LogLossAt hB W z

/-- Use the pullback of the failed cover, preserving both its branch count
and its degree. Take the new canonical pair only from the input klt test. -/
theorem logLossAt_of_refinement [Smooth Y.variety.structural]
    (hx : IsClosed ({x} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x)
    (hk : ZeroKlt X hX) (loss : JumpLoss hX Y x)
    (W : BirationalModel X) [IsProjective W.morphism] [Smooth W.variety.structural]
    (q : W.variety.scheme ⟶ Y.variety.scheme) [IsProjective q] (bq : Birat q)
    (eq : W.morphism = q ≫ Y.morphism) (log : LogPoint W x hx) : LogLossAt hX W x := by
  obtain ⟨d,dim,ω,K,hQ,hω,hall⟩ := hk
  have hw := fixed_wall hX W x hx hxg log d ω K hQ ⟨hω,hall⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,A,ia,na,p,fp,ep,_,_,_,J,_,_,hr,bad⟩ := loss
  obtain ⟨iz,nz,hdeg,hbr⟩ := refine_cover Y W q bq eq p x
  refine ⟨hx,hxg,inferInstance,inferInstance,log,d,dim,ω,K,hQ,⟨hω,hall⟩,hw,
    _,iz,nz,pullback.fst q p,inferInstance,inferInstance,?_⟩
  dsimp only
  rw [hbr,hdeg,← hr]
  exact bad

/-- Direct path when the original modification is projective. The new map
and its factorisation are exported, not just the existence of a bad model. -/
theorem projective_logLoss [Smooth Y.variety.structural] [IsProjective Y.morphism]
    (hx : IsClosed ({x} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x)
    (hk : ZeroKlt X hX) (loss : JumpLoss hX Y x) :
    ∃ (W : BirationalModel X) (q : W.variety.scheme ⟶ Y.variety.scheme),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ W.morphism = q ≫ Y.morphism ∧
      LogLossAt hX W x := by
  obtain ⟨W,q,pq,sq,bq,eq,pw,sw,log⟩ := log_refinement Y x hx hxg
  exact ⟨W,q,pq,sq,bq,eq,logLossAt_of_refinement hX Y x hx hxg hk loss W q bq eq log⟩

#print axioms LogLossAt
#print axioms LogLoss
#print axioms logLossAt_of_refinement
#print axioms projective_logLoss
end Positive.TheoremSix.Descent56
