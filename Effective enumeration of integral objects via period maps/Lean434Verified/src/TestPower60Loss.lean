import TestPower60Common

/-! # A necessary obstruction on a single prime of the fixed log model

All the marked data are preserved, including the zero-boundary klt form,
cover, threshold, degree, and rank.  This implication is not a vanishing theorem. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58 Q478.Torsion59
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

open Positive.TheoremSix.Descent56

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

/-- All geometric data use the original point and one common klt witness.
The flat test is only needed for the two rounded divisors at the first jump. -/
def PrimeLoss : Prop :=
  ∃ hx : IsClosed ({x} : Set X.scheme), genericPoint X.scheme ≠ x ∧
    IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧ LogPoint Y x hx ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      FixedKlt hX d ω K hQ ∧
      ∃ (KY M : WeilDivisor Y.variety.scheme) (c t : ℚ),
        IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
        (∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧
          (0 < M E ↔ Y.morphism E.1 = x)) ∧ 0 < t ∧ t < c ∧
        let A := discrepancy hX K hQ Y KY
        let D := rounded A M t
        let C := rounded A M c
        (∃ (n : ℕ) (B : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC B ∧
          (∀ k, IsIrreducible ((B k).support : Set Y.variety.scheme)) ∧
          ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (B k).support) → A E = 0 ∧ M E = 0) ∧
        (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧ (∀ u : ℚ, u < c → ∀ E, 0 ≤ rounded A M u E) ∧
        (∃ E, A E - c * (M E : ℚ) = -1 ∧ C E = -1 ∧ D E = 0) ∧
        (∀ E, D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x)) ∧
        jumpRank Y.variety D C = 1 ∧
        ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z)
          (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
          letI := Y.proper
          let W := overBase (p ≫ Y.morphism)
          let r := Nat.card (branches (p ≫ Y.morphism) x)
          0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p ∧
          jumpRank W (lift p D) (lift p C) = r ∧
          ∃ (hw : W.IsNormal) (i : ℕ) (u : ℚ), (u = t ∨ u = c) ∧
            let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
            let I := (X.scheme.toSpecΓ x).asIdeal
            let N := divMod W hw (lift p (rounded A M u))
            Stable f I N i ∧ ¬ DiesNear f I N i ∧
            letI := dominant p
            Common Y x W hw p (rationalize Z (lift p KY) -
              pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ) M u i

theorem prime_loss (bad : LogLossAt hX Y x) : PrimeLoss hX Y x := by
  obtain ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,KY,M,c,t,hKY,hM,ht,htc,snc,hl,hb,hcrit,
    step,hbase,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near⟩ := stable_loss hX Y x bad
  have := Y.proper
  let W := overBase (p ≫ Y.morphism)
  have hs : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  refine ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,KY,M,c,t,hKY,hM,ht,htc,snc,hl,hb,hcrit,
    step,hbase,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,?_⟩
  exact upstairs Y x W hw p M u i hx log (fun E ↦ (hM E).1) (fun E ↦ (hM E).2.1) hs hX K hQ KY stable

theorem loss_on_prime (bad : LogLoss) :
    ∃ (B : ComplexVariety) (_ : IsAffine B.scheme) (hB : B.IsNormal)
      (W : BirationalModel B) (z : B.scheme), PrimeLoss hB W z := by
  obtain ⟨B,iB,hB,W,z,h⟩ := bad
  exact ⟨B,iB,hB,W,z,prime_loss hB W z h⟩

#print axioms PrimeLoss
#print axioms prime_loss
#print axioms loss_on_prime
end Q478.Power60
