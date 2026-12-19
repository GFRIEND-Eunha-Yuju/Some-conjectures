import TestPower60PositiveLift
import TestPower60Fresh
import TestPower60AntiStratum
import TestPower60Fixed

/-! # The actual ample obstruction above a failed chart

First refine the original model. The effective divisor and bound on this refinement
are chosen before opening the fixed loss. The one detection class, its tight lift,
and every restriction are retained; there is a real active prime. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

open Positive.TheoremSix.Descent56
open scoped Classical
variable {X : ComplexVariety}

def Detected (Y : BirationalModel X) (x : X.scheme) (W : ComplexVariety) (hw : W.IsNormal)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (P : RationalWeilDivisor W.scheme) (KY M : WeilDivisor Y.variety.scheme)
    (u : ℚ) (i d k : ℕ) : Prop :=
  let A := rationalize W.scheme (lift p KY) - P
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let I := (X.scheme.toSpecΓ x).asIdeal
  let N := divMod W hw (rounded A (lift p M) u)
  letI := N.scalar f.spSections
  i + 1 < d ∧ ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ r ∈ I ∧
    let z := N.smulEnd (f.spSections r)
    ∃ (reg : ∀ y, Function.Injective (z y)) (b : z.range.quotient.H i),
      let j := (i : ℤ)+1
      let a := (exact_quotient z reg).conn (i := (i : ℤ)) rfl b
      a ≠ 0 ∧ (∀ s : Γ(X.scheme, ⊤), s • a = 0 → s ∈ I) ∧
      (∀ c, (reduce z).H i c ≠ b) ∧
      (∀ (B : Type) [CommRing B] (σ : Γ(X.scheme, ⊤) →+* B), σ.Flat → I.map σ ≠ ⊤ →
        ((pullback.fst f (Sp.map σ)).map𝒪.unitMod N).H j a ≠ 0) ∧
      (∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ∀ {Z : Scheme.{0}} {l : Z ⟶ W.scheme}
        {g : Z ⟶ Sp (Γ(X.scheme, ⊤) ⧸ (I ^ m))},
        IsPullback l g f (Sp.map (Ideal.Quotient.mk (I ^ m))) → (l.map𝒪.unitMod N).H j a ≠ 0) ∧
      ∃ (v : ℚ) (Q : WeilDivisor W.scheme) (z' : (divMod W hw Q).H j),
        0 < u ∧ u < v ∧ Tight W hw A (lift p M) u v j a Q z' ∧
        ∃ B L, Packet W hw (lift p KY) (lift p M) Q P v ((v-u).den*k)
          (ties A (lift p M) Q v) B L j z' ∧ AmpleMove W L ∧
          let J := ties A (lift p M) Q v
          let m := (v-u).den*k
          Nonempty ↥J.support ∧
          ∃ H U V D, AmpleWall W (lift p KY) Q J B L m H U V D ∧
            ∀ F : ↥J.support, AmpleEndpoint W hw (lift p KY) Q J B L m H U V D j z' (i+1) d F

theorem AmpleTrace.detected {Y : BirationalModel X} {x : X.scheme} {W : ComplexVariety}
    {hw : W.IsNormal} {p : W.scheme ⟶ Y.variety.scheme} [IsFinite p] [Etale p]
    {P : RationalWeilDivisor W.scheme} {KY M : WeilDivisor Y.variety.scheme}
    {u : ℚ} {i d k : ℕ} (h : AmpleTrace Y x W hw p P KY M u i d k) :
    Detected Y x W hw p P KY M u i d k := by
  obtain ⟨lt,r,hr,mem,reg,b,ha,ann,fail,flat,thick,v,Q,z',hu,hv,tight,B,L,pack,amp,all⟩ := h
  obtain ⟨F,hF⟩ := pack.2.1
  obtain ⟨H,U,V,D,wall,go⟩ := pack.ample_endpoints amp
  exact ⟨lt,r,hr,mem,reg,b,ha,ann,fail,flat,thick,v,Q,z',hu,hv,tight,B,L,pack,amp,
    ⟨⟨F,hF⟩⟩,H,U,V,D,wall,fun G ↦ go G (all G)⟩

variable [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

def AmpleLoss : Prop :=
  ∃ (s : ℕ) (S : Fin s → Y.variety.scheme.IdealSheafData)
    (E : WeilDivisor Y.variety.scheme) (l : ℕ), Supply Y x S E l ∧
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
          let k := l * Fraction60.common hQ t c
          let P := shiftBy (pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ)
            (lift p E) k
          rounded (rationalize Z (lift p KY) - P) (lift p M) u = lift p (rounded A M u) ∧
          Detected Y x W hw p P KY M u i d k

theorem with_supply {s l : ℕ} {S : Fin s → Y.variety.scheme.IdealSheafData}
    {E : WeilDivisor Y.variety.scheme} (a : Supply Y x S E l)
    (h : FixedLoss hX Y x) : AmpleLoss hX Y x := by
  obtain ⟨hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,_⟩ := h
  have := Y.proper
  have := dominant p
  let W := overBase (p ≫ Y.morphism)
  have hs : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  obtain ⟨eq,trace⟩ := a.fresh first log hg dim hs hu stable
  exact ⟨s,S,E,l,a,hx,hg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,u,hu,stable,near,eq,trace.detected⟩

theorem ample_loss (bad : LogLossAt hX Y x) :
    ∃ (W : BirationalModel X) (q : W.variety.scheme ⟶ Y.variety.scheme),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ W.morphism = q ≫ Y.morphism ∧
      AmpleLoss hX W x := by
  obtain ⟨W,q,pq,sq,bq,eq,loss,r,hr,ha,s,S,snc,away,cover⟩ := positive_lift hX Y x bad
  obtain ⟨E,l,a⟩ := supply_of_basic hr ha snc away cover
  exact ⟨W,q,pq,sq,bq,eq,with_supply hX W x a (fixed_loss hX W x loss)⟩

#print axioms AmpleTrace.detected
#print axioms with_supply
#print axioms ample_loss
end Q478.Power60
