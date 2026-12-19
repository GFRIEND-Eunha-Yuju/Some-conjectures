import TestFraction60Obstruction

noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
open Q478.Torsion59 Positive.TheoremSix.Descent56

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

/-- The selected member is one of the two *marked* walls. Its adjoint line
is the product of the pullbacks of the line for KY and the root downstairs.
This is a necessary obstruction, not an assertion that such a loss exists. -/
def FractionLoss : Prop :=
  ∃ hx : IsClosed ({x} : Set X.scheme), genericPoint X.scheme ≠ x ∧
    IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧ LogPoint Y x hx ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
      (KY M : WeilDivisor Y.variety.scheme) (t c : ℚ) (n : ℕ)
      (T : Fin n → Y.variety.scheme.IdealSheafData) (Bt Lt Bc Lc : WeilDivisor Y.variety.scheme),
      First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc ∧
      let A := discrepancy hX K hQ Y KY
      let m := common hQ t c
      ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z)
        (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
        letI := Y.proper
        letI := dominant p
        let W := overBase (p ≫ Y.morphism)
        let r := Nat.card (branches (p ≫ Y.morphism) x)
        0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p ∧
        jumpRank W (lift p (rounded A M t)) (lift p (rounded A M c)) = r ∧
        W.structural.SNC (fun l ↦ (T l).comap p) ∧
        ∃ (hw : W.IsNormal) (i : ℕ) (u : ℚ) (B L : WeilDivisor Y.variety.scheme),
          ((u = t ∧ B = Bt ∧ L = Lt) ∨ (u = c ∧ B = Bc ∧ L = Lc)) ∧
          let D := rounded A M u
          let Q := rationalize X.scheme K + 0
          let g := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
          let I := (X.scheme.toSpecΓ x).asIdeal
          let N := divMod W hw (lift p D)
          Stable g I N i ∧ ¬ DiesNear g I N i ∧
          Cleared Y.variety KY M D (pullbackQCartier hX Y.morphism Q hQ) u m B L ∧
          Cleared W (lift p KY) (lift p M) (lift p D) (pullbackQCartier hX (p ≫ Y.morphism) Q hQ)
            u m (lift p B) (lift p L) ∧
          ∃ (k f a j : Frames Y.variety) (H R S J : Y.variety.scheme.Line),
            Models Y.variety KY k H ∧ Root Y.variety D KY B L m f a j R S J ∧
            Models W (lift p KY) (pullFrames (W := W) p k) (p.lineMap H) ∧
            Root W (lift p D) (lift p KY) (lift p B) (lift p L) m
              (pullFrames (W := W) p f) (pullFrames (W := W) p a) (pullFrames (W := W) p j)
              (p.lineMap R) (p.lineMap S) (p.lineMap J) ∧
            let F := p.lineMap H * p.lineMap R
            Models W (lift p D) (pullFrames (W := W) p k * pullFrames (W := W) p f) F ∧
            Nonempty (F.toMod.Equiv N) ∧ Killed g I F i

theorem of_stable_loss (bad : StableLoss hX Y x) : FractionLoss hX Y x := by
  obtain ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,KY,M,c,t,hKY,hM,ht,htc,⟨n,T,snc,ir,off⟩,
    lo,bef,crit,step,rk,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,rank,hw,i,u,hu,stable,near⟩ := bad
  have := Y.proper
  have := dominant p
  let W := overBase (p ≫ Y.morphism)
  obtain ⟨Bt,Lt,Bc,Lc,first⟩ := on_fixed hk log hKY hM ht htc snc ir off lo bef crit step rk
  obtain ⟨_,sncUp,_,_,_⟩ := first.upstairs p
  let Q := rationalize X.scheme K + 0
  let A := discrepancy hX K hQ Y KY
  have sel : ∃ B L, ((u = t ∧ B = Bt ∧ L = Lt) ∨ (u = c ∧ B = Bc ∧ L = Lc)) ∧
      Cleared Y.variety KY M (rounded A M u) (pullbackQCartier hX Y.morphism Q hQ) u
        (common hQ t c) B L := by
    rcases hu with rfl|rfl
    · exact ⟨Bt,Lt,Or.inl ⟨rfl,rfl,rfl⟩,first.pair.left⟩
    · exact ⟨Bc,Lc,Or.inr ⟨rfl,rfl,rfl⟩,first.pair.right⟩
  obtain ⟨B,L,which,cl⟩ := sel
  obtain ⟨k,hkY⟩ := charts_of_equations (smooth_equation Y.variety KY)
  obtain ⟨H,hH⟩ := hkY.model Y.normal
  obtain ⟨f,a,j,R,S,J,root⟩ := cl.root Y.normal
  have up := cl.cover hX Y.morphism hQ Y.normal hw (W := W) p
  have hkUp := hH.cover Y.normal hw (W := W) p
  have rtUp := root.cover Y.normal hw (W := W) p
  have adj := rtUp.adjoint hw hkUp
  obtain ⟨e⟩ := adj.equiv hw
  exact ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,KY,M,t,c,n,T,Bt,Lt,Bc,Lc,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,rank,sncUp,hw,i,u,B,L,which,stable,near,cl,up,
    k,f,a,j,H,R,S,J,hH,root,hkUp,rtUp,adj,⟨e⟩,killed_of_stable e stable⟩

theorem fraction_loss (bad : LogLossAt hX Y x) : FractionLoss hX Y x :=
  of_stable_loss hX Y x (stable_loss hX Y x bad)

#print axioms FractionLoss
#print axioms of_stable_loss
#print axioms fraction_loss
end Q478.Fraction60
