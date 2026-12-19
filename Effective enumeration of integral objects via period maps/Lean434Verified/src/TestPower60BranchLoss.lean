import TestPower60BranchData

/-! # A concrete obstruction only involving a projective SNC stratum

Remove the affine-base cohomology, the tower of thickenings and the varying
rounding parameters. A failure produces a nonempty intersection *on the
finite étale model*, a specified ambient adjoint line and a positive-degree
class in its restriction twisted by a root with affine complement. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60 Positive.TheoremSix.Descent56
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {K Q J B L : WeilDivisor W.scheme}
    {m j d : ℕ} {H U A I : W.scheme.Line} {q : ℤ}
    {b : (divMod W hw Q).H q} {F : ↥J.support}

/-- This statement does not involve the search program or any wall data.
The ambient line is a model of K plus the exact reduced intersection labels. -/
def StratumLoss (W : ComplexVariety) (K : WeilDivisor W.scheme) (d : ℕ) : Prop :=
  ∃ (S : Finset (PrimeDivisor W.scheme)) (w : Finset ↥S),
    w.Nonempty ∧ W.structural.SNC (centres S) ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ W.scheme) (_ : IsClosedImmersion i),
      i.ker = multiIdeal (centres S) (w : Set ↥S) ∧ IsProjective (i ≫ W.structural) ∧
      Smooth (i ≫ W.structural) ∧
      topologicalKrullDim Z + (w.card : WithBot ℕ∞) = topologicalKrullDim W.scheme ∧
      ∃ (G : W.scheme.Line) (c : Frames W), Models W (K + primeSum w) c G ∧
      ∃ (V : Z.Line) (ι : Type) (_ : Fintype ι) (D : ι → Z.IdealSheafData)
        (N : ℕ) (e : ι → ℕ) (s : Z.Raw), Branch (i ≫ W.structural) V N D e s ∧
        ∃ j : ℕ, 0 < j ∧ j + w.card ≤ d ∧ (j : WithBot ℕ∞) ≤ topologicalKrullDim Z ∧
          ∃ y : (i.lineMap G * V).toMod.H (j : ℤ), y ≠ 0

theorem BranchedEndpoint.stratum (ep : BranchedEndpoint W hw K Q J B L m H U A I q b j d F)
    (snc : W.structural.SNC (centres J.support)) (hp : 0 < j) (he : q = (j : ℤ)) :
    StratumLoss W K d := by
  obtain ⟨w,mem,bd,Z,i,ci,ker,pr,sm,dim,deg,⟨s,_,later⟩,D,e,y,hy,_,_,geo⟩ := ep
  obtain ⟨n,_,t,G,_,_,br⟩ := later.exists
  obtain ⟨h,hH⟩ := geo.ambient.canonical
  obtain ⟨k,hD⟩ := geo.ambient.selected
  have model := hH.mul hD hw
  have eq : i.lineMap (H * U * D) = i.lineMap (H * D) * i.lineMap U := by
    rw [mul_right_comm, map_mul]
  refine ⟨J.support,w,⟨F,mem⟩,snc,Z,i,ci,ker,pr,sm,dim,H*D,_,model,
    i.lineMap U,Option ↥B.support,inferInstance,_,m*n,_,_,br,j,hp,bd,deg,?_⟩
  rw [← eq,← he]
  exact ⟨y,hy⟩

variable {X : ComplexVariety} {Y : BirationalModel X} {x : X.scheme}
    {p : W.scheme ⟶ Y.variety.scheme} [IsFinite p] [Etale p]
    {P : RationalWeilDivisor W.scheme} {KY M : WeilDivisor Y.variety.scheme}
    {u : ℚ} {r k : ℕ}

theorem Detected.stratum (h : Detected Y x W hw p P KY M u r d k) :
    StratumLoss W (lift p KY) d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pack,_,⟨F⟩,_,_,_,_,wall,ep⟩ := h
  have br := (ep F).branched wall pack.2.2.2.1
  exact br.stratum pack.2.2.2.2.1 (Nat.succ_pos r) (by simp)

/-- The canonical divisor is the one coming from the original resolution
form. `p` is the actual cover witnessing the branch-count defect. -/
def BranchLoss (Y : BirationalModel X) (x : X.scheme) : Prop :=
  IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (KY : WeilDivisor Y.variety.scheme),
      IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
      ∃ (W : ComplexVariety) (_ : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
        (_ : IsFinite p) (_ : Etale p), W.structural = p ≫ Y.variety.structural ∧
        let r := Nat.card (branches (p ≫ Y.morphism) x)
        0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p ∧
          StratumLoss W (lift p KY) d

variable {hX : X.IsNormal}

theorem AmpleLoss.stratum (h : AmpleLoss hX Y x) : BranchLoss Y x := by
  obtain ⟨_,_,_,_,_,_,_,proj,sm,_,d,dim,ω,_,_,KY,_,_,_,_,_,_,_,_,_,first,
    Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,_,hw,_,_,_,_,_,_,trace⟩ := h
  have := Y.proper
  let W := overBase (p ≫ Y.morphism)
  refine ⟨proj,sm,d,dim,ω,KY,first.form,W,hw,p,fp,ep,?_,hr,hdiv,htwo,hlt,trace.stratum⟩
  change (p ≫ Y.morphism) ≫ X.structural = _
  rw [Category.assoc,Y.over_base]

#print axioms BranchedEndpoint.stratum
#print axioms Detected.stratum
#print axioms AmpleLoss.stratum
end Q478.Power60
