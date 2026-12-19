import TestPower60Branch
import TestPower60AntiBoundary
import TestPower60AmpleLoss

/-! # The branch construction on an actual wall endpoint

The immersion, the denominator, all original labels and their pullbacks,
the line giving the root, and the cohomology class in the terminal sheaf
are fixed before picking the transverse section. In particular there is no
integrality hypothesis on the intersection. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Scheme.IdealSheafData Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {R K C Q J B L : WeilDivisor W.scheme}
    {m j d : ℕ} {T H D U A I : W.scheme.Line} {Z : Scheme.{0}} {i : Z ⟶ W.scheme} {q : ℤ}
    {a : (i.map𝒪.pullMod (divMod W hw R)).H q} {b : (divMod W hw Q).H q} {F : ↥J.support}

/-- The section `s` is fixed first, even as n tends to infinity. -/
def BranchData (W : ComplexVariety) (B : WeilDivisor W.scheme) (m : ℕ)
    (U A I : W.scheme.Line) {Z : Scheme.{0}} (i : Z ⟶ W.scheme) : Prop :=
  ∃ s : Z.Raw, BoundarySection B m i (i.lineMap I) s ∧
    ∀ᶠ n : ℕ in atTop, 1 < n ∧ ∃ (t : Z.Raw) (G : Z.IdealSheafData),
      ((i.lineMap A)^n).Reg t ∧ (∀ x, G.stalk x = Ideal.span {t x}) ∧
      Branch (i ≫ W.structural) (i.lineMap U) (m*n)
        (Option.elim · G (fun k : ↥B.support ↦ (centre k.val.1).comap i))
        (Option.elim · 1 (fun k ↦ (B k.val).toNat*n)) (t*s^n)

theorem AmpleRestriction.branch [IsProjective (i ≫ W.structural)]
    (geo : AmpleRestriction W hw R K C B L m T H D U A I i q a)
    (hm : 0 < m) (frac : ∀ G, 0 ≤ B G ∧ B G < (m : ℤ))
    (allS : W.structural.SNC (centres (J.support ∪ B.support)))
    (snc : (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i)) :
    BranchData W B m U A I i := by
  obtain ⟨s,hs⟩ := geo.boundary_section (J := J) frac allS snc
  exact ⟨s,hs,branch_sections snc geo.restricted.power hm geo.ample hs.reg hs.stalk hs.degrees⟩

/-- One and the same nonzero routed class, now expressed in the line model
whose residual factor has the prescribed branch section. -/
def BranchedEndpoint (W : ComplexVariety) (hw : W.IsNormal) (K Q J B L : WeilDivisor W.scheme)
    (m : ℕ) (H U A I : W.scheme.Line) (q : ℤ) (b : (divMod W hw Q).H q)
    (j d : ℕ) (F : ↥J.support) : Prop :=
  ∃ (w : Finset ↥J.support), F ∈ w ∧ j + w.card ≤ d ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ W.scheme) (_ : IsClosedImmersion i),
      i.ker = multiIdeal (centres J.support) (w : Set ↥J.support) ∧
      IsProjective (i ≫ W.structural) ∧ Smooth (i ≫ W.structural) ∧
      topologicalKrullDim Z + (w.card : WithBot ℕ∞) = topologicalKrullDim W.scheme ∧
      (j : WithBot ℕ∞) ≤ topologicalKrullDim Z ∧
      BranchData W B m U A I i ∧
      ∃ (D : W.scheme.Line)
        (e : (i.lineMap (H * U * D)).toMod.Equiv (i.map𝒪.pullMod (divMod W hw (Q-J+primeSum w))))
        (y : (i.lineMap (H * U * D)).toMod.H q),
        y ≠ 0 ∧ e.toHom.H q y ≠ 0 ∧ Route b F.val i (Q-J+primeSum w) (e.toHom.H q y) ∧
        AmpleRestriction W hw (Q-J+primeSum w) K (primeSum w) B L m
          (H * U * D) H D U A I i q (e.toHom.H q y)

theorem AmpleEndpoint.branched (ep : AmpleEndpoint W hw K Q J B L m H U A I q b j d F)
    (wall : AmpleWall W K Q J B L m H U A I)
    (allS : W.structural.SNC (centres (J.support ∪ B.support))) :
    BranchedEndpoint W hw K Q J B L m H U A I q b j d F := by
  obtain ⟨w,mem,bd,Z,i,ci,ker,pr,sm,snc,dim,deg,a,nz,route,D,geo⟩ := ep
  have br := geo.branch (J := J) wall.pos wall.frac allS snc
  obtain ⟨e,y,hy,eq⟩ := geo.transport
  subst a
  exact ⟨w,mem,bd,Z,i,ci,ker,pr,sm,dim,deg,br,D,e,y,hy,nz,route,geo⟩

#print axioms AmpleRestriction.branch
#print axioms AmpleEndpoint.branched
end Q478.Power60
