import TestPower60Later

/-! # The ample moving line on the actual routed intersections

Choose the root before the prime or route. Only the selected divisor model
varies with the sum. The line representing K is ambient: no identification
with a canonical line of the intersection, and no vanishing, is asserted. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {K M Q J B L : WeilDivisor W.scheme}
    {P : RationalWeilDivisor W.scheme} {v : ℚ} {m j d : ℕ} {q : ℤ}
    {b : (divMod W hw Q).H q} {F : ↥J.support} {H U A I : W.scheme.Line}

/-- A single model of K and one ample root for every reduced terminal sum. -/
structure AmpleWall (W : ComplexVariety) (K Q J B L : WeilDivisor W.scheme) (m : ℕ)
    (H U A I : W.scheme.Line) : Prop where
  pos : 0 < m
  frac : ∀ G, 0 ≤ B G ∧ B G < (m : ℤ)
  canonical : ∃ h, Models W K h H
  root : ∃ f g k, Root W (Q - J) K B L m f g k U A I
  ample : A.IsAmple
  terminal : ∀ w : Finset ↥J.support,
    let C := primeSum w
    let R := Q - J + C
    m • (R - K - C) - B = L ∧
      ∃ D, WallAdjunction W R K C B L m (H * U * D) H D U A I

/-- Ambient smoothness comes from the joint SNC condition of the packet. -/
theorem Packet.ample_wall (pack : Packet W hw K M Q P v m J B L q b) (ha : AmpleMove W L) :
    ∃ H U A I, AmpleWall W K Q J B L m H U A I := by
  have := pack.2.2.2.1.smooth
  obtain ⟨f,g,k,U,A,I,r,amp⟩ := root_ample hw pack.1.clear ha
  obtain ⟨h,ch⟩ := charts_of_equations (smooth_equation W K)
  obtain ⟨H,hk⟩ := ch.model hw
  refine ⟨H,U,A,I,pack.1.clear.pos,pack.1.frac,⟨h,hk⟩,⟨f,g,k,r⟩,amp,?_⟩
  intro w C R
  have hr : R = Q - J + C := rfl
  obtain ⟨_,cd⟩ := charts_of_equations (smooth_equation W C)
  obtain ⟨D,hd⟩ := cd.model hw
  exact ⟨(pack.1.terminal hr).2,D,adjunction_of_root hw hr r hk hd⟩

/-- The equality at the end of `transport` fixes the original class, not
merely a nonzero element of an isomorphic group. -/
structure AmpleRestriction (W : ComplexVariety) (hw : W.IsNormal)
    (R K C B L : WeilDivisor W.scheme) (m : ℕ) (T H D U A I : W.scheme.Line)
    {Z : Scheme.{0}} (i : Z ⟶ W.scheme) (q : ℤ)
    (a : (i.map𝒪.pullMod (divMod W hw R)).H q) : Prop where
  equation : m • (R - K - C) - B = L
  ambient : WallAdjunction W R K C B L m T H D U A I
  restricted : RestrictedAdjunction W hw R K C B L m i (i.lineMap T) (i.lineMap H)
    (i.lineMap D) (i.lineMap U) (i.lineMap A) (i.lineMap I)
  ample : (i.lineMap A).IsAmple
  power : (i.lineMap T / i.lineMap D / i.lineMap H)^m = i.lineMap I * i.lineMap A
  transport : ∃ (e : (i.lineMap T).toMod.Equiv (i.map𝒪.pullMod (divMod W hw R)))
    (y : (i.lineMap T).toMod.H q), y ≠ 0 ∧ e.toHom.H q y = a

/-- Fix the model of the selected sum before the immersion and class. In
particular this works directly with already unpacked endpoint witnesses. -/
theorem AmpleWall.restrict (wall : AmpleWall W K Q J B L m H U A I)
    (hw : W.IsNormal) (w : Finset ↥J.support) :
    ∃ D, ∀ {Z : Scheme.{0}} (i : Z ⟶ W.scheme) [IsClosedImmersion i] (q : ℤ)
      (a : (i.map𝒪.pullMod (divMod W hw (Q - J + primeSum w))).H q), a ≠ 0 →
      AmpleRestriction W hw (Q - J + primeSum w) K (primeSum w) B L m
        (H * U * D) H D U A I i q a := by
  obtain ⟨eq,D,adj⟩ := wall.terminal w
  refine ⟨D,?_⟩
  intro Z i _ q a nz
  have re := adj.restrict hw i
  refine ⟨eq,adj,re,wall.ample.pull_affine i,?_,re.transport q a nz⟩
  rw [re.strip,re.power]

/-- The witnesses of `Endpoint`, with the restriction on precisely its
immersion, reduced sum and routed class, in precisely its degree. -/
def AmpleEndpoint (W : ComplexVariety) (hw : W.IsNormal) (K Q J B L : WeilDivisor W.scheme)
    (m : ℕ) (H U A I : W.scheme.Line) (q : ℤ) (b : (divMod W hw Q).H q)
    (j d : ℕ) (F : ↥J.support) : Prop :=
  ∃ (w : Finset ↥J.support), F ∈ w ∧ j + w.card ≤ d ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ W.scheme) (_ : IsClosedImmersion i),
      i.ker = multiIdeal (centres J.support) (w : Set ↥J.support) ∧
      IsProjective (i ≫ W.structural) ∧ Smooth (i ≫ W.structural) ∧
      (i ≫ W.structural).SNC (fun G : ↥B.support ↦ (centre G.val.1).comap i) ∧
      topologicalKrullDim Z + (w.card : WithBot ℕ∞) = topologicalKrullDim W.scheme ∧
      (j : WithBot ℕ∞) ≤ topologicalKrullDim Z ∧
      ∃ a : (i.map𝒪.pullMod (divMod W hw (Q - J + primeSum w))).H q,
        a ≠ 0 ∧ Route b F.val i (Q - J + primeSum w) a ∧
        ∃ D, AmpleRestriction W hw (Q - J + primeSum w) K (primeSum w) B L m
          (H * U * D) H D U A I i q a

theorem Endpoint.ample (ep : Endpoint W hw Q J B q b j d F)
    (wall : AmpleWall W K Q J B L m H U A I) :
    AmpleEndpoint W hw K Q J B L m H U A I q b j d F := by
  obtain ⟨w,mem,bd,Z,i,ci,ker,pr,sm,snc,dim,deg,a,nz,route⟩ := ep
  obtain ⟨D,res⟩ := wall.restrict hw w
  exact ⟨w,mem,bd,Z,i,ci,ker,pr,sm,snc,dim,deg,a,nz,route,D,res i q a nz⟩

theorem AmpleEndpoint.endpoint (ep : AmpleEndpoint W hw K Q J B L m H U A I q b j d F) :
    Endpoint W hw Q J B q b j d F := by
  obtain ⟨w,mem,bd,Z,i,ci,ker,pr,sm,snc,dim,deg,a,nz,route,_⟩ := ep
  exact ⟨w,mem,bd,Z,i,ci,ker,pr,sm,snc,dim,deg,a,nz,route⟩

/-- One choice on W upgrades every endpoint, without repeating the sweep. -/
theorem Packet.ample_endpoints (pack : Packet W hw K M Q P v m J B L q b) (ha : AmpleMove W L) :
    ∃ H U A I, AmpleWall W K Q J B L m H U A I ∧
      ∀ {j d : ℕ} (F : ↥J.support), Endpoint W hw Q J B q b j d F →
        AmpleEndpoint W hw K Q J B L m H U A I q b j d F := by
  obtain ⟨H,U,A,I,wall⟩ := pack.ample_wall ha
  exact ⟨H,U,A,I,wall,fun _ ep ↦ ep.ample wall⟩

#check Packet.ample_endpoints
#check AmpleWall.restrict
#check AmpleRestriction.restricted
#check AmpleRestriction.power
#check AmpleRestriction.transport
#print axioms AmpleWall
#print axioms Packet.ample_wall
#print axioms AmpleRestriction
#print axioms AmpleWall.restrict
#print axioms AmpleEndpoint
#print axioms Endpoint.ample
#print axioms AmpleEndpoint.endpoint
#print axioms Packet.ample_endpoints
end Q478.Power60
