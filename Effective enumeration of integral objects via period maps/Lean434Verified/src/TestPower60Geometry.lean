import TestPower60Stratum

/-! # Geometry of the same prime on an étale cover

Split the inverse images of the original labels.  Keep the association to the
original labels and all the remaining transverse intersections on the divisor.
No assumption of geometric irreducibility on the pulled-back labels is used. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    [IsProjective Y.morphism] (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    (W : ComplexVariety) (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (hs : W.structural = p ≫ Y.variety.structural)
    {n : ℕ} {T : Fin n → Y.variety.scheme.IdealSheafData}
    (snc : Y.variety.structural.SNC T)
    (M : WeilDivisor Y.variety.scheme)
    (off : ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (T k).support) → M E = 0)
    (atx : ∀ E : PrimeDivisor Y.variety.scheme, 0 < M E → Y.morphism E.1 = x)

/-- The selected component is unique at the generic point. -/
def Geometry (T : Fin n → Y.variety.scheme.IdealSheafData)
    (R : WeilDivisor W.scheme) (F : PrimeDivisor W.scheme) : Prop :=
  let i := embed R (R - Finsupp.single F 1)
  Y.morphism (p F.1) = x ∧ IsProjective (i ≫ W.structural) ∧ Smooth (i ≫ W.structural) ∧
  ∃ (m : ℕ) (B : Fin m → W.scheme.IdealSheafData) (q : Fin m → Fin n),
    Splitting (fun k ↦ (T k).comap p) B q ∧ W.structural.SNC B ∧
    (∀ k, IsIrreducible ((B k).support : Set W.scheme)) ∧
    (∀ G, 0 < lift p M G → ∃ l, G.1 ∈ (B l).support) ∧
    ∃ k, F.1 ∈ (B k).support ∧ (∀ l, F.1 ∈ (B l).support → l = k) ∧ i.ker = B k ∧
      (i ≫ W.structural).SNC (fun l : {l // l ≠ k} ↦ (B l.val).comap i)

include hx hs snc off atx in
theorem geometry (R : WeilDivisor W.scheme) (F : PrimeDivisor W.scheme) (hF : 0 < lift p M F) :
    Geometry Y x W p M T R F := by
  have s : W.structural.SNC (fun k ↦ (T k).comap p) := by rw [hs]; exact snc.precomp p
  obtain ⟨m,B,q,hB,ir,sp⟩ := s.split
  have covers (G) (h : 0 < lift p M G) : ∃ l, G.1 ∈ (B l).support := by
    by_contra! hc
    apply h.ne'
    apply off (down p G)
    intro k
    have hg := (sp.forall_notMem G.1).mpr hc k
    rw [support_comap] at hg
    exact hg
  obtain ⟨k,hk⟩ := covers F hF
  have hf : Y.morphism (p F.1) = x := atx (down p F) hF
  obtain ⟨ker,sm,rest⟩ := smooth_prime W hB ir R F k hk
  exact ⟨hf,projective_prime Y x hx W p hs R F hf,sm,m,B,q,sp,hB,ir,covers,k,hk,
    fun _ hl ↦ hB.unique_of_coheight F.2 hl hk,ker,rest⟩

#print axioms Geometry
#print axioms geometry
end Q478.Power60
