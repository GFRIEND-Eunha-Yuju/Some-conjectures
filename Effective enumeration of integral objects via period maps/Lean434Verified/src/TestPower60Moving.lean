import TestPower60Perturb
import TestFraction60Cartier
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

/-! # A moving divisor with both ampleness and generation

We retain a model, not a positivity claim in the numerical divisor group.
The order condition is recovered on the complement of the actual Cartier cut. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {V W : ComplexVariety} {D C E : WeilDivisor V.scheme} {H : V.scheme.Line}
    {f : Frames V} {n : ℕ}

theorem free_of_model (h : Models V D f H) (hg : H.GloballyGenerated) : FreeDiv V D := by
  intro x
  obtain ⟨a,v,I,_,_,cut,avoid⟩ := h.avoid hg (Set.finite_singleton x)
  let U : V.scheme.Opens := ⟨_,I.support.isClosed.isOpen_compl⟩
  refine ⟨U,(avoid x rfl).2,v,fun F ↦ ?_,fun F hF ↦ ?_⟩
  · have hn := cut.nonneg F
    rwa [Finsupp.add_apply,principalDivisor_apply] at hn
  · have he := cut.coeff F
    rw [colength_eq_zero.mpr (show F.1 ∉ I.support from hF),Finsupp.add_apply,
      principalDivisor_apply] at he
    simpa using he.symm

def AmpleMove (V : ComplexVariety) (D : WeilDivisor V.scheme) : Prop :=
  ∃ (f : Frames V) (H : V.scheme.Line), Models V D f H ∧ H.IsAmple ∧ H.GloballyGenerated

theorem AmpleMove.free (h : AmpleMove V D) : FreeDiv V D := by
  obtain ⟨_,_,hd,_,hg⟩ := h
  exact free_of_model hd hg

theorem AmpleMove.scale (h : AmpleMove V D) (hn : V.IsNormal) (k : ℕ) (hk : 0 < k) :
    AmpleMove V (k • D) := by
  obtain ⟨_,_,hd,ha,hg⟩ := h
  exact ⟨_,_,hd.pow hn k,ha.pow hk,hg.pow k⟩

theorem AmpleMove.add_free (h : AmpleMove V D) (hn : V.IsNormal) (hc : FreeDiv V C) :
    AmpleMove V (D+C) := by
  obtain ⟨_,_,hd,ha,hg⟩ := h
  obtain ⟨_,ch⟩ := charts_of_equations hc.equations
  obtain ⟨_,hm⟩ := ch.model hn
  have gen := hm.generated hn hc
  exact ⟨_,_,hd.mul hm hn,ha.mul_globallyGenerated gen,hg.mul gen⟩

theorem AmpleMove.cover (h : AmpleMove V D) (hn : V.IsNormal) (hw : W.IsNormal)
    (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] : AmpleMove W (lift p D) := by
  obtain ⟨_,_,hd,ha,hg⟩ := h
  have hp := hd.cover hn hw p
  exact ⟨_,_,hp,ha.pull_affine p,hp.generated hw ((free_of_model hd hg).cover hn W hw p)⟩

/-- Take the power *before* selecting the perturbation denominator, so its
possibly large coefficients are included in the strict bound. -/
theorem anti_multiple (hn : V.IsNormal) (hd : Models V (-E) f H) (ha : H.IsAmple)
    (he : ∀ F, 0 ≤ E F) :
    ∃ (r n : ℕ), 0 < r ∧ 0 < n ∧ AmpleMove V (-(r • E)) ∧
      (∀ F, 0 ≤ (r • E) F) ∧ (∀ F, (r • E) F < (n : ℤ)) ∧
      (∀ F, E F = 0 ↔ (r • E) F = 0) := by
  obtain ⟨r,hr,hg⟩ := ha.exists_globallyGenerated
  obtain ⟨n,hp,hs⟩ := strict_bound (r • E)
  have h := hd.pow hn r
  rw [smul_neg] at h
  refine ⟨r,n,hr,hp,⟨_,_,h,ha.pow hr,hg⟩,?_,hs,?_⟩
  · intro F
    rw [Finsupp.smul_apply,nsmul_eq_mul]
    exact mul_nonneg (Int.natCast_nonneg _) (he F)
  · intro F
    simp [Finsupp.smul_apply,hr.ne']

#print axioms free_of_model
#print axioms AmpleMove.free
#print axioms AmpleMove.scale
#print axioms AmpleMove.add_free
#print axioms AmpleMove.cover
#print axioms anti_multiple
end Q478.Power60
