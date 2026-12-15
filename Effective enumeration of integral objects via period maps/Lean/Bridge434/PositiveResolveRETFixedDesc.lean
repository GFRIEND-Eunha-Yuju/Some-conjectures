import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import Mathlib.AlgebraicGeometry.Normalization

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem resolve_appTop_surj {Y N : Scheme.{0}} [IsAffine N] (r : Y ⟶ N)
    [IsProper r] (hr : IntegralLLP r) : Function.Surjective r.appTop.hom := by
  letI := r.appTop.hom.toAlgebra
  have := hr.ic_appTop
  intro y
  apply IsIntegrallyClosedIn.isIntegral_iff.mp
  exact isIntegral_appTop_of_universallyClosed r y

theorem resolve_fixed_desc {T Y N B : Scheme.{0}} [IsAffine N] (p : T ⟶ Y)
    (r : Y ⟶ N) [IsProper r] (hr : IntegralLLP r) (v : T ⟶ B) (hv : IntegralLLP v)
    (q : B ⟶ N) (hw : v ≫ q = p ≫ r) (x : Γ(B, ⊤))
    (h : ∃ y : Γ(Y, ⊤), p.appTop y = v.appTop x) :
    ∃ a : Γ(N, ⊤), q.appTop a = x := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨a, ha⟩ := resolve_appTop_surj r hr y
  refine ⟨a, hv.appTop_injective ?_⟩
  have e := congrArg (fun f : T ⟶ N => f.appTop) hw
  simp only [Scheme.Hom.comp_appTop] at e
  exact (ConcreteCategory.congr_hom e a).trans
    ((congrArg (fun z => p.appTop z) ha).trans hy)

#print axioms resolve_fixed_desc
end Positive

