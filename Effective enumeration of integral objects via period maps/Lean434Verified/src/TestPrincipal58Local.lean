import TestPrincipal58Log

/-! One actual section from the base gives a local equation for the whole
point divisor, simultaneously for every prime meeting the chart. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.Vanish57
open private ord_section from TestPrincipal58Orders
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    {M : WeilDivisor Y.variety.scheme}

/-- The quantifier over primes comes *after* the choice of one base section
and one affine neighbourhood. This is stronger than separate minimizers. -/
theorem local_equation (hc : ((pointIdeal x hx).comap Y.morphism).IsCartier)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) (y : Y.variety.scheme) :
    ∃ (s : Γ(X.scheme, ⊤)) (U : Y.variety.scheme.affineOpens),
      s ≠ 0 ∧ x ∉ X.scheme.basicOpen s ∧ y ∈ U.1 ∧
      (∀ z ∈ U.1, ((pointIdeal x hx).comap Y.morphism).stalk z =
        Ideal.span {Y.variety.scheme.germOs ⊤ z trivial (Y.morphism.appTop s)}) ∧
      ∀ E : PrimeDivisor Y.variety.scheme, E.1 ∈ U.1 →
        Y.variety.scheme.ord (Y.variety.scheme.germToFunctionField ⊤ (Y.morphism.appTop s)) E.1 = M E := by
  obtain ⟨s,hs,hx',hg⟩ := point_generator x hx Y.morphism hc y
  let t := Y.morphism.appTop s
  have hr := Y.variety.scheme.regOn_rawOf ⊤ t y trivial
  have he := (hc.fg.fgAt y).eventually_eq (fgAt_span_singleton hr)
    (by rw [Y.variety.scheme.rawOf_apply t (show y ∈ (⊤ : Y.variety.scheme.Opens) from trivial)]; exact hg)
  obtain ⟨U,hy,hU⟩ := Scheme.IdealSheafData.exists_affine_nhds he
  have eq (z) (hz : z ∈ U.1) : ((pointIdeal x hx).comap Y.morphism).stalk z =
      Ideal.span {Y.variety.scheme.germOs ⊤ z trivial t} := by
    rw [← Y.variety.scheme.rawOf_apply t (show z ∈ (⊤ : Y.variety.scheme.Opens) from trivial)]
    exact hU z hz
  refine ⟨s,U,hs,hx',hy,eq,fun E hE ↦ ?_⟩
  have em := (hm E).unique (point_order Y.variety Y.morphism x hx hc E)
  rw [em, (ord_section Y.variety E _ (pull_nonzero Y.morphism s hs)).1,
    colength, eq _ hE]
  rfl

#print axioms local_equation
end Q478.Principal58
