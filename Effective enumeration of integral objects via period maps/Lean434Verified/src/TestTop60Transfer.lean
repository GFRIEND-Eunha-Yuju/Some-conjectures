import TestTop60Compare

/-! Cohomology of the ordinary top exterior power with simple poles.
The source line, section, and identification with log forms are constructed. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Geo
set_option autoImplicit false
set_option maxHeartbeats 280000
attribute [local irreducible] Cx.H Cx.Hom.H CxSh.sectionCx CxSh.god

private lemma unit_stalk {X : Scheme.{0}} (M : ModSh.{0,0,0} X.𝒪)
    {L : X.Line} {a : X.Raw} (ha : L.Reg a) (x : X) (h : IsUnit (a x)) :
    Bijective (M.smulMap a ha x) := h.smul_bijective

variable {K : Type} [Field K] (B : SNC K) {d : ℕ}
variable [HodgeComparison] (s : K →+* ℂ)
include s

/-- Any modification of the target sheaf that is an isomorphism off the
boundary is injective on cohomology, now with the ordinary determinant
and one pole along each boundary component as the source. -/
theorem wedge_injective (hd : ∀ x, B.bar.π.rdim x ≤ d) :
    ∃ (L : B.bar.X.Line) (a : B.bar.X.Raw), L.Reg a ∧
      (∀ x, (boundaryIdeal B).stalk x = Ideal.span {a x}) ∧
      ∀ {P : ModSh.{0,0,0} B.bar.X.𝒪} (u : ((ordinaryWedge B d).twist L).Hom P),
        (∀ x, (∀ i, x ∉ (B.D i).support) → Bijective (u x)) →
        ∀ q : ℤ, Injective (u.H q) := by
  obtain ⟨L,a,ha,e,he,_⟩ := compare_wedge B hd
  refine ⟨L,a,ha,he,?_⟩
  intro P u hu q
  have hh := pole_injective B s hd (u.comp e.symm.toHom)
    (fun x hx ↦ (hu x hx).comp (e.symm x).bijective) q
  rw [ModSh.Hom.comp_H] at hh
  have hb := e.symm.toHom.bijective_H (fun x ↦ (e.symm x).bijective) q
  intro x y h
  obtain ⟨x,rfl⟩ := hb.surjective x
  obtain ⟨y,rfl⟩ := hb.surjective y
  exact congrArg (e.symm.toHom.H q) (hh h)

/-- No target or additional divisor data need be supplied: arbitrary
multiplicities of the extra poles, with a fixed source for all of them. -/
theorem wedge_powers (hd : ∀ x, B.bar.π.rdim x ≤ d) :
    ∃ (L : B.bar.X.Line) (a : B.bar.X.Raw), L.Reg a ∧
      (∀ x, (boundaryIdeal B).stalk x = Ideal.span {a x}) ∧
      ∀ (t : Finset B.Label) (ν : B.Label → ℕ),
      ∃ (J : B.bar.X.Line) (c : B.bar.X.Raw) (hc : J.Reg c),
      (∀ x, (poles B t ν).stalk x = Ideal.span {c x}) ∧
      ∀ (n : ℕ) (q : ℤ),
        Injective ((((ordinaryWedge B d).twist L).smulMap (c ^ n) (hc.pow n)).H q) := by
  obtain ⟨L,a,ha,he,hi⟩ := wedge_injective B s hd
  refine ⟨L,a,ha,he,fun t ν ↦ ?_⟩
  obtain ⟨J,c,hc,eq⟩ := (poles_cartier B t ν).exists_line
  refine ⟨J,c,hc,eq,fun n ↦ hi (((ordinaryWedge B d).twist L).smulMap (c ^ n) (hc.pow n)) ?_⟩
  intro x hx
  have h := Ideal.span_singleton_eq_top.mp ((eq x).symm.trans (poles_off B t ν x hx))
  exact unit_stalk _ (hc.pow n) x (h.pow n)

end Q478.Top60
