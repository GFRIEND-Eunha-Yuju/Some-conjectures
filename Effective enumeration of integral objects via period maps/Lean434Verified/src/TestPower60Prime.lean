import TestPower60Layer

/-! # From the canonical thickenings to one reduced prime upstairs

No flatness is requested of a closed thickening.  Both conclusions use the
original class, and the map to a sufficiently deep thickening kills the
inclusion from the corresponding translated rounding. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58 Q478.Torsion59
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

lemma not_lift {Z : Scheme.{0}} {M N : ModSh.{0,0,0} Z.𝒪} (u : M.Hom N) (T : N.Sub)
    (le : u.range ≤ T) (j : ℤ) (a : N.H j) (det : T.mkQ.H j a ≠ 0) :
    ∀ b, u.H j b ≠ a := by
  have h : T.mkQ.comp u = 0 := by
    ext z : 2
    apply LinearMap.ext
    intro x
    change T.mkQ z (u z x) = 0
    rw [ModSh.Sub.mkQ_stalk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact le z ⟨x,rfl⟩
  rintro b rfl
  apply det
  rw [← AddMonoidHom.comp_apply,← ModSh.Hom.comp_H,h,ModSh.Hom.zero_H]
  rfl

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    [IsProjective Y.morphism] [Smooth Y.variety.structural]
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    (log : LogPoint Y x hx) (M : WeilDivisor Y.variety.scheme)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) (pos : ∀ E, 0 ≤ M E)
    (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (hstruct : W.structural = p ≫ Y.variety.structural)
include log hm pos hstruct

theorem prime_of_point (A : RationalWeilDivisor W.scheme) (u : ℚ) (j : ℤ)
    (a : (divMod W hw (rounded A (lift p M) u)).H j)
    (ann :
      letI := (divMod W hw (rounded A (lift p M) u)).scalar ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ).spSections
      ∀ s : Γ(X.scheme, ⊤), s • a = 0 → s ∈ (X.scheme.toSpecΓ x).asIdeal) :
    let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
    let I := (X.scheme.toSpecΓ x).asIdeal
    let N := divMod W hw (rounded A (lift p M) u)
    (∃ n : ℕ, 0 < n ∧ ∀ m ≥ n, (multiples f N (I ^ m)).mkQ.H j a ≠ 0) ∧
    OnPrime W hw A (lift p M) u j a := by
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let D := rounded A (lift p M) u
  let N := divMod W hw D
  let I := (X.scheme.toSpecΓ x).asIdeal
  have : Smooth W.structural := by rw [hstruct]; infer_instance
  have hv : N.VB := fun z ↦ (line W hw D (smooth_equation W D) z).vbAt
  have : IsNoetherianRing Γ(X.scheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X.scheme⟩
  have := Y.proper
  have : IsProjective (p ≫ Y.morphism) := by
    obtain ⟨_,ha⟩ := IsProjective.exists_isAmple Y.morphism
    exact (ha.pull_affine p).isProjective _
  have : IsProjective f := IsProjective.comp _ X.scheme.toSpecΓ
  have det := detect f I (point_max x hx) N hv.fp j a ann
  refine ⟨det,?_⟩
  obtain ⟨n,_,hn⟩ := det
  have pm : ∀ F, 0 ≤ lift p M F := fun F ↦ pos (down p F)
  have le : u ≤ u + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hh := round_le A (lift p M) pm le
  have hsub := range_le_power Y x hx log M hm W hw p D (rounded A (lift p M) (u+n)) hh n
    (shift W A (lift p M) u n)
  exact single_layer W hw A (lift p M) u pm _ le j a (not_lift _ _ hsub _ a (hn n le_rfl))

#print axioms not_lift
#print axioms prime_of_point
end Q478.Power60
