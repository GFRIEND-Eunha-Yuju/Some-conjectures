import TestEtale53Comparison
import GenericQuotient

/-! # Invariant-ring charts give the comparison and descent

Use the actual quotient of an affine smooth source. Finiteness, surjectivity,
periods and the single group element matching two complex points are all
proved, not input. Only a point of the underlying topological image is needed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
open Comparison50 Comparison51
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open Positive.Active.GenericQuotient
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

private theorem action_period (G R : Type) [Group G] [Finite G] [CommRing R]
    [MulSemiringAction G R] (g : G) (D : End (Sp R)) (hD : D = actionMap G R g) :
    ∃ n : ℕ, 0 < n ∧ D ^ n = 1 := by
  have pow (n : ℕ) : D ^ n = actionMap G R (g ^ n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,End.one_def,action_one]
    | succ n ih => rw [pow_succ,End.mul_def,ih,hD,action_mul,pow_succ']
  exact ⟨orderOf g,orderOf_pos g,by rw [pow,pow_orderOf_eq_one,action_one]; rfl⟩

variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {v : I ⟶ Sp ℂ} {P : Resolution.Model v} {p : P.Y ⟶ X}

/-- The ring and finite group can vary with the singular point. In particular
no algebraic or topological conclusion about resolution fibres is assumed. -/
theorem comparison_of_invariants (hp : P.Resolves i π p) (hd : DenseRange i)
    (charts : ∀ x : π.An s₀, x.val.support ∉ π.smoothLocus →
      ∃ (G R : Type) (_ : Group G) (_ : Finite G) (_ : CommRing R) (_ : MulSemiringAction G R)
        (j : Sp (FixedPoints.subring R G) ⟶ X), Etale j ∧ x.val.support ∈ range j ∧
          Smooth (quotientMap G R ≫ j ≫ π)) : ExceptionalComparison i hp.over s₀ := by
  apply comparison_of_quotients hp hd
  intro x hx
  obtain ⟨G,R,gg,fg,cr,act,j,ej,hj,sm⟩ := charts x hx
  have fin : IsFinite (quotientMap G R) := by
    refine (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr
      ⟨?_,locallyOfFiniteType_of_comp _ (j ≫ π)⟩
    exact IsIntegralHom.SpecMap_iff.mpr (integral_inclusion G R).1
  have sur : Surjective (quotientMap G R) := ⟨surjective_map G R⟩
  obtain ⟨y,hy⟩ := (j.mem_range_an rfl x).mpr hj
  refine ⟨_,_,inferInstance,j,ej,y,quotientMap G R,fin,sur,sm,G,fg,actionMap G R,hy,
    action_quotient G R,(fun g ↦ action_period G R g _ rfl),?_⟩
  intro a b hab
  obtain ⟨g,hg⟩ := (fiber_iff_orbit G a.val.hom b.val.hom).mp (congrArg Scheme.pt.hom hab)
  exact ⟨g,Scheme.pt.ext hg⟩

-- Downstream check against the original descent theorem on the same resolution.
example {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {period : π.An s₀ → Set (Fil V)}
    (hp : P.Resolves i π p) (hd : DenseRange i)
    (charts : ∀ x : π.An s₀, x.val.support ∉ π.smoothLocus →
      ∃ (G R : Type) (_ : Group G) (_ : Finite G) (_ : CommRing R) (_ : MulSemiringAction G R)
        (j : Sp (FixedPoints.subring R G) ⟶ X), Etale j ∧ x.val.support ∈ range j ∧
          Smooth (quotientMap G R ≫ j ≫ π))
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (hl : LocalLifts M (period ∘ p.an hp.over)) :
    AtlasLifts M period :=
  klt_descent hp hd (comparison_of_invariants hp hd charts) hf hl

#print axioms comparison_of_invariants
end Positive.TheoremSix.Etale53
