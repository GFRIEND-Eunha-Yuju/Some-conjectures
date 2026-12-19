import TestTorsion59Div
import Mathlib.Algebra.Module.Torsion.Basic

/-! One regular function suffices for *all* higher cohomology groups and
all classes of a fixed divisor, not just for one chosen class. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Q478.Principal58
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

lemma one_killer {R : Type} {M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (h : ∀ a : M, ∃ r : R, r ≠ 0 ∧ r • a = 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ a : M, r • a = 0 := by
  have ht : Module.IsTorsion R M := by
    intro a
    obtain ⟨r,hr,ha⟩ := h a
    exact ⟨⟨r,mem_nonZeroDivisors_of_ne_zero hr⟩,ha⟩
  obtain ⟨r,hr,hr'⟩ := Submodule.annihilator_top_inter_nonZeroDivisors ht
  exact ⟨r,nonZeroDivisors.ne_zero hr',fun a ↦ Submodule.mem_annihilator.mp hr a (by trivial)⟩

lemma simultaneously {R : Type} [CommRing R] [IsDomain R] {T : Cx} [T.Scalar R]
    (hf : T.IsHFinite R) (h : ∀ j : ℕ, 0 < j → ∀ a : T.H j, ∃ r : R, r ≠ 0 ∧ r • a = 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ j : ℕ, 0 < j → ∀ a : T.H j, r • a = 0 := by
  classical
  obtain ⟨b,hb⟩ := hf.above
  have sel (j : ℕ) : ∃ r : R, r ≠ 0 ∧ (0 < j → ∀ a : T.H j, r • a = 0) := by
    by_cases hj : 0 < j
    · have := hf.finite j
      obtain ⟨r,hr,e⟩ := one_killer (M := T.H j) (R := R) (h j hj)
      exact ⟨r,hr,fun _ ↦ e⟩
    · exact ⟨1,one_ne_zero,fun hj' ↦ (hj hj').elim⟩
  choose r hr kill using sel
  let s := Finset.range (b.toNat+1)
  refine ⟨∏ i ∈ s, r i,Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i,?_⟩
  intro j hj a
  by_cases hmem : j ∈ s
  · rw [← Finset.prod_erase_mul _ _ hmem,mul_smul,kill j hj a,smul_zero]
  · simp only [s,Finset.mem_range] at hmem
    exact (hb j (by omega)).elim _ _

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
  [IsProjective Y.morphism] [Smooth Y.variety.structural]
  (W : ComplexVariety) (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (hstruct : W.structural = p ≫ Y.variety.structural)
include hstruct

theorem uniform_div (D : WeilDivisor W.scheme) :
    letI := (divMod W hw D).scalar ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ).spSections
    ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ ∀ j : ℕ, 0 < j → ∀ a : (divMod W hw D).H j, r • a = 0 := by
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let := (divMod W hw D).scalar f.spSections
  have : Smooth W.structural := by rw [hstruct]; infer_instance
  have hv : (divMod W hw D).VB := fun x ↦ (line W hw D (smooth_equation W D) x).vbAt
  have : IsNoetherianRing Γ(X.scheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X.scheme⟩
  have := Y.proper
  have : IsProjective (p ≫ Y.morphism) := by
    obtain ⟨_,ha⟩ := IsProjective.exists_isAmple Y.morphism
    exact (ha.pull_affine p).isProjective _
  have : IsProjective f := IsProjective.comp _ X.scheme.toSpecΓ
  have hf := QC.finite_projective f hv.fp
  exact simultaneously hf (killed_div Y W hw p hstruct D)

#print axioms one_killer
#print axioms simultaneously
#print axioms uniform_div
end Q478.Torsion59
