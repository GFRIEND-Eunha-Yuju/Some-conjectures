import TestCone55Forms
import TestDiscrepancy56Forms
import TestCone55Models
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Exterior bases and the image of the OAI regular-form lattice. No rank assumption. -/
noncomputable section
namespace Q478.Power60.EtaleForm
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55 OAI.NumberTheory.Transcendence
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

section Coordinates
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] {n d : ℕ}

/-- Formally étale scalar extension transports the entire exterior basis. -/
lemma transport (f : R →ₐ[ℂ] S) (hf : f.toRingHom.FormallyEtale)
    (b : Module.Basis (Fin n) R Ω[R⁄ℂ]) (d : ℕ) :
    ∃ c : Module.Basis (Fin n) S Ω[S⁄ℂ],
      ∀ I, act d f (b.exteriorPower d I) = c.exteriorPower d I := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun z ↦
    (f.commutes z).symm)
  have : Algebra.FormallyEtale R S := hf
  have bc := KaehlerDifferential.isBaseChange_of_formallyEtale ℂ R S
  refine ⟨bc.basis b, ?_⟩
  intro I
  unfold act
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
  unfold exteriorPower.ιMulti_family
  rw [pull_wedge]
  congr 1
  exact funext fun i ↦ (bc.basis_apply b _).symm

lemma coord_act (f : R →ₐ[ℂ] S) (b : Module.Basis (Fin n) R Ω[R⁄ℂ])
    (c : Module.Basis (Fin n) S Ω[S⁄ℂ])
    (h : ∀ I, act d f (b.exteriorPower d I) = c.exteriorPower d I)
    (t : Forms R d) (I : Set.powersetCard (Fin n) d) :
    (c.exteriorPower d).repr (act d f t) I = f ((b.exteriorPower d).repr t I) := by
  classical
  have hm : t ∈ Submodule.span R (Set.range (b.exteriorPower d)) := by
    rw [(b.exteriorPower d).span_eq]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [h, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases he : i = I <;> simp [he]
  | zero => simp
  | add s t _ _ hs ht => rw [act_add, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
      hs, ht, map_add]
  | smul r t _ ht =>
    rw [act_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, ht,
      smul_eq_mul, smul_eq_mul, map_mul]
end Coordinates

variable (X : ComplexVariety) (x : X.scheme)
local notation "A" => X.scheme.presheaf.stalk x
local notation "K" => X.scheme.functionField

lemma stalk_basis [Smooth X.structural] :
    ∃ n, Nonempty (Module.Basis (Fin n) A Ω[A⁄ℂ]) := by
  let : Algebra ℂ (X.scheme.Os x) := X.stalkComplexAlgebra x
  obtain ⟨v, hv⟩ := (X.structural.smoothAt x).exists_chart
  have hc := (Sp.chart_iff.mp hv).2
  rw [X.structural.pt_ptOs_sp, Sp.toRingHom_pt, ← scalar_eq X x] at hc
  exact ⟨_, ⟨hc.basis⟩⟩

lemma localize_basis {n : ℕ} (b : Module.Basis (Fin n) A Ω[A⁄ℂ]) (d : ℕ) :
    ∃ c : Module.Basis (Fin n) K Ω[K⁄ℂ],
      ∀ I, act d (IsScalarTower.toAlgHom ℂ A K) (b.exteriorPower d I) = c.exteriorPower d I := by
  apply transport
  exact Algebra.FormallyEtale.of_isLocalization (Rₘ := K) A⁰

lemma regular_coords {n d : ℕ} (b : Module.Basis (Fin n) A Ω[A⁄ℂ])
    (c : Module.Basis (Fin n) K Ω[K⁄ℂ])
    (h : ∀ I, act d (IsScalarTower.toAlgHom ℂ A K) (b.exteriorPower d I) = c.exteriorPower d I)
    (t : RationalTopForms X d) : RegularAt X d x t ↔
      ∀ I, ∃ a : A, algebraMap A K a = (c.exteriorPower d).repr t I := by
  classical
  let i := IsScalarTower.toAlgHom ℂ A K
  change (∃ α, act d i α = t) ↔ _
  constructor
  · rintro ⟨α, rfl⟩ I
    exact ⟨_, (coord_act i b c h α I).symm⟩
  · intro ht
    choose a ha using ht
    let α := (b.exteriorPower d).equivFun.symm a
    refine ⟨α, (c.exteriorPower d).repr.injective ?_⟩
    ext I
    rw [coord_act i b c h]
    have he : (b.exteriorPower d).repr α I = a I :=
      congrFun ((b.exteriorPower d).equivFun.apply_symm_apply a) I
    rw [he]
    exact ha I

end Q478.Power60.EtaleForm
