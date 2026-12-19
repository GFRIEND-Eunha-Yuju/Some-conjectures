import TestTop60Wedge
import TestCone55Forms
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-! Embed ordinary forms into the original OAI `RationalTopForms`, with
exact lattice `RegularAt`, and without assuming an identification of stalks. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.TheoremSeven.Cone55
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000

section
variable (V : ComplexVariety) (x : V.scheme) {d : ℕ}
local notation "R" => (V.scheme.presheaf.stalk x)
local notation "F" => V.scheme.functionField

/-- The map used in `RegularAt`, not a new notion of regularity. -/
abbrev pull (d : ℕ) :=
  exteriorPullback (S := F) d (KaehlerDifferential.map ℂ ℂ R F)

lemma pull_symbol (t : Fin d → R) :
    pull V x d (exteriorPower.ιMulti R d (KaehlerDifferential.D ℂ R ∘ t)) =
      topWedge V (algebraMap R F ∘ t) := by
  unfold pull topWedge
  rw [pull_wedge]
  exact congrArg (exteriorPower.ιMulti F d)
    (funext fun i ↦ KaehlerDifferential.map_D ℂ ℂ R F (t i))

lemma pull_facts (b : Module.Basis (Fin d) R Ω[R⁄ℂ]) :
    Injective (pull V x d) ∧ ∀ ω : RationalTopForms V d, ω ≠ 0 →
      Bijective (LinearMap.toSpanSingleton F (RationalTopForms V d) ω) := by
  let u := KaehlerDifferential.map ℂ ℂ R F
  have : Algebra.FormallyEtale R F := Algebra.FormallyEtale.of_isLocalization (Rₘ := F) R⁰
  have bc : IsBaseChange F u := KaehlerDifferential.isBaseChange_of_formallyEtale ℂ R F
  have eq : u ∘ b = ⇑(bc.basis b) := funext fun i ↦ (bc.basis_apply b i).symm
  constructor
  · intro v w h
    obtain ⟨r,rfl⟩ := wedge_span b v
    obtain ⟨s,rfl⟩ := wedge_span b w
    unfold pull at h
    rw [map_smul, map_smul, pull_wedge, ← IsScalarTower.algebraMap_smul F,
      ← IsScalarTower.algebraMap_smul F, eq] at h
    rw [IsFractionRing.injective R F (smul_left_injective F (wedge_ne_zero _) h)]
  · intro ω hω
    refine ⟨smul_left_injective F hω, fun v ↦ ?_⟩
    obtain ⟨r,hr⟩ := wedge_span (bc.basis b) ω
    obtain ⟨s,hs⟩ := wedge_span (bc.basis b) v
    have hn : r ≠ 0 := by rintro rfl; exact hω (hr.trans (zero_smul ..))
    refine ⟨s / r, ?_⟩
    rw [LinearMap.toSpanSingleton_apply, hr, hs, smul_smul, div_mul_cancel₀ _ hn]
end

variable (B : SNC ℂ) [IsIntegral B.bar.X] {d : ℕ}

abbrev variety : ComplexVariety :=
  ⟨B.bar.X,B.bar.π,inferInstance,inferInstanceAs (LocallyOfFiniteType B.bar.π),
    inferInstanceAs (QuasiCompact B.bar.π)⟩

lemma top_dim (hd : topologicalKrullDim B.bar.X = d) (x : B.bar.X) : B.bar.π.rdim x = d := by
  exact_mod_cast (B.bar.π.rdim_eq_dim x).trans hd

variable (x : (variety B).scheme)
set_option quotPrecheck false
local notation "A" => ((variety B).scheme.presheaf.stalk x)
local notation "L" => ((variety B).scheme.functionField)

local instance stalkAlg : Algebra ℂ A := (scalar B.bar.π x).toAlgebra

lemma kahler_basis (hd : topologicalKrullDim B.bar.X = d) :
    Nonempty (Module.Basis (Fin d) A Ω[A⁄ℂ]) := by
  obtain ⟨b⟩ := (plainFam B).exists_strict_basis (LogSch.unitsMap_strict B.bar.π x)
    (B.bar.π.smoothAt x)
  obtain ⟨e,_⟩ := kaehler_stalk B x
  let : Algebra ℂ (B.bar.X.𝒪 x) := (scalar B.bar.π x).toAlgebra
  let b' : Module.Basis (Fin (B.bar.π.rdim x)) (B.bar.X.𝒪 x) ((plainFam B).diff.stalk x).Omega := b
  exact ⟨(b'.map e.symm).reindex (finCongr (top_dim B hd x))⟩

local instance plainModule (d : ℕ) : Module A (plainForms B d x) :=
  inferInstanceAs (Module (B.bar.X.𝒪 x) (plainForms B d x))

def toKahler (d : ℕ) : plainForms B d x ≃ₗ[A] (⋀[A]^d Ω[A⁄ℂ]) :=
  (kaehler_wedge B x d).choose.symm

def rational (d : ℕ) : plainForms B d x →ₗ[A] RationalTopForms (variety B) d :=
  (pull (variety B) x d).comp (toKahler B x d).toLinearMap

lemma toKahler_symbol (t : Fin d → A) :
    toKahler B x d (((plainFam B).diff.stalk x).wedge d (((plainFam B).diff.stalk x).dx ∘ t)) =
      exteriorPower.ιMulti A d (KaehlerDifferential.D ℂ A ∘ t) := by
  apply (toKahler B x d).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact ((kaehler_wedge B x d).choose_spec t).symm

lemma rational_symbol (t : Fin d → A) :
    rational B x d (((plainFam B).diff.stalk x).wedge d (((plainFam B).diff.stalk x).dx ∘ t)) =
      topWedge (variety B) (algebraMap A L ∘ t) := by
  exact (congrArg (pull (variety B) x d) (toKahler_symbol B x t)).trans
    (pull_symbol (variety B) x t)

lemma regular_iff (ω : RationalTopForms (variety B) d) :
    RegularAt (variety B) d x ω ↔ ∃ u, rational B x d u = ω := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := (toKahler B x d).surjective v
    exact ⟨u,rfl⟩
  · rintro ⟨u,rfl⟩
    exact ⟨toKahler B x d u,rfl⟩

lemma rational_injective (hd : topologicalKrullDim B.bar.X = d) : Injective (rational B x d) :=
  (pull_facts (variety B) x (kahler_basis B x hd).some).1.comp (toKahler B x d).injective

end Q478.Top60
