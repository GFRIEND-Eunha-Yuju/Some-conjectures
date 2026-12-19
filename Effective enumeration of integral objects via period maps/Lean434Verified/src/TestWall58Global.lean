import TestWall58Order

/-! The geometric divisor sheaf has exactly the complete OAI section space,
with its original scalar action. No finite-dimensionality assumption. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000
variable (V : ComplexVariety) (hn : V.IsNormal) (D : WeilDivisor V.scheme)

attribute [local instance] fieldModule

lemma scalar_eq (x : V.scheme) (a : ℂ) (f : V.scheme.functionField) :
    (V.structural.spStalk x a) • f = a • f := by
  have e : V.structural.spStalk x a = algebraMap ℂ (V.scheme.presheaf.stalk x) a := by
    change V.structural.spCoord a x = _
    rw [Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply, Sp.raw_eq_germ]
    exact V.structural.mapOs_germOs ⊤ x trivial (Sp.global a)
  rw [e]
  change algebraMap ℂ (V.scheme.presheaf.stalk x) a • f = a • f
  rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply ℂ (V.scheme.presheaf.stalk x),
    Algebra.smul_def]

lemma all_iff_section (f : V.scheme.functionField) :
    (∀ x, f ∈ divSub V hn D x) ↔ f ∈ H0 V D := by
  constructor
  · intro h
    rcases (mem_all_iff V hn D f).mp h with rfl|h
    · exact Submodule.zero_mem _
    by_cases hf : f = 0
    · exact hf.symm ▸ Submodule.zero_mem _
    refine Submodule.subset_span ⟨Units.mk0 f hf, ?_, rfl⟩
    intro E
    simpa [rationalize] using h E
  · intro hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨u,hu,rfl⟩ := hf
      exact (mem_all_iff V hn D _).mpr (Or.inr fun E ↦ by simpa [rationalize] using hu E)
    | zero => exact fun _ ↦ Submodule.zero_mem _
    | add _ _ _ _ h k => exact fun x ↦ Submodule.add_mem _ (h x) (k x)
    | smul a b _ h =>
      intro x
      rw [← scalar_eq V x a b]
      exact (divSub V hn D x).smul_mem (V.structural.spStalk x a) (h x)

/-- The section of O(D) represented everywhere by a given rational function. -/
def realize (f : H0 V D) : (divMod V hn D).Sections :=
  (divMod V hn D).sheets.mkGlobal
    (fun x ↦ ⟨f.val, (all_iff_section V hn D f.val).mpr f.property x⟩)
    (const_global V.scheme f.val)

lemma realize_at (f : H0 V D) (x : V.scheme) :
    (realize V hn D f x ()).val = f.val := rfl

lemma global_surj : Function.Surjective (realize V hn D) := by
  intro s
  let g := (divSub V hn D).subtype.sections s
  let f := g (genericPoint V.scheme) ()
  have he (x : V.scheme) : (s x ()).val = f := field_const V.scheme g x
  have hf : f ∈ H0 V D := (all_iff_section V hn D f).mp fun x ↦
    he x ▸ (s x ()).property
  refine ⟨⟨f,hf⟩, ?_⟩
  apply Sheets.Hom.ext
  funext x u
  exact Subtype.ext (he x).symm

def sectionsEquiv :
    letI := Module.compHom (divMod V hn D).Sections V.structural.spSections
    H0 V D ≃ₗ[ℂ] (divMod V hn D).Sections := by
  let := Module.compHom (divMod V hn D).Sections V.structural.spSections
  let L : H0 V D →ₗ[ℂ] (divMod V hn D).Sections := {
    toFun := realize V hn D
    map_add' := by
      intro f g
      apply Sheets.Hom.ext
      funext x u
      exact Subtype.ext rfl
    map_smul' := by
      intro a f
      apply Sheets.Hom.ext
      funext x u
      exact Subtype.ext (scalar_eq V x a f.val).symm }
  apply LinearEquiv.ofBijective L
  refine ⟨?_, global_surj V hn D⟩
  intro f g he
  exact Subtype.ext (congrArg (fun s : (divMod V hn D).Sections ↦
    (s (genericPoint V.scheme) ()).val) he)

def h0Equiv :
    letI := (divMod V hn D).scalar V.structural.spSections
    H0 V D ≃ₗ[ℂ] (divMod V hn D).H 0 := by
  let := Module.compHom (divMod V hn D).Sections V.structural.spSections
  let := (divMod V hn D).scalar V.structural.spSections
  exact (sectionsEquiv V hn D).trans ((divMod V hn D).hZeroLinear V.structural.spSections)

#print axioms all_iff_section
#print axioms h0Equiv
end Q478.Wall58
