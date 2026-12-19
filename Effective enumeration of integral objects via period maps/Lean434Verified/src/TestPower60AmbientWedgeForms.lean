import TestPower60EtaleFormBasis
import TestTop60Wedge
import TestTop60Regular

/-! Ordinary forms on the ambient variety.  The trivial log structure is
attached directly to the structure morphism, with no compactification. -/
noncomputable section
namespace Q478.Power60.AmbientWedge
open AlgebraicGeometry Function Filter Topology OAI.NumberTheory.Transcendence
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Q478.TheoremSeven.Cone55 Q478.Wall58 Q478.Top60
open private base_change lift_wedge from TestTop60Wedge
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 650000

variable (W : ComplexVariety) {d : ℕ}

/-- This is the ordinary piece, also for schemes not given as good pairs. -/
abbrev forms (d : ℕ) : ModSh.{0,0,0} W.scheme.𝒪 :=
  (cotangent.family W.structural).diff.piece (d : ℤ)

section Stalk
variable (x : W.scheme)
local notation "A" => W.scheme.presheaf.stalk x
local notation "F" => W.scheme.functionField

local instance formsModule (d : ℕ) : Module A (forms W d x) :=
  inferInstanceAs (Module (W.scheme.𝒪 x) (forms W d x))

/-- The ground field really is ℂ, with the scalar map of `ComplexVariety`. -/
lemma compare_stalk (d : ℕ) :
    ∃ e : (⋀[A]^d Ω[A⁄ℂ]) ≃ₗ[A] forms W d x, ∀ t : Fin d → A,
      e (exteriorPower.ιMulti A d (KaehlerDifferential.D ℂ A ∘ t)) =
        ((cotangent.family W.structural).diff.stalk x).wedge d (((cotangent.family W.structural).diff.stalk x).dx ∘ t) := by
  let : Algebra ℂ (W.scheme.𝒪 x) := W.stalkComplexAlgebra x
  obtain ⟨b,hb⟩ := base_change (R := W.scheme.𝒪 x) (K := ℂ)
    (LogSch.unitsMap_strict W.structural x) (scalar_range W.structural x)
  exact lift_wedge (K := ℂ) (R := W.scheme.𝒪 x) ((cotangent.family W.structural).diff.stalk x) d b hb

def realize (d : ℕ) : forms W d x →ₗ[A] RationalTopForms W d :=
  (pull W x d).comp (compare_stalk W x d).choose.symm.toLinearMap

lemma realize_symbol (t : Fin d → A) :
    realize W x d (((cotangent.family W.structural).diff.stalk x).wedge d (((cotangent.family W.structural).diff.stalk x).dx ∘ t)) = topWedge W (algebraMap A F ∘ t) := by
  unfold realize
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ← (compare_stalk W x d).choose_spec t,
    LinearEquiv.symm_apply_apply, pull_symbol]

lemma realize_range (ω : RationalTopForms W d) :
    RegularAt W d x ω ↔ ∃ u, realize W x d u = ω := by
  let e := (compare_stalk W x d).choose
  change (∃ t, pull W x d t = ω) ↔ ∃ u, pull W x d (e.symm u) = ω
  exact e.symm.surjective.exists

lemma realize_smul (a : A) (s : forms W d x) :
    realize W x d (a • s) = algebraMap A F a • realize W x d s :=
  (map_smul (realize W x d) a s).trans (IsScalarTower.algebraMap_smul F a _).symm

/-- Localization preserves each coordinate in the compatible exterior bases;
this injectivity does not need the degree to be the dimension. -/
lemma realize_injective [Smooth W.structural] (d : ℕ) : Injective (realize W x d) := by
  obtain ⟨_,⟨b⟩⟩ := EtaleForm.stalk_basis W x
  obtain ⟨B,hB⟩ := EtaleForm.localize_basis W x b d
  let i := IsScalarTower.toAlgHom ℂ A F
  have hi : Injective i := IsFractionRing.injective A F
  suffices h : Injective (Discrepancy56.act d i) from
    h.comp (compare_stalk W x d).choose.symm.injective
  intro u v he
  apply (b.exteriorPower d).repr.injective
  ext I
  apply hi
  rw [← EtaleForm.coord_act i b B hB, ← EtaleForm.coord_act i b B hB, he]
end Stalk

attribute [local instance] formsModule fieldModule

private lemma chart_generator {y : W.scheme} {t : Fin d → W.scheme.Os y}
    (c : W.structural.Chart y t) :
    let E := (cotangent.family W.structural).diff.stalk y
    Bijective (fun r : W.scheme.Os y ↦ r • E.wedge d (E.dx ∘ t)) := by
  let G := cotangent.family W.structural
  have hs := LogSch.unitsMap_strict W.structural y
  have he : (G.diff.stalk y).dx ∘ t = ⇑(G.strictBasis hs c) :=
    funext fun i ↦ (G.strictBasis_apply hs c i).symm
  change Bijective (fun r : W.scheme.Os y ↦ r • (G.diff.stalk y).wedge d ((G.diff.stalk y).dx ∘ t))
  rw [he]
  exact top_generator _ _

variable [Smooth W.structural] (hd : topologicalKrullDim W.scheme = d)
include hd

lemma rank_at (x : W.scheme) : W.structural.rdim x = d := by
  exact_mod_cast (W.structural.rdim_eq_dim x).trans hd

/-- A single ordinary volume generator on a neighbourhood. Its rational
image is constant even when the comparison is defined stalk by stalk. -/
theorem local_generator (x : W.scheme) :
    ∃ s : (forms W d).Raw, (forms W d).RegAt x s ∧
      ∀ᶠ y in 𝓝 x, Bijective (fun r : W.scheme.Os y ↦ r • s y) ∧
        realize W y d (s y) = realize W x d (s x) := by
  obtain ⟨z,hz,c⟩ := (W.structural.smoothAt x).exists_chart_raw
  have he := rank_at W hd x
  subst d
  let G := cotangent.family W.structural
  let s : (forms W _).Raw := fun y ↦ (G.diff.stalk y).wedge (W.structural.rdim x)
    ((G.diff.stalk y).dx ∘ fun i ↦ z i y)
  refine ⟨s,?_,?_⟩
  · exact (G.diff.wedge _).regAt (v := fun i y ↦ (G.diff.stalk y).dx (z i y))
      (fun i ↦ G.diff.map_dx.regAt (W.scheme.regAt_𝒪.mpr (hz i)))
  · have hl := Filter.eventually_all.mpr (fun i ↦ scalar_locally_constant W.scheme (hz i))
    filter_upwards [c.eventually z hz,hl] with y cy hy
    refine ⟨chart_generator W cy,?_⟩
    unfold s G
    rw [realize_symbol, realize_symbol]
    exact congrArg (topWedge W) (funext hy)

lemma realize_constant (x : W.scheme) (s : (forms W d).Raw) (hs : (forms W d).RegAt x s) :
    ∀ᶠ y in 𝓝 x, realize W y d (s y) = realize W x d (s x) := by
  obtain ⟨u,hu,h⟩ := local_generator W hd x
  obtain ⟨a,ha⟩ := h.self_of_nhds.1.surjective (s x)
  obtain ⟨r,hr,er⟩ := W.scheme.𝒪.self.exists_regAt (x := x) a
  have eq : ∀ᶠ y in 𝓝 x, s y = r y • u y :=
    hs.eventuallyEq (hr.smul hu) (by rw [er]; exact ha.symm)
  filter_upwards [h,eq,scalar_locally_constant W.scheme (W.scheme.regAt_𝒪.mp hr)] with y hy ey ry
  rw [ey,eq.self_of_nhds,realize_smul,realize_smul,hy.2,ry]

end Q478.Power60.AmbientWedge
