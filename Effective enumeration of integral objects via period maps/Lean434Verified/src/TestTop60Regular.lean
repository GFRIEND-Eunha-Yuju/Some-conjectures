import TestTop60Canonical
import TestWall58Frame

/-! Divide by a rational form as a morphism of sheaves. Use an actual
coordinate determinant on a neighbourhood, so that the same form can
be tested at the codimension-one generizations. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence Filter Topology
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.TheoremSeven.Cone55 Q478.Wall58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 200000

variable (B : SNC ℂ) [IsIntegral B.bar.X] {d : ℕ}

omit [IsIntegral B.bar.X] in
private lemma dx_generator {y : B.bar.X} {t : Fin d → B.bar.X.Os y}
    (c : B.bar.π.Chart y t) :
    Bijective (fun r : B.bar.X.Os y ↦ r •
      ((plainFam B).diff.stalk y).wedge d (((plainFam B).diff.stalk y).dx ∘ t)) := by
  have hs := LogSch.unitsMap_strict B.bar.π y
  have he : ((plainFam B).diff.stalk y).dx ∘ t = ⇑((plainFam B).strictBasis hs c) :=
    funext fun i ↦ ((plainFam B).strictBasis_apply hs c i).symm
  rw [he]
  exact top_generator _ _

/-- One local generator works throughout a neighbourhood, and its image
under the original exterior pullback is constant in the function field. -/
theorem local_wedge (hd : topologicalKrullDim B.bar.X = d) (x : B.bar.X) :
    ∃ s : (plainForms B d).Raw, (plainForms B d).RegAt x s ∧
      ∀ᶠ y in 𝓝 x, Bijective (fun r : B.bar.X.Os y ↦ r • s y) ∧
        rational B y d (s y) = rational B x d (s x) := by
  obtain ⟨z,hz,c⟩ := (B.bar.π.smoothAt x).exists_chart_raw
  have he := top_dim B hd x
  subst d
  let s : (plainForms B _).Raw := fun y ↦ ((plainFam B).diff.stalk y).wedge (B.bar.π.rdim x)
    (((plainFam B).diff.stalk y).dx ∘ fun i ↦ z i y)
  refine ⟨s,?_,?_⟩
  · exact ((plainFam B).diff.wedge _).regAt
      (v := fun i y ↦ ((plainFam B).diff.stalk y).dx (z i y))
      (fun i ↦ (plainFam B).diff.map_dx.regAt (B.bar.X.regAt_𝒪.mpr (hz i)))
  · have hl := Filter.eventually_all.mpr (fun i ↦ scalar_locally_constant B.bar.X (hz i))
    filter_upwards [c.eventually z hz,hl] with y cy hy
    refine ⟨dx_generator B cy,?_⟩
    unfold s
    rw [rational_symbol, rational_symbol]
    exact congrArg (topWedge (variety B)) (funext hy)

attribute [local instance] plainModule fieldModule

lemma rational_smul (x : B.bar.X) (a : B.bar.X.presheaf.stalk x) (s : plainForms B d x) :
    rational B x d (a • s) =
    algebraMap (B.bar.X.presheaf.stalk x) B.bar.X.functionField a • rational B x d s :=
  (map_smul (rational B x d) a s).trans (IsScalarTower.algebraMap_smul B.bar.X.functionField a _).symm

lemma rational_constant (hd : topologicalKrullDim B.bar.X = d) (x : B.bar.X)
    (s : (plainForms B d).Raw) (hs : (plainForms B d).RegAt x s) :
    ∀ᶠ y in 𝓝 x, rational B y d (s y) = rational B x d (s x) := by
  obtain ⟨u,hu,h⟩ := local_wedge B hd x
  obtain ⟨a,ha⟩ := h.self_of_nhds.1.surjective (s x)
  obtain ⟨r,hr,er⟩ := B.bar.X.𝒪.self.exists_regAt (x := x) a
  have eq : ∀ᶠ y in 𝓝 x, s y = r y • u y :=
    hs.eventuallyEq (hr.smul hu) (by rw [er]; exact ha.symm)
  filter_upwards [h,eq,scalar_locally_constant B.bar.X (B.bar.X.regAt_𝒪.mp hr)] with y hy ey ry
  rw [ey,eq.self_of_nhds,rational_smul,rational_smul,hy.2,ry]

/-- Actual coefficient morphism, characterized on every stalk by multiplication
by ω, with injectivity and the exact `RegularAt` image. -/
theorem coefficients (hd : topologicalKrullDim B.bar.X = d)
    {ω : RationalTopForms (variety B) d} (hω : ω ≠ 0) :
    ∃ f : (plainForms B d).Hom (ratSheaf B.bar.X),
      (∀ x, Injective (f x)) ∧
      (∀ x u, (f x u : B.bar.X.functionField) • ω = rational B x d u) ∧
      ∀ x (a : B.bar.X.functionField), (∃ u, f x u = a) ↔ RegularAt (variety B) d x (a • ω) := by
  let p := genericPoint B.bar.X
  have b := (pull_facts (variety B) p (kahler_basis B p hd).some).2 ω hω
  let e := LinearEquiv.ofBijective _ b
  let f : ∀ x, plainForms B d x →ₗ[B.bar.X.𝒪 x] ratSheaf B.bar.X x := fun x ↦
    { toFun := fun u ↦ e.symm (rational B x d u)
      map_add' := by intro u v; simp only [map_add]
      map_smul' := by
        intro a u
        rw [rational_smul,map_smul]
        exact (Algebra.smul_def (R := B.bar.X.presheaf.stalk x) a (e.symm (rational B x d u))).symm }
  have hf : (plainForms B d).HomRegOn (ratSheaf B.bar.X) Set.univ f := by
    intro x _ s hs
    exact (fieldGerms B.bar.X).regAt_modSh.mpr
      ((rational_constant B hd x s hs).mono (fun _ h ↦ congrArg e.symm h))
  refine ⟨hf.hom,fun x ↦ e.symm.injective.comp (rational_injective B x hd),
    fun x u ↦ e.apply_symm_apply (rational B x d u),?_⟩
  intro x a
  rw [regular_iff]
  exact exists_congr (fun u ↦ e.symm_apply_eq)

end Q478.Top60
