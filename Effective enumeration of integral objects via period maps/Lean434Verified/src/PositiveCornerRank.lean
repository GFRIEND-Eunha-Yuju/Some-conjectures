import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Matrix.Norms.Operator

namespace Positive
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 4500
set_option backward.isDefEq.respectTransparency false

variable {n : Type} [DecidableEq n] [Fintype n]

theorem projects_finrank_le {A B : Mat n} {S T : Submodule ℂ (n → ℂ)}
    (ha : Projects A S) (hb : Projects B T) (hu : IsUnit (1 - (A - B))) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  let L : S →ₗ[ℂ] T := B.mulVecLin.restrict (fun x _ => hb.mem x)
  apply L.finrank_le_finrank_of_injective
  intro x y h
  have eq : B *ᵥ x.val = B *ᵥ y.val := congrArg Subtype.val h
  apply Subtype.ext
  apply mulVec_injective_of_isUnit hu
  rw [sub_mulVec, one_mulVec, sub_mulVec, ha.fix _ x.property, sub_sub_cancel,
    sub_mulVec, one_mulVec, sub_mulVec, ha.fix _ y.property, sub_sub_cancel, eq]

theorem projects_finrank_near {E : Type*} [TopologicalSpace E] {x : E}
    {R : E → Mat n} {S : E → Submodule ℂ (n → ℂ)}
    (hc : ContinuousAt R x) (hp : ∀ᶠ y in 𝓝 x, Projects (R y) (S y)) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℂ (S y) = Module.finrank ℂ (S x) := by
  have hu : ∀ᶠ y in 𝓝 x, IsUnit (1 - (R y - R x)) :=
    (continuousAt_const.sub (hc.sub continuousAt_const)).eventually
      (Units.isOpen.mem_nhds (by simp))
  have hv : ∀ᶠ y in 𝓝 x, IsUnit (1 - (R x - R y)) :=
    (continuousAt_const.sub (continuousAt_const.sub hc)).eventually
      (Units.isOpen.mem_nhds (by simp))
  filter_upwards [hp, hu, hv] with y hy h₁ h₂
  exact le_antisymm (projects_finrank_le hy hp.self_of_nhds h₁)
    (projects_finrank_le hp.self_of_nhds hy h₂)

variable {r : Type} [Fintype r] {R : (r → ℂ) → ℤ → Mat n}
    {G : (r → ℂ) → Filtration n} {x : r → ℂ}

theorem corner_rank_at (p : ℤ) (ha : AnalyticAt ℂ (R · p) x)
    (hp : ∀ᶠ y in 𝓝 x, ProjectsFil (R y) (G y)) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℂ (G y p) = Module.finrank ℂ (G x p) :=
  projects_finrank_near (S := fun y => G y p) ha.continuousAt (hp.mono fun _ h => h p)

theorem corner_rank (B : Pairing n) (ha : ∀ p, AnalyticAt ℂ (R · p) x)
    (hp : ∀ᶠ y in 𝓝 x, ProjectsFil (R y) (G y) ∧ B.Positive (G y)) :
    ∀ᶠ z in 𝓝 x, ∀ p : ℤ, ∀ᶠ y in 𝓝 z,
      Module.finrank ℂ (G y p) ≤ Module.finrank ℂ (G z p) := by
  have hfin : ∀ᶠ z in 𝓝 x, ∀ p ∈ B.steps, AnalyticAt ℂ (R · p) z :=
    (eventually_all_finite B.steps.finite_toSet).mpr fun p _ => (ha p).eventually_analyticAt
  filter_upwards [hfin, hp.eventually_nhds] with z hz hnear
  intro p
  by_cases h : p ∈ B.steps
  · exact (corner_rank_at (G := G) p (hz p h) (hnear.mono fun _ hy => hy.1)).mono
      fun _ he => he.le
  · filter_upwards [hnear] with y hy
    have he : G y p = G z p :=
      Flag.outside (⟨G y, hy.2⟩ : Flag B.model) ⟨G z, hnear.self_of_nhds.2⟩ h
    rw [he]

#print axioms corner_rank
end Positive
