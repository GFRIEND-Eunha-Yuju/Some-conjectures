import FiniteRelativeStep
import OAI.NumberTheory.Transcendence.Geo.An.TangentComparison

/-! # Differential of an immersed patch and its period lifts -/
noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
attribute [local instance] ImmersedPatch.immersed FinitePatch.smT FinitePatch.sm
  FinitePatch.et FinitePatch.inc FinitePatch.onto FinitePatch.ne
variable {S₀ : Scheme.{0}} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
namespace ImmersedPatch
variable (I : ImmersedPatch J₀)

/-- The window is holomorphically embedded even if the ambient fibre is singular. -/
theorem holEmbedding :
    HolEmbedding ((I.patch.v ≫ I.f).pt : I.patch.T.ratPt → J₀.obj.ratPt) :=
  (I.patch.v ≫ I.f).hom.holEmbedding_an (I.patch.v ≫ I.f).over

theorem injective_dHol (x : I.patch.T.ratPt) :
    Function.Injective (dHol (I.patch.v ≫ I.f).pt x) :=
  (I.holEmbedding.holImmersion x).injective_dHol

theorem injective_relD (x : I.patch.T.ratPt) :
    Function.Injective ((I.patch.v ≫ I.f).hom.relD (I.patch.v ≫ I.f).over (x := x.1) rfl) :=
  Scheme.Hom.injective_relD _ _ (Scheme.Hom.formallyUnramified_iff_forall_mapOs.mp inferInstance _)

theorem holIsoAt_g (x : I.patch.T.ratPt) : HolIsoAt I.patch.g.pt x :=
  I.patch.g.hom.holIsoAt_an I.patch.g.over x

theorem bijective_dHol_g (x : I.patch.T.ratPt) :
    Function.Bijective (dHol I.patch.g.pt x) :=
  (I.holIsoAt_g x).bijective_dHol

/-- The comparison with the algebraic differential is valid at every point of `T`. -/
theorem tgToTangent_dHol (x : I.patch.T.ratPt) (v : Tg x) :
    J₀.obj.π.tgToTangent _ (dHol (I.patch.v ≫ I.f).pt x v) =
      (I.patch.v ≫ I.f).hom.relD (I.patch.v ≫ I.f).over rfl
        (I.patch.T.π.tgToTangent x v) :=
  (I.patch.v ≫ I.f).hom.tgToTangent_dHol_an (I.patch.v ≫ I.f).over v

end ImmersedPatch

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V}

/-- A holomorphic flag map with isolated fibres has injective intrinsic differential
on an open dense subset of any open manifold domain. The flag probes give a
finite collection of scalar coordinates near each value. -/
theorem flag_injective_dHol_open_dense {X : Type} [TopologicalSpace X] [Plots X]
    {A : Set X} {q : X → Flag M} (ho : IsOpen A)
    (hd : ∀ x ∈ A, ∃ n, HasDim x n) (hq : ∀ x ∈ A, HolAt q x)
    (hi : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, q y = q x → y = x) :
    IsOpen {x | x ∈ A ∧ Function.Injective (dHol q x)} ∧
      A ⊆ closure {x | x ∈ A ∧ Function.Injective (dHol q x)} := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨n, hn⟩ := hd x hx.1
    have h := HolImmersionAt.of_injective_dHol_of_hasDim hn (hq _ hx.1) hx.2
    filter_upwards [ho.eventually_mem hx.1, h.eventually] with y hy hiy
    exact ⟨hy, hiy.injective_dHol⟩
  intro x hx
  obtain ⟨n, c, hc⟩ := hd x hx
  let B := q x
  let e := (Module.finBasis ℂ (M.steps → Op V)).equivFun.toContinuousLinearEquiv
  let p := fun F : Flag M ↦ e (B.chart F)
  have hp (F : Flag M) (hF : F ∈ B.hood) : HolAt p F := by
    apply regAt_pi.mpr
    intro i
    let l : StrongDual ℂ (M.steps → Op V) :=
      (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
    exact flag_probe_hol (B, l) hF
  apply mem_closure_iff_frequently.mpr
  intro hbad
  have he := (ho.eventually_mem hx).and
    (((hq _ hx).continuousAt.eventually B.hood_mem_nhds).and hbad)
  have he' : ∀ᶠ z in 𝓝 (c x), c.symm z ∈ A ∧ q (c.symm z) ∈ B.hood ∧
      c.symm z ∉ {y | y ∈ A ∧ Function.Injective (dHol q y)} := by
    have hs : Tendsto c.symm (𝓝 (c x)) (𝓝 (c.symm (c x))) :=
      (c.symm_regAt (c.map_source hc)).continuousAt
    rw [c.left_inv hc] at hs
    exact hs.eventually he
  obtain ⟨s, hsub, hs, hm⟩ := mem_nhds_iff.mp
    ((c.open_target.eventually_mem (c.map_source hc)).and he')
  let g := p ∘ q ∘ c.symm
  have hg (z) (hz : z ∈ s) : HolAt g z :=
    (hp _ (hsub hz).2.2.1).comp (f := q ∘ c.symm) ((hq _ (hsub hz).2.1).comp (c.symm_regAt (hsub hz).1))
  have hiso (z) (hz : z ∈ s) : ∀ᶠ w in 𝓝 z, g w = g z → w = z := by
    have hz' := hsub hz
    filter_upwards [hs.eventually_mem hz,
      isolated_in_coordinates hi c z ⟨hz'.1, hz'.2.1⟩] with w hw h eq
    exact h (B.chart_injOn (hsub hw).2.2.1 hz'.2.2.1 (e.injective eq))
  obtain ⟨z, hz, hzinj⟩ := Positive.immersion_exists (f := g) hs ⟨c x, hm⟩
    (fun z hz ↦ (hg z hz).analyticAt.contDiffAt) hiso
  obtain ⟨hz₁, hz₂, hz₃, hz₄⟩ := hsub hz
  have hcomp : HolImmersionAt (q ∘ c.symm) z :=
    .of_comp (hp _ hz₃) ((hq _ hz₂).comp (c.symm_regAt hz₁))
      (.of_fderiv_injective (hg z hz) hzinj)
  exact hz₄ ⟨hz₂, ((c.symm.holIsoAt hz₁).holImmersionAt_comp_iff.mp hcomp).injective_dHol⟩

namespace ImmersedPatch
variable (I : ImmersedPatch J₀)

/-- Intrinsic rank of a period representative restricted to the actual immersion.
Its natural domain is the entire inverse image of the domain of the germ. -/
theorem period_injective_dHol_open_dense {b : J₀.obj.ratPt} (L : LiftGerm (Flag M) b) :
    let j : I.patch.T.ratPt → J₀.obj.ratPt := (I.patch.v ≫ I.f).pt
    let A := j ⁻¹' L.dom
    let q := L.extend ∘ j
    IsOpen {x | x ∈ A ∧ Function.Injective (dHol q x)} ∧
      A ⊆ closure {x | x ∈ A ∧ Function.Injective (dHol q x)} := by
  let j : I.patch.T.ratPt → J₀.obj.ratPt := (I.patch.v ≫ I.f).pt
  apply flag_injective_dHol_open_dense (L.isOpen.preimage I.holEmbedding.continuous)
  · intro x _
    exact ⟨_, (I.patch.T.π.smoothAt _).hasDim_an (x := x)⟩
  · intro x hx
    exact (L.hol_extend hx).comp (I.holEmbedding.holAt x)
  · intro x hx
    have h := isolated_of_discrete_lift L.isOpen (L.discrete_restrict (Subset.refl _))
      (x := j x) hx
    filter_upwards [I.holEmbedding.continuous.continuousAt.eventually h] with y hy eq
    exact I.holEmbedding.injective (hy eq)

/-- The inverse differential along the étale window identifies the actual
quotient tangent with a subspace of the ambient analytic tangent. -/
def tangentLift (x : I.patch.T.ratPt) :
    Tg (I.patch.g.pt x) →ₗ[ℂ] Tg ((I.patch.v ≫ I.f).pt x) :=
  (dHol (I.patch.v ≫ I.f).pt x).comp (I.holIsoAt_g x).tgEquiv.symm.toLinearMap

theorem tangentLift_injective (x : I.patch.T.ratPt) :
    Function.Injective (I.tangentLift x) :=
  (I.injective_dHol x).comp (I.holIsoAt_g x).tgEquiv.symm.injective

@[simp] theorem tangentLift_dHol_g (x : I.patch.T.ratPt) (u : Tg x) :
    I.tangentLift x (dHol I.patch.g.pt x u) = dHol (I.patch.v ≫ I.f).pt x u := by
  change dHol (I.patch.v ≫ I.f).pt x
    ((I.holIsoAt_g x).tgEquiv.symm ((I.holIsoAt_g x).tgEquiv u)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The differential of the ambient lift on the quotient tangent is generically
injective. No condition on the rank in directions normal to the patch is used. -/
theorem period_tangentLift_open_dense {b : J₀.obj.ratPt} (L : LiftGerm (Flag M) b) :
    let j : I.patch.T.ratPt → J₀.obj.ratPt := (I.patch.v ≫ I.f).pt
    let A := j ⁻¹' L.dom
    let good := {x | x ∈ A ∧ Function.Injective ((dHol L.extend (j x)).comp (I.tangentLift x))}
    IsOpen good ∧ A ⊆ closure good := by
  let j : I.patch.T.ratPt → J₀.obj.ratPt := (I.patch.v ≫ I.f).pt
  let A := j ⁻¹' L.dom
  have he : {x | x ∈ A ∧ Function.Injective ((dHol L.extend (j x)).comp (I.tangentLift x))} =
      {x | x ∈ A ∧ Function.Injective (dHol (L.extend ∘ j) x)} := by
    ext x
    apply and_congr_right
    intro hx
    have h : HolAt L.extend (j x) := L.hol_extend hx
    have e := dHol_comp (f := j) h (I.holEmbedding.holAt x)
    change _ ↔ Function.Injective (dHol (fun y ↦ L.extend (j y)) x)
    rw [e]
    exact Function.Injective.of_comp_iff' ((dHol L.extend (j x)).comp (dHol j x))
      (I.holIsoAt_g x).tgEquiv.symm.bijective
  dsimp only
  rw [he]
  exact I.period_injective_dHol_open_dense L

variable {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ b : J₀.obj.ratPt, LiftGerm (Flag M) b}
  (F : SelectedFrame G H L I.f I.patch)

/-- An actual sheet of the finite étale morphism over a neighbourhood of `y`.
The representative on that sheet lifts the selected period map and its
intrinsic derivative is injective on an open dense part of the neighbourhood. -/
theorem exists_period_chart (y : I.patch.O.ratPt) :
    ∃ (i : I.J.obj.ratPt) (c : Chart I.patch.T.ratPt I.patch.O.ratPt),
      y ∈ c.target ∧ ⇑c = I.patch.g.pt ∧ c.source ⊆ I.patch.v.pt ⁻¹' F.A i ∧
      let q := F.q i ∘ I.patch.v.pt ∘ c.symm
      let good := {z | z ∈ c.target ∧ Function.Injective (dHol q z)}
      (∀ z ∈ c.target, HolAt q z ∧ Quotient.mk _ (q z) = F.period z) ∧
        IsOpen good ∧ c.target ⊆ closure good := by
  obtain ⟨x, rfl⟩ := I.patch.g.ac_surjective y
  let i := I.patch.v.pt x
  have hv : Continuous (I.patch.v.pt : I.patch.T.ratPt → I.J.obj.ratPt) :=
    I.patch.v.continuous_pt _
  obtain ⟨c, hx, hc, hs⟩ := (I.holIsoAt_g x).exists_chart_subset
    (((F.opened i).preimage hv).mem_nhds (show I.patch.v.pt x ∈ F.A i from F.mem i))
  refine ⟨i, c, hc ▸ c.map_source hx, hc, hs, ?_⟩
  let u : I.patch.O.ratPt → I.J.obj.ratPt := I.patch.v.pt ∘ c.symm
  have hu (z) (hz : z ∈ c.target) : HolAt u z :=
    (I.patch.v.regAt_pt _).comp (c.symm_regAt hz)
  have hm (z) (hz : z ∈ c.target) : u z ∈ F.A i := hs (c.map_target hz)
  have hq (z) (hz : z ∈ c.target) : HolAt (F.q i ∘ u) z := by
    have h : HolAt (F.q i) (u z) := by
      rw [F.eq]
      exact ((L (I.f.pt i)).hol_extend (F.sub i (hm _ hz))).comp (I.f.regAt_pt _)
    exact h.comp (hu _ hz)
  refine ⟨fun z hz ↦ ⟨hq z hz, ?_⟩, flag_injective_dHol_open_dense c.open_target
    (fun z _ ↦ ⟨_, I.patch.O.π.hasDim_an z⟩) hq ?_⟩
  · have h := F.lift i (c.symm z)
    rw [F.obj, F.base, ← hc, c.right_inv hz] at h
    exact h (hm _ hz)
  · intro z hz
    have h := isolated_of_discrete_lift (F.opened i) (F.discrete i) (hm _ hz)
    filter_upwards [(hu z hz).continuousAt.eventually h, c.eventually_right_inv hz]
      with w hw hw' eq
    have e : c.symm w = c.symm z := (I.patch.v.isEmbedding_pt _).injective (hw eq)
    exact hw'.symm.trans ((congrArg c e).trans (c.right_inv hz))

#print axioms Positive.Active.ImmersedPatch.period_tangentLift_open_dense
#print axioms Positive.Active.ImmersedPatch.exists_period_chart
