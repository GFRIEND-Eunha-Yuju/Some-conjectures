import SixModificationDescent
import SixKltFibre
import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-! # Passing a fundamental group comparison through a rational section

Use small paths with endpoints in the good locus. There is no path-lifting
hypothesis on the modification, even along an exceptional fibre. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
open scoped Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 7800
namespace Positive.TheoremSix.Comparison50
open private ker_back from SixKltTopology

section Analytic
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K} [Smooth π]
  {s : (Sp K).pt ℂ}

/-- Arbitrarily small simply connected neighbourhoods meeting a dense
algebraic open in a connected set. The chart dimension is allowed to vary. -/
theorem punctured_charts {U : Set X} (ho : IsOpen U) (hd : Dense U)
    (a : π.An s) {N : Set (π.An s)} (hN : N ∈ 𝓝 a) :
    ∃ V : Set (π.An s), IsOpen V ∧ a ∈ V ∧ V ⊆ N ∧ IsSimplyConnected V ∧
      _root_.IsConnected (V ∩ (π.anSupport s) ⁻¹' U) := by
  let R := (π.anSupport s) ⁻¹' U
  obtain ⟨e,he⟩ := (π.smoothAt a.val.support).hasDim_an (x := a)
  obtain ⟨d,ha,sub,_,_,r,hr,ht⟩ := e.exists_disk he hN
  have ct : ContractibleSpace d.target := by
    rw [ht]
    exact (convex_ball _ _).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩
  have cs : ContractibleSpace d.source :=
    d.toOpenPartialHomeomorph.toHomeomorphSourceTarget.contractibleSpace_iff.mpr ct
  refine ⟨d.source,d.open_source,ha,sub.trans inter_subset_right,
    show SimplyConnectedSpace d.source from inferInstance,?_⟩
  let T := d.target ∩ d.symm ⁻¹' R
  have op : IsOpen T := d.symm.toOpenPartialHomeomorph.isOpen_inter_preimage
    (ho.preimage (π.anSupport s).continuous)
  have ch (z) (hz : z ∈ d.target) : ∃ g : Cn (π.rdim a.val.support) → ℂ,
      ContMDiffAt 𝓘(ℂ, Cn (π.rdim a.val.support)) 𝓘(ℂ, ℂ) ω g z ∧
      (∃ᶠ w in 𝓝 z, g w ≠ 0) ∧ ∀ᶠ w in 𝓝 z, g w ≠ 0 → w ∈ T := by
    obtain ⟨h,hh,hn,hu⟩ := equation_of_open ho hd (d.symm z)
    refine ⟨h ∘ d.symm, contMDiffAt_iff_contDiffAt.mpr
      (hh.comp (d.symm_regAt hz)).analyticAt.contDiffAt,?_,?_⟩
    · intro hzero
      apply hn
      have hm := d.map_target hz
      have ev : Tendsto d (𝓝 (d.symm z)) (𝓝 z) := by
        simpa only [d.right_inv hz] using (d.continuousAt hm).tendsto
      filter_upwards [ev.eventually hzero,d.eventually_left_inv hm] with y hy eq
      simpa only [Function.comp_apply,eq] using hy
    · filter_upwards [d.open_target.eventually_mem hz,
        (d.symm.continuousAt hz).eventually hu] with w hw hw' hne
      exact ⟨hw,hw' hne⟩
  have den : d.target ⊆ closure T := by
    intro z hz
    obtain ⟨g,_,hn,hu⟩ := ch z hz
    exact mem_closure_iff_frequently.mpr ((hn.and_eventually hu).mono fun _ h ↦ h.2 h.1)
  have con : _root_.IsConnected d.target := isConnected_iff_connectedSpace.mpr inferInstance
  have pc := preconnected_off_analytic d.open_target con.isPreconnected op den ch
  have im := pc.image d.symm (d.symm.continuousOn.mono inter_subset_left)
  have eq : d.symm '' (d.target ∩ T) = d.source ∩ R := by
    rw [inter_eq_self_of_subset_right (show T ⊆ d.target from inter_subset_left)]
    ext x
    constructor
    · rintro ⟨z,⟨hz,hr⟩,rfl⟩
      exact ⟨d.map_target hz,hr⟩
    rintro ⟨hx,hr⟩
    exact ⟨d x,⟨d.map_source hx,show d.symm (d x) ∈ R from (d.left_inv hx).symm ▸ hr⟩,
      d.left_inv hx⟩
  rw [eq] at im
  exact ⟨(π.dense_anSupport_open s ho hd).inter_open_nonempty _ d.open_source ⟨a,ha⟩,im⟩
end Analytic

section Transfer
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyPathConnectedSpace Y] [LocallyPathConnectedSpace Z]

/-- On the good locus only the fibres of the dominating map to the base
are used. The comparison descends even when nothing is known about the
fibres of the map from the dominating space to the intermediate one. -/
theorem transfer_injective (f : C(Y,X)) (d : C(Z,Y)) (g : C(Z,X)) (fac : f.comp d = g)
    (R : Set X) (op : IsOpen R) (den : Dense (f ⁻¹' R)) (inj : InjOn f (f ⁻¹' R))
    (loc : ∀ y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsSimplyConnected V ∧
      _root_.IsConnected (V ∩ f ⁻¹' R))
    (cl : IsClosedMap g) (conn : ∀ x, _root_.IsConnected (g ⁻¹' {x}))
    (hi : ∀ z, Function.Injective (FundamentalGroup.map g z)) (y : Y) :
    Function.Injective (FundamentalGroup.map f y) := by
  subst g
  let T := f.comp d ⁻¹' R
  have ot : IsOpen T := op.preimage (f.comp d).continuous
  have := ot.locallyPathConnectedSpace
  let j : C(T,Z) := ⟨Subtype.val,continuous_subtype_val⟩
  let k := d.comp j
  have dk : DenseRange k := by
    apply den.mono
    intro a ha
    obtain ⟨z,hz⟩ := (conn (f a)).nonempty
    change f (d z) = f a at hz
    have ht : z ∈ T := show f (d z) ∈ R from hz.symm ▸ (show f a ∈ R from ha)
    exact ⟨⟨z,ht⟩,inj ht ha hz⟩
  have small (a : Y) : ∃ V ∈ 𝓝 a, IsSimplyConnected V ∧ IsPathConnected (k ⁻¹' V) := by
    obtain ⟨V,o,hv,sv,cv⟩ := loc a
    refine ⟨V,o.mem_nhds hv,sv,(o.preimage k.continuous).isConnected_iff_isPathConnected.mp ?_⟩
    have eq : j '' (k ⁻¹' V) = f.comp d ⁻¹' (f '' (V ∩ f ⁻¹' R)) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨k w,⟨hw,w.property⟩,rfl⟩
      rintro ⟨b,⟨hb,hr⟩,he⟩
      have ht : z ∈ T := show f.comp d z ∈ R from he ▸ (show f b ∈ R from hr)
      have ed : d z = b := inj ht hr he.symm
      exact ⟨⟨z,ht⟩,show d z ∈ V from ed.symm ▸ hb,rfl⟩
    have h := connected_resolution_preimage _ _ cl (cv.image f f.continuous.continuousOn)
      (fun x _ ↦ conn x)
    rw [← eq] at h
    exact ⟨h.1.of_image,ot.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image.mp h.2⟩
  have on_good (z : T) : Function.Injective (FundamentalGroup.map f (k z)) := by
    rw [injective_iff_map_eq_one]
    intro γ hγ
    obtain ⟨δ,hδ⟩ := Curves.paths_surjective_locus k dk small z z γ.toPath
    change γ.toPath.map f = .refl (f (k z)) at hγ
    rw [← hδ, ← Path.Homotopic.Quotient.map_comp] at hγ
    change δ.map ((f.comp d).comp j) = _ at hγ
    rw [Path.Homotopic.Quotient.map_comp] at hγ
    have h : δ.map j = .refl (j z) := by
      change FundamentalGroup.fromPath (δ.map j) = 1
      apply hi (j z)
      rw [map_one]
      exact hγ
    change γ.toPath = .refl (k z)
    rw [← hδ]
    change δ.map (d.comp j) = _
    rw [Path.Homotopic.Quotient.map_comp,h]
    rfl
  obtain ⟨z,hz⟩ := dk.mem_nhds (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))
  obtain ⟨p⟩ := ((isOpen_connectedComponent.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponent (x := y))).joinedIn (k z) hz y mem_connectedComponent).joined
  rw [injective_iff_map_eq_one]
  intro γ hγ
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm.injective
  rw [map_one]
  apply on_good z
  rw [map_one]
  exact ker_back f p γ hγ
end Transfer

#print axioms punctured_charts
#print axioms transfer_injective
end Positive.TheoremSix.Comparison50
