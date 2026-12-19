import HiggsUnipotentSNC
import DengRawCrossing

/-! # A weight crossing patch with its raw logarithmic coordinates

The normal equations giving the reduced radius and the central inertia tests are the
normal block of the very same chart that carries the logarithmic coframe. Shrinking
the tube does not change either block of its coordinate map.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology Metric
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia

namespace Positive.Active.PolyDisc
open OrderComparison PathGeneration.LocalSystem TransverseOrders

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 360000
set_option backward.isDefEq.respectTransparency false

/-- Choose a weight crossing chart inside `N` with a single raw log frame on its patch.
Both coordinate identities hold without translation, even as identities of total maps. -/
theorem exists_raw_weight_crossingChart {Z A : SchFT ℂ} (j : A ⟶ Z) [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {D : ι → Z.X.IdealSheafData} {y : Z.ratPt} {n : ℕ}
    (hs : Z.π.SNC D) (he : ∀ z, z ∈ (Set.range j.hom)ᶜ ↔ ∃ i, z ∈ (D i).support)
    (a : Fin n ≃ Scheme.Hom.active y.val.support D) {N : Set Z.ratPt} (hN : N ∈ 𝓝 y) :
    ∃ C : CrossingChart j D y (fun i ↦ (a i).val), C.patch ⊆ N ∧
      (∀ x ∈ C.patch, x.val.support ∉ (Set.range j.hom)ᶜ ↔ ∀ i, (C.e x).1 i ≠ 0) ∧
      (∀ x ∈ C.patch, ∃ b : Deng.Equation (Set.range j.hom)ᶜ x,
        ∀ z ∈ C.patch, b.radius z = ∏ i, ‖(C.e z).1 i‖) ∧
      ∃ w : Fin (n + C.dim) → Z.X.Raw,
        C.patch ⊆ Deng.BlockRead.logFrameLocus (Set.range j.hom)ᶜ w ∧
        (∀ z i, (C.e z).1 i = z.val.eval (w (i.castAdd C.dim))) ∧
        (∀ z l, (C.e z).2 l = z.val.eval (w (Fin.natAdd n l))) := by
  obtain ⟨w, d, e, raw, hx, hz, hw, heq, hcomp, -, hnormal, htangent, -, -, hframe, -, -⟩ :=
    Arc.snc_coordinates_raw y hs he a
  obtain ⟨q, -, hradius⟩ := normal_equation hs he a hw
  let W := N ∩ q.logLocus (fun z ↦ (e z).1)
  have hW : W ∈ 𝓝 y := inter_mem hN (q.logLocus_mem (regAt_fst.comp (e.regAt hx)))
  obtain ⟨u, hu, hl, -, hb⟩ := Arc.punctured_inverse j rfl y e hx hz hcomp
  have hN' : e.symm ⁻¹' W ∈ 𝓝 (e y) :=
    (e.symm_regAt (e.map_source hx)).continuousAt.preimage_mem_nhds
      (by rw [e.left_inv hx]; exact hW)
  obtain ⟨t, ht, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hx)) hN')
  let b := (e y).2
  have hr : tube n b t ⊆ e.target ∩ e.symm ⁻¹' W := by
    intro z h
    apply hsub
    rw [mem_ball, Prod.dist_eq, max_lt_iff, hz, dist_zero_right]
    exact ⟨(pi_norm_lt_iff ht).mpr h.1, h.2⟩
  have htgt : tube n b t ⊆ e.target := fun _ h ↦ (hr h).1
  have hin : starTube n b t ⊆ Arc.normalLocus e :=
    fun _ h ↦ ⟨htgt (starTube_subset h), fun i ↦ (h.1 i).1⟩
  have hc := hu.mono hin
  have hp : HolOn u (starTube n b t) := by
    intro z h
    obtain ⟨c, hc', he', -⟩ := (j.holIsoAt_pt (u z)).exists_chart_subset Filter.univ_mem
    have ht' : e.symm z ∈ c.target := by
      rw [← hl _ (hin h), ← he']
      exact c.map_source hc'
    apply ((c.symm_regAt ht').comp (e.symm_regAt (hin h).1)).congr
    filter_upwards [open_starTube.eventually_mem h,
      (open_starTube.continuousOn_iff.mp hc h).eventually (c.open_source.eventually_mem hc')]
      with v hv hv'
    change c.symm (e.symm v) = u v
    rw [← hl _ (hin hv), ← he']
    exact c.left_inv hv'
  have hpatch (z) (h : z ∈ e.source) (h' : e z ∈ tube n b t) : z ∈ W := by
    have hz' : e.symm (e z) ∈ W := (hr h').2
    rwa [e.left_inv h] at hz'
  refine ⟨⟨d, e, hx, hz, t, ht, htgt, u, hp, fun z h ↦ hl _ (hin h), ?_, ?_⟩,
    fun z h ↦ (hpatch z h.1 h.2).1, fun z h ↦ hcomp z h.1, ?_,
    raw, fun _ h ↦ hframe h.1, hnormal, htangent⟩
  · intro x h h'
    obtain ⟨hn, he'⟩ := hb x h
    exact ⟨⟨fun i ↦ ⟨hn.2 i, h'.1 i⟩, h'.2⟩, he'⟩
  · intro s hs' hsρ
    let χ : ℂ × (Fin n → ℂ) → A.ratPt := fun p ↦ u (p.2, b)
    have hχ : ContinuousOn χ (domain n t) := hc.comp
      (continuous_snd.prodMk continuous_const).continuousOn (fun _ h ↦ ⟨h.2, mem_ball_self ht⟩)
    obtain ⟨g⟩ := normalGerm_of_inverse (j := j) (D := D) (l := fun i ↦ (a i).val)
      (χ := χ) w e hx hz hw heq ht (fun p h ↦ hl _ (hin ⟨h.2, mem_ball_self ht⟩))
    exact radiusTorus_normal hχ g hs' hsρ
  · intro x h
    obtain ⟨b', hb'⟩ := (hpatch x h.1 h.2).2.2
    refine ⟨b', ?_⟩
    intro z _
    have hrad : b'.radius z = q.radius z := by
      change ‖z.val.eval b'.a‖ = ‖z.val.eval q.a‖
      rw [hb']
    rw [hrad, hradius]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg norm (heq z i).symm

#print axioms exists_raw_weight_crossingChart

end Positive.Active.PolyDisc
