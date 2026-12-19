import HiggsDiscGrowth

/-! # A uniform infinitesimal bound for each horizontal block

On a disc with a fixed central flag, apply Schwarz to its centred graph.
Change centre by a polarization isometry, then take a maximum over the
finitely many possible rank vectors. No compactness of the period domain
or of the image of the punctured chart is needed.
-/
noncomputable section
open Filter Topology Metric Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Higgs.Plucker
open PathGeneration HodgeAdapter Q478.Twelve.CentralPolarization
  Q478.Twelve.PolarizedDifferential Q478.Twelve.PolarizedCurvature
variable {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {M : Model V}

private theorem graph_disc_estimate (B : Flag M) (p : ℤ) :
    ∀ᶠ C : ℝ in atTop, ∀ F : ℂ → Flag M, F 0 = B → (∀ z, ‖z‖ ≤ 1 → HAt F z) → ∀ v,
      hodgeNorm (F 0) (lowering F 0 1 ((F 0).Q p v)) ≤ C * hodgeNorm (F 0) v := by
  let U : Set (Flag M) := B.hood ∩ (fun G => B.graph G p) ⁻¹' ball (B.graph B p) 1
  have hu : U ∈ 𝓝 B := inter_mem (B.open_hood.mem_nhds B.mem_hood)
    ((Flag.continuousAt_graph B.mem_hood p) (ball_mem_nhds _ zero_lt_one))
  obtain ⟨d,hd,h⟩ := Flag.radius ℂ hu
  let δ := min d 1
  have hδ : 0 < δ := lt_min hd zero_lt_one
  obtain ⟨e,he⟩ := exists_hodge_coordinates B rfl
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let J := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  filter_upwards [eventually_ge_atTop (‖L‖ * (1 / δ) * ‖J‖)] with C hc F h0 hf v
  have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) δ) : F z ∈ U := by
    apply h F 0 1 h0 (fun y hy => (hf y (by simpa using hy)).lineAt)
    rw [one_mul]; exact (mem_ball.mp hz).le.trans (min_le_left _ _)
  let G := fun z => B.graph (F z) p
  have hder : DifferentiableOn ℂ G (ball (0:ℂ) δ) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using (mem_ball.mp hz).le.trans (min_le_right d 1)
    exact ((hf z hz1).analyticAt_graph (hm z hz).1 p).differentiableAt.differentiableWithinAt
  have hmap : Set.MapsTo G (ball (0:ℂ) δ) (closedBall (G 0) 1) := by
    intro z hz
    rw [show G 0 = B.graph B p by simp only [G,h0]]
    exact ball_subset_closedBall (hm z hz).2
  have hcauchy := Complex.norm_fderiv_le_div_of_mapsTo_ball hder hmap hδ
  have hb : ‖fderiv ℂ G 0 1‖ ≤ 1 / δ := by
    simpa using ((fderiv ℂ G 0).le_opNorm 1).trans (mul_le_mul_of_nonneg_right hcauchy (norm_nonneg _))
  have hdv := congrArg (fun a : Module.End ℂ V => a v)
    (graph_derivative_block (hf 0 (by simp)) p 1)
  change fderiv ℂ (fun z => (F 0).graph (F z) p) 0 1 v = lowering F 0 1 ((F 0).Q p v) at hdv
  rw [← hdv, h0, ← he, ← he]
  have hv : ‖v‖ ≤ ‖J‖ * ‖e v‖ := by
    have hje : J (e v) = v := e.symm_apply_apply v
    simpa only [hje] using J.le_opNorm (e v)
  calc
    _ ≤ ‖L‖ * ‖(fderiv ℂ G 0 1) v‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (1 / δ * (‖J‖ * ‖e v‖)) := mul_le_mul_of_nonneg_left
      (((fderiv ℂ G 0 1).le_opNorm v).trans
        (mul_le_mul hb hv (norm_nonneg _) (by positivity))) (norm_nonneg _)
    _ = ‖L‖ * (1 / δ) * ‖J‖ * ‖e v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)

private theorem transport_horizontal {F : E → Flag M} {x : E} (e : V ≃ₗ[ℂ] V)
    (iso : ∀ v w, M.h (e v) (e w) = M.h v w) (hf : HAt F x) :
    HAt (FlagIsometry.push e iso ∘ F) x where
  rank i := by
    have eq (B : Flag M) : finrank ℂ ((FlagIsometry.push e iso B).fil i) =
        finrank ℂ (B.fil i) := (e.submoduleMap (B.fil i)).finrank_eq.symm
    simpa only [Function.comp_apply, eq] using hf.rank i
  lift i v hv := by
    obtain ⟨w,rfl⟩ := e.surjective v
    obtain ⟨s,hs,hsx,hd⟩ := hf.lift i w ((FlagIsometry.mem_push ..).mp hv)
    refine ⟨e ∘ s, ⟨(e.toContinuousLinearEquiv.analyticAt _).comp hs.hol,
      hs.mem.mono fun _ hy ↦ (FlagIsometry.mem_push ..).mpr hy⟩, congrArg e hsx, fun a ↦ ?_⟩
    have ha : fderiv ℂ (e ∘ s) x a = e (fderiv ℂ s x a) := DFunLike.congr_fun
      (e.toContinuousLinearEquiv.hasFDerivAt.comp x hs.hol.differentiableAt.hasFDerivAt).fderiv a
    rw [ha]
    exact (FlagIsometry.mem_push ..).mpr (hd _)

/-- The constant is fixed before the map and before the source vector. -/
theorem uniform_lowering_disc (M : Model V) (p : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℂ → Flag M, (∀ z, ‖z‖ ≤ 1 → HAt F z) → ∀ v,
      hodgeNorm (F 0) (lowering F 0 1 ((F 0).Q p v)) ≤ C * hodgeNorm (F 0) v := by
  let shape (A : Flag M) : ↥M.steps → Fin (finrank ℂ V + 1) := fun i =>
    ⟨finrank ℂ (A.grade i), Nat.lt_succ_of_le (A.grade i).finrank_le⟩
  have hc : ∀ᶠ C : ℝ in atTop, ∀ k : Set.range shape, ∀ F : ℂ → Flag M,
      shape (F 0) = k.val → (∀ z, ‖z‖ ≤ 1 → HAt F z) → ∀ v,
      hodgeNorm (F 0) (lowering F 0 1 ((F 0).Q p v)) ≤ C * hodgeNorm (F 0) v := by
    apply eventually_all.mpr
    rintro ⟨_,B,rfl⟩
    filter_upwards [graph_disc_estimate B p] with C h F he hf v
    obtain ⟨e,iso,ha⟩ := exists_carries_isometry (A := F 0) (B := B)
      (fun i hi => congrArg Fin.val (congrFun he ⟨i,hi⟩))
    let G := FlagIsometry.push e iso ∘ F
    have hg (z : ℂ) : Carries e (F z) (G z) := FlagIsometry.mem_push e iso (F z)
    have heq : G 0 = B := by
      apply MumfordTate.H.VHS.Flag.ext
      ext i w
      obtain ⟨u,rfl⟩ := e.surjective w
      rw [hg 0 i u, ha i u]
    have hh (z : ℂ) (hz : ‖z‖ ≤ 1) : HAt G z := transport_horizontal e iso (hf z hz)
    have hv := h G heq hh (e v)
    have h0 := lowering_marked (hf 0 (by simp)) (hh 0 (by simp)) iso (Eventually.of_forall hg) 1
    rw [(hg 0).graded_projection iso, h0, LinearEquiv.conj_apply] at hv
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,hodgeNorm,
      (hg 0).hodgeSq_eq iso] at hv
    exact hv
  obtain ⟨C,hC,h⟩ := ((eventually_gt_atTop (0:ℝ)).and hc).exists
  exact ⟨C,hC,fun F => h ⟨_,F 0,rfl⟩ F rfl⟩

#print axioms uniform_lowering_disc
end Positive.Active.Higgs.Plucker
end
