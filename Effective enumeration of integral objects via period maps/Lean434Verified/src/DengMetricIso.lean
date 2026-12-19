import DengWeightHiggs

/-! # Changes of metric coordinates in the canonical extension

The two measured fibres may be unrelated Lean types. A holomorphic isometry
of the coordinate bundles on the punctured open induces an isomorphism of
zero-weight modules. We derive the regularity of the inverse by Cramer's rule;
neither the matrix nor its inverse needs to extend through the boundary. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hol_inverse_matrix {X : Type*} [TopologicalSpace X] [Plots X]
    (A : X → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ)) {p : X}
    (h : ∀ i j, HolAt (fun q => A q (Pi.single i 1) j) p) (i j : ι) :
    HolAt (fun q => (A q).symm (Pi.single i 1) j) p := by
  let v := fun (k : ι) (q : X) => A q (Pi.single k 1)
  have hv : ∀ᶠ q in 𝓝 p, Submodule.span ℂ (Set.range fun k => v k q) = ⊤ := by
    filter_upwards with q
    have hfun : (fun k => v k q) = ⇑((Pi.basisFun ℂ ι).map (A q)) := by
      funext k
      rw [Module.Basis.map_apply, Pi.basisFun_apply]
    rw [hfun]; exact Module.Basis.span_eq _
  obtain ⟨c, he, hc⟩ := exists_hol_frame_coefficients_of_span (v := v)
    (s := fun _ => Pi.single i 1) hv (fun k l => (h k l).eventually)
    (fun _ => Eventually.of_forall fun _ => regAt_const)
  apply (hc j).self_of_nhds.congr
  filter_upwards [he] with q hq
  have eq := congrArg (A q).symm hq
  simp only [map_sum, map_smul, v, LinearEquiv.symm_apply_apply] at eq
  rw [eq]; simp [Finset.sum_apply, Pi.single_apply]

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] W p}

omit [Fintype ι] in
/-- A uniform metric comparison on one punctured neighbourhood suffices at
all nearby centres, even where the local equation does not vanish. -/
theorem HiggsNear.of_bounded (hD : IsClosed D) {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (ha : ∀ᶠ p in punctOn D y U, ∀ i j, HolAt (fun q => A q (Pi.single i 1) j) p)
    {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ p in punctOn D y U, ∀ v, ‖n p (A p v)‖ ≤ B * ‖m p v‖) :
    HiggsNear m n y A := by
  refine ⟨ha, ?_⟩
  have he : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, ∀ v, ‖n p (A p v)‖ ≤ B * ‖m p v‖ := by
    simp only [punctOn, punct, comap_comap, away, eventually_comap] at hb ⊢
    exact eventually_nhds_nhdsWithin.mpr hb
  filter_upwards [he] with z hz a ε hε
  have hr : 0 < a.radius z + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hc : ContinuousAt a.radius z := a.holAt_evalFn.continuousAt.norm
  refine ⟨B * (a.radius z + 1) ^ ε, mul_pos hB (Real.rpow_pos_of_pos hr _), ?_⟩
  filter_upwards [hz, ((punct_nhds D z).comp (punctOn_val D z U)).eventually
      (hc.tendsto.eventually_lt_const (lt_add_one _)),
      ((punct_val D z).comp (punctOn_val D z U)).eventually (a.pos hD)] with p hp hq h0 v
  change 0 < a.radius p.val.val at h0
  apply (hp v).trans
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.rpow_neg h0.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos h0 _)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0.le hq.le hε.le) hB.le

/-- There is only one extension of the given holomorphic isometry as a map
of the analytic modules, and it is invertible. -/
theorem weight_metric_iso (hD : IsClosed D) (A : OffOn D U → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (ha : ∀ᶠ p in punctOn D y U, ∀ i j, HolAt (fun q => A q (Pi.single i 1) j) p)
    (hi : ∀ᶠ p in punctOn D y U, ∀ v, ‖n p (A p v)‖ = ‖m p v‖) :
    ∃! e : weightStalk m y ≃ₗ[HolOs y] weightStalk n y,
      ∀ g, (e g).val = puncturedAction y (fun p => (A p).toLinearMap) g.val := by
  have hf : HiggsNear m n y (fun p => (A p).toLinearMap) := by
    apply HiggsNear.of_bounded hD ha one_pos
    filter_upwards [hi] with p hp v
    rw [one_mul]; exact (hp v).le
  have hg : HiggsNear n m y (fun p => (A p).symm.toLinearMap) := by
    apply HiggsNear.of_bounded hD _ one_pos
    · filter_upwards [hi] with p hp v
      rw [one_mul]; exact le_of_eq (by simpa using (hp ((A p).symm v)).symm)
    filter_upwards [ha] with p hp using hol_inverse_matrix A hp
  refine ⟨LinearEquiv.ofLinearMap (weightHiggs hD hf) (weightHiggs hD hg) ?_ ?_,
    fun _ => rfl, fun _ he => LinearEquiv.ext fun g => Subtype.ext (he g)⟩
  · apply LinearMap.ext
    rintro ⟨_, s, hs, rfl⟩
    apply Subtype.ext
    change (↑(fun p => A p ((A p).symm (s p))) : Germ (punctOn D y U) (ι → ℂ)) = ↑s
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p => (A p).apply_symm_apply _)
  · apply LinearMap.ext
    rintro ⟨_, s, hs, rfl⟩
    apply Subtype.ext
    change (↑(fun p => (A p).symm (A p (s p))) : Germ (punctOn D y U) (ι → ℂ)) = ↑s
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p => (A p).symm_apply_apply _)

#print axioms hol_inverse_matrix
#print axioms HiggsNear.of_bounded
#print axioms weight_metric_iso
end Positive.Active.Deng
end
