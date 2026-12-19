import DengGradedFrame

/-! # Uniform control of coordinates in a prolonged filtration quotient

Read an adapted frame in one fixed ambient chart. The upper columns span the
actual residue image at every point of the frame open. Their full rank and
independence of the quotient columns need to be checked only at the centre.
A small perturbation estimate for the combined columns then controls the
quotient coefficients by the norm of *any* representative, also on the divisor.
-/
noncomputable section
open Filter Topology Module AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 6000

namespace Positive.Active.Deng.GradedFrame
open Positive.Active.Higgs.Plucker.GeneralSNC.Descent

/-- A finite family independent at one point has a uniform lower bound for
its synthesis maps nearby. This includes the empty family. -/
theorem uniform_coordinates {X ι V : Type} [TopologicalSpace X] [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {x : X} {w : ι → X → V}
    (hw : ∀ i, ContinuousAt (w i) x) (hi : LinearIndependent ℂ (fun i ↦ w i x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ c : ι → ℂ, ‖c‖ ≤ C * ‖∑ i, c i • w i y‖ := by
  classical
  obtain ⟨K, hK, h⟩ := LinearMap.exists_antilipschitzWith _
    (Fintype.linearIndependent_iff'.mp hi)
  have hK' : 0 < (K : ℝ) := NNReal.coe_pos.mpr hK
  have hc (c : ι → ℂ) : ‖c‖ ≤ (K : ℝ) * ‖∑ i, c i • w i x‖ := by
    simpa only [LinearMap.lsum_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.smulRight_apply, LinearMap.id_apply] using
      ZeroHomClass.bound_of_antilipschitz _ h c
  have ht : Tendsto (fun y ↦ ∑ i, ‖w i x - w i y‖) (𝓝 x) (𝓝 (∑ i, ‖w i x - w i x‖)) :=
    tendsto_finsetSum _ fun i _ ↦ (tendsto_const_nhds.sub (hw i).tendsto).norm
  simp only [sub_self, norm_zero, Finset.sum_const_zero] at ht
  have ht' : Tendsto (fun y ↦ (K : ℝ) * ∑ i, ‖w i x - w i y‖) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (K : ℝ)
  refine ⟨2 * K, by positivity, ?_⟩
  filter_upwards [ht'.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with y hy c
  have hd : ‖(∑ i, c i • w i x) - ∑ i, c i • w i y‖ ≤ (∑ i, ‖w i x - w i y‖) * ‖c‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [← smul_sub, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm c i) (norm_nonneg _)
  have he := (hc c).trans (mul_le_mul_of_nonneg_left
    ((norm_le_norm_sub_add (∑ i, c i • w i x) (∑ i, c i • w i y)).trans
      (add_le_add_left hd _)) hK'.le)
  linarith only [he, mul_le_mul_of_nonneg_right hy.le (norm_nonneg c)]

variable {Y : SchFT ℂ} {E : Set Y.X} {k r l : ℕ} (B : System E k) (x : Y.ratPt)
  {P Q : Y.ratPt → Submodule ℂ (Cn k)} (u : B.prolong P ≤ B.prolong Q)
  (A : Frame (ModSh.Sub.inclusion u) r l)

/-- The chosen upper columns span the entire residue image; this assertion
needs neither a rank condition nor a normal form. -/
theorem stepImage_eq_span_upper {y : Y.ratPt} (hy : y ∈ A.U) :
    stepImage B x P y = Submodule.span ℂ (Set.range (fun i ↦ stepEval B x P y (A.u i y))) := by
  obtain ⟨b, hb⟩ := A.upper y hy
  rw [stepImage, ← span_read_basis b]
  simp only [hb]

/-- Uniform control modulo a moving subspace. Only the *central* quotient
is used to test independence. In particular no topology on a family of
quotient spaces, or choice of norm-minimizing representatives, is needed. -/
theorem uniform_coordinates_mod_span {X ι κ V : Type} [TopologicalSpace X]
    [Fintype ι] [Fintype κ] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {x : X} {a : ι → X → V} {b : κ → X → V} {W : X → Submodule ℂ V}
    (ha : ∀ i, ContinuousAt (a i) x) (hb : ∀ j, ContinuousAt (b j) x)
    (hs : ∀ᶠ y in 𝓝 x, W y = Submodule.span ℂ (Set.range (fun i ↦ a i y)))
    (hi : LinearIndependent ℂ (fun i ↦ a i x))
    (hq : LinearIndependent ℂ (fun j ↦ (W x).mkQ (b j x))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ (c : κ → ℂ) (v : V),
      (∑ j, c j • b j y) - v ∈ W y → ‖c‖ ≤ C * ‖v‖ := by
  let w : ι ⊕ κ → X → V := Sum.elim a b
  have hw : ∀ i, ContinuousAt (w i) x := Sum.rec ha hb
  have hz (i : ι) : (W x).mkQ (a i x) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [hs.self_of_nhds]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hli : LinearIndependent ℂ (fun i ↦ w i x) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    rw [Fintype.sum_sum_type] at hg
    simp only [w, Sum.elim_inl, Sum.elim_inr] at hg
    have hproj := congrArg (W x).mkQ hg
    simp only [map_add, map_sum, map_smul, hz, smul_zero, Finset.sum_const_zero, zero_add,
      map_zero] at hproj
    have hr : ∀ j, g (.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp hq (fun j ↦ g (.inr j)) hproj
    simp only [hr, zero_smul, Finset.sum_const_zero, add_zero] at hg
    exact Sum.rec (Fintype.linearIndependent_iff.mp hi (fun i ↦ g (.inl i)) hg) hr
  obtain ⟨C, hC, hbound⟩ := uniform_coordinates hw hli
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, hs] with y hy hs' c v hv
  rw [hs'] at hv
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  let t : ι ⊕ κ → ℂ := Sum.elim (fun i ↦ -d i) c
  have ht : (∑ i, t i • w i y) = v := by
    rw [Fintype.sum_sum_type]
    simp only [t, w, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, hd]
    abel
  have he := hy t
  rw [ht] at he
  exact le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr
    (fun j ↦ norm_le_pi_norm t (.inr j))) he

/-- Full rank of the upper residue image and `Reads` at the centre suffice
for the coefficient bound throughout a neighbourhood in the resolved sheet. -/
theorem stepCoordinates_bound_of_rank (hx : x ∈ A.U) (hA : Reads B x u A x)
    (hr : finrank ℂ (stepImage B x P x) = r) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ (c : Fin l → ℂ) (v : Cn k),
      (∑ j, c j • stepEval B x Q y (A.v j y)) - v ∈ stepImage B x P y →
        ‖c‖ ≤ C * ‖v‖ := by
  refine uniform_coordinates_mod_span (W := stepImage B x P)
    (a := fun i y ↦ stepEval B x P y (A.u i y)) (b := fun j y ↦ stepEval B x Q y (A.v j y))
    (fun i ↦ (stepEval_holAt B x (B.center x) (A.ru i hx)).continuousAt)
    (fun j ↦ (stepEval_holAt B x (B.center x) (A.rv j hx)).continuousAt) ?_ ?_ hA.1
  · exact (A.op.eventually_mem hx).mono fun _ hy ↦ stepImage_eq_span_upper B x u A hy
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      ← stepImage_eq_span_upper B x u A hx, hr]

/-- Application to the normal upper columns produced by `generalFlag_normal`.
The conclusion is on the full neighbourhood, not just its punctured part. -/
theorem stepCoordinates_bound (hx : x ∈ A.U) (hA : ∀ y ∈ A.U, Reads B x u A y)
    {L : Cn k →ₗ[ℂ] Cn r} {w : Fin r → Y.ratPt → Cn k}
    (hw : ∀ i, HolAt (w i) x) (hn : ∀ᶠ z in punct E x, B.Normal P x L w z.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ (c : Fin l → ℂ) (v : Cn k),
      (∑ j, c j • stepEval B x Q y (A.v j y)) - v ∈ stepImage B x P y →
        ‖c‖ ≤ C * ‖v‖ :=
  stepCoordinates_bound_of_rank B x u A hx (hA x hx)
    (stepImage_of_normal B x (B.center x) hw hn).2

#print axioms uniform_coordinates
#print axioms uniform_coordinates_mod_span
#print axioms stepImage_eq_span_upper
#print axioms stepCoordinates_bound_of_rank
#print axioms stepCoordinates_bound
end Positive.Active.Deng.GradedFrame
end
