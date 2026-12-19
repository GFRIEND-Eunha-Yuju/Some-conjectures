import DengTensorFiltration
import DengGradeDet
import DengGraphGradeRank

/-! # Leading Hodge weight of one graph determinant

For `Q ∈ B.hood` the graph columns based at `B` span `Q.fil p`. Split
this moving step recursively at `Q`, then change basis in its top alternating tensor.
Individual graph columns need not be homogeneous. All tensor filtrations
below are on the ordinary tensor product, not on an exterior quotient.
-/
noncomputable section
open Module Q478.Hodge OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false

namespace Positive.Active.Higgs.Plucker
open HodgeAdapter Deng Deng.GradeDet Deng.TensorAlt Deng.TensorGrading

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {B Q : Flag M}

/-- Each column contributes at least `p`; count one extra for each subsequent step. -/
def stepDetWeight (Q : Flag M) (p : ℤ) : ℤ :=
  p * (stepRank Q p : ℤ) + ∑ j ∈ Finset.Ioc p M.hi, (stepRank Q j : ℤ)

theorem stepDetWeight_eq (h : Q ∈ B.hood) (p : ℤ) : stepDetWeight Q p = stepDetWeight B p := by
  simp only [stepDetWeight, stepRank_eq h]

theorem stepDetWeight_split (Q : Flag M) {p : ℤ} (hp : p < M.hi) :
    stepDetWeight Q p = p * (finrank ℂ (Q.grade p) : ℤ) + stepDetWeight Q (p + 1) := by
  have hs : Finset.Ioc p M.hi = insert (p + 1) (Finset.Ioc (p + 1) M.hi) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Ioc]
    omega
  rw [stepDetWeight, stepDetWeight, hs, Finset.sum_insert (by simp),
    stepRank_eq_grade_add Q p, Nat.cast_add]
  ring

/-- Descending through the actual steps, adjoin a basis of the current grade
before the already adapted basis of the next step. No strict jumps are required. -/
theorem exists_step_adaptedBasis (Q : Flag M) (p : ℤ) :
    ∃ (b : Basis (Fin (stepRank Q p)) ℂ (Q.fil p)) (w : Fin (stepRank Q p) → ℤ),
      (∑ i, w i) = stepDetWeight Q p ∧ ∀ i, p ≤ w i ∧ (b i : V) ∈ Q.grade (w i) := by
  generalize hn : (M.hi - p).toNat = n
  induction n generalizing p with
  | zero =>
    have hp : M.hi ≤ p := by omega
    have he : (grading Q).step p = (grading Q).piece p := by
      apply WindowWeights.step_eq_last
      intro q hq
      refine bot_unique (((grading Q).piece_le_step (show M.hi + 1 ≤ q by omega)).trans ?_)
      rw [grading_step, Q.pos.bot]
    rw [grading_step] at he
    refine ⟨finBasis ℂ (Q.fil p), fun _ ↦ p, ?_, fun i ↦ ⟨le_rfl,
      he.le (finBasis ℂ (Q.fil p) i).property⟩⟩
    rw [stepDetWeight, Finset.Ioc_eq_empty_of_le hp, Finset.sum_empty, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  | succ n ih =>
    obtain ⟨u, w, hw, hu⟩ := ih (p + 1) (by omega)
    let g := finBasis ℂ (Q.grade p)
    let b := splitBasis g u
    let e := b.indexEquiv (finBasis ℂ (Q.fil p))
    let a : Fin (finrank ℂ (Q.grade p)) ⊕ Fin (stepRank Q (p + 1)) → ℤ := Sum.elim (fun _ ↦ p) w
    refine ⟨b.reindex e, a ∘ e.symm, ?_, ?_⟩
    · rw [show (∑ i, (a ∘ e.symm) i) = ∑ i, a i from e.symm.sum_comp a,
        Fintype.sum_sum_type, stepDetWeight_split Q (by omega : p < M.hi)]
      simp only [a, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hw, mul_comm p]
    · intro i
      rw [Basis.reindex_apply, Function.comp_apply]
      cases e.symm i with
      | inl j =>
        rw [show (b (.inl j) : V) = g j from splitBasis_inl g u j]
        exact ⟨le_rfl, (g j).property⟩
      | inr j =>
        rw [show (b (.inr j) : V) = u j from splitBasis_inr g u j]
        exact ⟨le_trans (by omega : p ≤ p + 1) (hu j).1, (hu j).2⟩

/-- A full number of columns in the step suffices; the columns need not be
independent or adapted. The determinant accounts for the entire change of basis. -/
theorem altTensor_mem_stepDet_piece (Q : Flag M) (p : ℤ) {r : ℕ} (hr : r = stepRank Q p)
    (v : Fin r → V) (hv : ∀ i, v i ∈ Q.fil p) :
    altTensor V r v ∈ (tensorHodgeGrading (Fin r) (grading Q)).piece (stepDetWeight Q p) := by
  subst r
  obtain ⟨b, w, hw, hb⟩ := exists_step_adaptedBasis Q p
  let u : Fin (stepRank Q p) → Q.fil p := fun i ↦ ⟨v i, hv i⟩
  change altTensor V _ ((Q.fil p).subtype ∘ u) ∈ _
  rw [← map_altTensor, altTensor_eq_det_smul b u, map_smul, map_altTensor]
  refine Submodule.smul_mem _ _ ?_
  rw [altTensor, MultilinearMap.alternatization_apply]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [MultilinearMap.domDomCongr_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  refine Submodule.smul_mem _ _ ?_
  exact tprod_mem_tensorWeightSpace (p := id) (U := Q.grade) (w := w ∘ σ)
    ((Equiv.sum_comp σ w).trans hw) (fun i ↦ (hb (σ i)).2)

/-- The total weight is computed at the centre `B`, but the grading is at `Q`. -/
theorem graphFrame_altTensor_mem_piece (h : Q ∈ B.hood) (p : ℤ) :
    altTensor V (stepRank B p) (graphFrame B Q p) ∈
      (tensorHodgeGrading (Fin (stepRank B p)) (grading Q)).piece (stepDetWeight B p) := by
  rw [← stepDetWeight_eq h p]
  exact altTensor_mem_stepDet_piece Q p (stepRank_eq h p).symm _ (fun i ↦ B.graph_mem Q p _)

/-- Membership in the actual convolution filtration. -/
theorem graphFrame_altTensor_mem_step (h : Q ∈ B.hood) (p : ℤ) :
    altTensor V (stepRank B p) (graphFrame B Q p) ∈
      (tensorHodgeGrading (Fin (stepRank B p)) (grading Q)).step (stepDetWeight B p) :=
  (tensorHodgeGrading _ (grading Q)).piece_le_step le_rfl (graphFrame_altTensor_mem_piece h p)

/-- In a filtered target only step membership is asserted: the comparison
map need not preserve the splitting, nor even be injective. -/
theorem graphFrame_altTensor_filtered_map (h : Q ∈ B.hood) (p : ℤ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (D : HodgeGrading ℂ W) (f : V →ₗ[ℂ] W)
    (hf : ∀ j, ∀ v ∈ Q.fil j, f v ∈ D.step j) :
    altTensor W (stepRank B p) (f ∘ graphFrame B Q p) ∈
      (tensorHodgeGrading (Fin (stepRank B p)) D).step (stepDetWeight B p) := by
  rw [← map_altTensor]
  let T := PiTensorProduct.map (fun _ : Fin (stepRank B p) ↦ f)
  suffices hm : (tensorHodgeGrading (Fin (stepRank B p)) (grading Q)).step (stepDetWeight B p) ≤
      ((tensorHodgeGrading (Fin (stepRank B p)) D).step (stepDetWeight B p)).comap T from
    hm (graphFrame_altTensor_mem_step h p)
  rw [tensorHodgeGrading_step, tensorHodgeGrading_step, grading_step]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, v, ha, hv, rfl⟩
  exact Submodule.subset_span ⟨a, f ∘ v, ha, fun i ↦ hf _ _ (hv i),
    (PiTensorProduct.map_tprod (fun _ ↦ f) v).symm⟩

/-- Projecting back to the centre recovers the tensor of its original basis. -/
theorem graphFrame_altTensor_ne_zero (h : Q ∈ B.hood) (p : ℤ) :
    altTensor V (stepRank B p) (graphFrame B Q p) ≠ 0 := by
  let f := (B.P p).toLinearMap.codRestrict (B.fil p) (B.P_mem p)
  have hf : f ∘ graphFrame B Q p = ⇑(finBasis ℂ (B.fil p)) := by
    funext i
    apply Subtype.ext
    exact (Flag.P_graph h p _).trans (B.P_eq (finBasis ℂ (B.fil p) i).property)
  intro hz
  apply altTensor_basis_ne_zero (finBasis ℂ (B.fil p))
  rw [← hf, ← map_altTensor, hz, map_zero]

/-- Sharpness: the graph determinant is not in the next step, even at rank zero. -/
theorem graphFrame_altTensor_mem_step_iff (h : Q ∈ B.hood) (p k : ℤ) :
    altTensor V (stepRank B p) (graphFrame B Q p) ∈
      (tensorHodgeGrading (Fin (stepRank B p)) (grading Q)).step k ↔ k ≤ stepDetWeight B p := by
  let D := tensorHodgeGrading (Fin (stepRank B p)) (grading Q)
  refine ⟨fun hx ↦ le_of_not_gt fun hk ↦ ?_, fun hk ↦ D.piece_le_step hk
    (graphFrame_altTensor_mem_piece h p)⟩
  have hz := D.proj_below hk hx
  rw [D.proj_piece _ _ _ (graphFrame_altTensor_mem_piece h p), ite_eq_left rfl] at hz
  exact graphFrame_altTensor_ne_zero h p hz

/-- The weight projection itself, including its value at the leading weight. -/
theorem graphFrame_altTensor_proj (h : Q ∈ B.hood) (p k : ℤ) :
    (tensorHodgeGrading (Fin (stepRank B p)) (grading Q)).proj k
        (altTensor V (stepRank B p) (graphFrame B Q p)) =
      if k = stepDetWeight B p then altTensor V (stepRank B p) (graphFrame B Q p) else 0 :=
  (tensorHodgeGrading _ (grading Q)).proj_piece k _ _ (graphFrame_altTensor_mem_piece h p)

/-- Even the separate slot projectors vanish off the specified total weight. -/
theorem graphFrame_altTensor_map_Q_eq_zero (h : Q ∈ B.hood) (p : ℤ)
    (w : Fin (stepRank B p) → ℤ) (hw : ∑ i, w i ≠ stepDetWeight B p) :
    PiTensorProduct.map (fun i ↦ (Q.Q (w i)).toLinearMap)
      (altTensor V (stepRank B p) (graphFrame B Q p)) = 0 := by
  let T := PiTensorProduct.map (fun i ↦ (Q.Q (w i)).toLinearMap)
  suffices he : (tensorHodgeGrading (Fin (stepRank B p)) (grading Q)).piece (stepDetWeight B p)
      ≤ LinearMap.ker T from he (graphFrame_altTensor_mem_piece h p)
  rw [tensorHodgeGrading_piece]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, v, ha, hv, rfl⟩
  have hne : w ≠ a := by rintro rfl; exact hw ha
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  change T (PiTensorProduct.tprod ℂ v) = 0
  unfold T
  rw [PiTensorProduct.map_tprod]
  exact (PiTensorProduct.tprod ℂ).map_coord_zero i ((Q_on_grade Q (w i) (hv i)).trans (ite_eq_right hi))

section Lowering
open Q478.Twelve.PolarizedDifferential
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → Flag M} {x : E}

/-- Ordered tangent directions need not commute. Each actual polarized lowering
shifts the total degree by one. This is a fibrewise statement, not a jet identity. -/
theorem graphFrame_altTensor_lowering_mem_piece (h : F x ∈ B.hood) (p : ℤ) (l : List E) :
    (l.map (tensorHiggs (Fin (stepRank B p)) ∘ lowering F x)).prod
      (altTensor V (stepRank B p) (graphFrame B (F x) p)) ∈
      (tensorHodgeGrading (Fin (stepRank B p)) (grading (F x))).piece
        (stepDetWeight B p - l.length) := by
  have hd : ∀ θ ∈ l.map (lowering F x), ∀ k, ∀ v ∈ (F x).grade k, θ v ∈ (F x).grade (k - 1) := by
    intro θ hθ k v hv
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hθ
    rw [lowering_on_grade (F := F) (x := x) u hv]
    exact Subtype.property _
  have ht := tensorHiggs_prod_mem_grade (ι := Fin (stepRank B p)) (P := stepDetWeight B p)
    _ hd (graphFrame_altTensor_mem_piece h p)
  rw [List.length_map, List.map_map] at ht
  exact ht

/-- Only a drop by the length of the list can have nonzero projection. -/
theorem graphFrame_altTensor_lowering_proj_eq_zero (h : F x ∈ B.hood) (p : ℤ) (l : List E)
    {k : ℤ} (hk : k ≠ stepDetWeight B p - l.length) :
    (tensorHodgeGrading (Fin (stepRank B p)) (grading (F x))).proj k
      ((l.map (tensorHiggs (Fin (stepRank B p)) ∘ lowering F x)).prod
        (altTensor V (stepRank B p) (graphFrame B (F x) p))) = 0 :=
  ((tensorHodgeGrading _ (grading (F x))).proj_piece k _ _
    (graphFrame_altTensor_lowering_mem_piece h p l)).trans (ite_eq_right hk)

/-- Beyond the distance to the bottom of the tensor window the entire iterate
vanishes. For an effective model with `M.lo = 0` the cutoff is `stepDetWeight B p`. -/
theorem graphFrame_altTensor_lowering_eq_zero (h : F x ∈ B.hood) (p : ℤ) (l : List E)
    (hl : stepDetWeight B p - (stepRank B p : ℤ) * M.lo < l.length) :
    (l.map (tensorHiggs (Fin (stepRank B p)) ∘ lowering F x)).prod
      (altTensor V (stepRank B p) (graphFrame B (F x) p)) = 0 := by
  have hs (j : ℤ) (hj : (grading (F x)).piece j ≠ ⊥) : M.lo ≤ id j ∧ id j ≤ M.hi := by
    apply Finset.mem_Icc.mp
    change j ∈ M.steps
    by_contra hn
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj
    apply hne
    rw [← (F x).sum_Q v]
    exact Finset.sum_eq_zero fun i hi ↦ (Q_on_grade (F x) i hv).trans
      (ite_eq_right (show i ≠ j from fun e ↦ hn (e ▸ hi)))
  have hx := graphFrame_altTensor_lowering_mem_piece h p l
  have hb : (tensorHodgeGrading (Fin (stepRank B p)) (grading (F x))).piece
      (stepDetWeight B p - l.length) = ⊥ := by
    rw [tensorHodgeGrading_piece]
    by_contra hn
    have hlo := (tensorWeightSpace_bounds hs hn).1
    rw [Fintype.card_fin] at hlo
    omega
  rwa [hb, Submodule.mem_bot] at hx

end Lowering
end Positive.Active.Higgs.Plucker
end
