import Mathlib

/-! Restriction of scalars and extraction of a rank-one matrix, §4.1. -/

namespace Q473.Rank

variable {k L I N : Type*} [Field k] [Field L] [Algebra k L]
  [Fintype I] [Fintype N]

/-- The matrix over the extension field attached to a single block column. -/
noncomputable def weightedBlock (β : I → L) (f : I → I → N → N → k)
    (j : I) (a b : N) : L :=
  ∑ i, β i * algebraMap k L (f i j a b)

/-- Apply the original block matrix to a vector over the base field, then
combine the output blocks using the chosen coefficients in the extension. -/
noncomputable def restrictedBlockAction (β : I → L) (f : I → I → N → N → k)
    (x : I × N → k) (a : N) : L :=
  ∑ i, β i * algebraMap k L (∑ p : I × N, f i p.1 a p.2 * x p)

theorem restrictedBlockAction_apply (β : I → L) (f : I → I → N → N → k)
    (x : I × N → k) (a : N) :
    restrictedBlockAction β f x a =
      ∑ p : I × N, weightedBlock β f p.1 a p.2 * algebraMap k L (x p) := by
  simp only [restrictedBlockAction, weightedBlock, map_sum, map_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Each column belongs to the original image, via a base-field unit vector. -/
theorem weightedBlock_column_mem (β : I → L) (f : I → I → N → N → k)
    (j : I) (b : N) :
    (fun a => weightedBlock β f j a b) ∈ Set.range (restrictedBlockAction β f) := by
  classical
  refine ⟨fun p => if (j, b) = p then 1 else 0, ?_⟩
  funext a
  simp only [restrictedBlockAction, Finset.sum_mul_boole, Finset.mem_univ,
    if_true, weightedBlock]

/-- If the restricted image is a nonzero line, some weighted block has a
nonzero entry and all its two-by-two minors vanish. -/
theorem exists_weightedBlock_rank_one (β : I → L) (f : I → I → N → N → k)
    (v : N → L) (hv : v ≠ 0)
    (himage : Set.range (restrictedBlockAction β f) =
      Set.range (fun c : L => fun a => c * v a)) :
    ∃ j : I, (∃ a b, weightedBlock β f j a b ≠ 0) ∧
      ∀ a a' b b' : N, weightedBlock β f j a b * weightedBlock β f j a' b' =
        weightedBlock β f j a b' * weightedBlock β f j a' b := by
  have hnonzero : ∃ j a b, weightedBlock β f j a b ≠ 0 := by
    by_contra! hzero
    have hmem : v ∈ Set.range (restrictedBlockAction β f) := by
      rw [himage]
      exact ⟨1, funext fun a => one_mul (v a)⟩
    obtain ⟨x, hx⟩ := hmem
    apply hv
    rw [← hx]
    funext a
    rw [restrictedBlockAction_apply]
    simp [hzero]
  obtain ⟨j, hj⟩ := hnonzero
  refine ⟨j, hj, ?_⟩
  have hcolumn (b : N) : ∃ c : L, ∀ a, weightedBlock β f j a b = c * v a := by
    have hmem := weightedBlock_column_mem β f j b
    rw [himage] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, fun a => (congrFun hc a).symm⟩
  intro a a' b b'
  obtain ⟨c, hc⟩ := hcolumn b
  obtain ⟨d, hd⟩ := hcolumn b'
  rw [hc a, hd a', hd a, hc a']
  ac_rfl

/-- Transfer membership of the scalar-extended blocks to the extracted matrix. -/
theorem weightedBlock_mem (β : I → L) (f : I → I → N → N → k)
    (E : Submodule L (N → N → L))
    (hf : ∀ i j, (fun a b => algebraMap k L (f i j a b)) ∈ E)
    (j : I) : weightedBlock β f j ∈ E := by
  have heq : weightedBlock β f j =
      ∑ i, β i • (fun a b => algebraMap k L (f i j a b)) := by
    funext a b
    simp only [weightedBlock, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact E.sum_mem fun i _ => E.smul_mem (β i) (hf i j)

end Q473.Rank
