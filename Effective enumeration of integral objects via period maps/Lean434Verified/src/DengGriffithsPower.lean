import DengTensorMultiAlt
import DengTensorLowering
import Mathlib.Tactic.Ring

/-! # The Griffiths determinant character inside the tensor power, Deng (3.8)

For each label of weight p, take N p copies of the determinant block, each
occupying its actual rank in the ordinary tensor power. We prove the slot count,
the two indices, the transition character and the inclusion of a basis-independent
line in the indicated summand. Only the line, **not** the ambient summand, has rank
one. This is a statement on a fibre, not yet an extension across the boundary. -/
noncomputable section
open Module PiTensorProduct
namespace Positive.Active.Deng.GriffithsPower
open TensorBlocks TensorGrading
variable {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V]
  (N : ℕ) (p r : κ → ℕ)

abbrev Copies := Σ i, Fin (N * p i)
abbrev sizeAt (c : Copies N p) := r c.1
abbrev Factors := Slots (sizeAt N p r)

def order := N * ∑ i, p i * r i
def index := N * ∑ i, p i ^ 2 * r i

theorem factors_card : Fintype.card (Factors N p r) = order N p r := by
  simp only [Factors, Slots, Copies, sizeAt, Fintype.card_sigma, Fintype.card_fin,
    Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul, order,
    Finset.mul_sum, mul_assoc]

theorem index_eq : (∑ c : Copies N p, (sizeAt N p r c : ℤ) * (p c.1 : ℤ)) =
    (index N p r : ℤ) := by
  simp only [Copies, Fintype.sum_sigma, sizeAt, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, index, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem index_le {m : ℕ} (h : ∀ i, p i ≤ m) : index N p r ≤ order N p r * m := by
  rw [index, order, mul_assoc, Finset.sum_mul]
  refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [pow_two, mul_right_comm]
  exact Nat.mul_le_mul_left _ (h i)

/-- The sum of the complementary indices is exactly Q₀. -/
theorem coindex_eq {m : ℕ} (h : ∀ i, p i ≤ m) :
    (∑ c : Copies N p, sizeAt N p r c * (m - p c.1)) = order N p r * m - index N p r := by
  have he : (∑ c : Copies N p, sizeAt N p r c * (m - p c.1)) + index N p r = order N p r * m := by
    simp only [Copies, Fintype.sum_sigma, sizeAt, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, index, order, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      _ = N * p i * r i * ((m - p i) + p i) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (h i)]; ring
  exact Nat.eq_sub_of_add_eq he

variable (A : ℤ → Submodule ℂ V)
abbrev Frame := ∀ i, Basis (Fin (r i)) ℂ (A (p i))
variable {p r A}

/-- A generator of the actual image in the ungrouped tensor algebra. -/
def vector (b : Frame p r A) : Flat (sizeAt N p r) V :=
  multiAlt (r := sizeAt N p r) fun c j ↦ (b c.1 j : V)

theorem vector_ne_zero (b : Frame p r A) : vector N b ≠ 0 :=
  multiAlt_ne_zero (U := fun c : Copies N p ↦ A (p c.1)) (r := sizeAt N p r) (fun c ↦ b c.1)

theorem vector_mem (b : Frame p r A) : vector N b ∈ grade (Factors N p r) A (index N p r) := by
  rw [← index_eq]
  exact multiAlt_mem id A (fun c : Copies N p ↦ (p c.1 : ℤ)) (r := sizeAt N p r)
    (fun c j ↦ (b c.1 j : V)) (fun c j ↦ (b c.1 j).property)

theorem vector_change (b d : Frame p r A) :
    vector N d = (∏ i, (b i).det (d i) ^ p i) ^ N • vector N b := by
  have ht := multiAlt_changeBasis (U := fun c : Copies N p ↦ A (p c.1)) (r := sizeAt N p r)
    (fun c ↦ b c.1) (fun c ↦ d c.1)
  unfold vector
  rw [ht]
  congr 1
  rw [← Finset.prod_pow]
  simp only [Copies, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (∏ _ : Fin (N * p i), (b i).det (d i)) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm N, pow_mul]

def line (b : Frame p r A) : Submodule ℂ (Flat (sizeAt N p r) V) := ℂ ∙ vector N b

theorem line_le (b : Frame p r A) : line N b ≤ grade (Factors N p r) A (index N p r) :=
  (Submodule.span_singleton_le_iff_mem _ _).mpr (vector_mem N b)

theorem line_rank (b : Frame p r A) : finrank ℂ (line N b) = 1 :=
  finrank_span_singleton (vector_ne_zero N b)

private theorem line_le_line (b d : Frame p r A) : line N d ≤ line N b := by
  apply (Submodule.span_singleton_le_iff_mem _ _).mpr
  rw [vector_change N b d]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem line_independent (b d : Frame p r A) : line N b = line N d :=
  le_antisymm (line_le_line N d b) (line_le_line N b d)

variable [DecidableEq κ]

theorem image_at (b : Frame p r A) (l : List (Module.End ℂ V))
    (hl : ∀ θ ∈ l, ∀ i, ∀ x ∈ A i, θ x ∈ A (i - 1)) :
    (line N b).map (l.map (tensorHiggs (Factors N p r))).prod ≤
      grade (Factors N p r) A ((index N p r : ℤ) - l.length) := by
  rintro _ ⟨x, hx, rfl⟩
  exact tensorHiggs_prod_mem_grade l hl (line_le N b hx)

theorem image_zero (b : Frame p r A) (hA : ∀ i < 0, A i = ⊥) (l : List (Module.End ℂ V))
    (hl : ∀ θ ∈ l, ∀ i, ∀ x ∈ A i, θ x ∈ A (i - 1)) (h : index N p r < l.length) :
    (line N b).map (l.map (tensorHiggs (Factors N p r))).prod = ⊥ := by
  have hi := image_at N b l hl
  rw [grade_eq_bot_of_neg hA (sub_neg.mpr (Int.ofNat_lt.mpr h))] at hi
  exact eq_bot_iff.mpr hi

#print axioms factors_card
#print axioms index_eq
#print axioms coindex_eq
#print axioms vector_change
#print axioms line_le
#print axioms line_rank
#print axioms line_independent
#print axioms image_zero
end Positive.Active.Deng.GriffithsPower
end
