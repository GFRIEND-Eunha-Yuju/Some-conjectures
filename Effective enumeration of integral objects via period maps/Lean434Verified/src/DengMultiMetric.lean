import DengTensorRealization
import DengGriffithsInclusion

/-! # The product metric on alternating blocks and the Griffiths determinant line

Regrouping all the slots is just currying the orthonormal coordinates. We prove
this on the whole tensor space, then use it to compute the Hilbert metric on
flattened blocks. The Hilbert norm here is not the projective seminorm.

Each signed sum is divided by the square root of its own rank factorial.
Pulling back through the resulting injective map gives the Griffiths metric
on the source of `GriffithsPower.inclusion`, with `N * p i` copies of block `i`.
No rank, multiplicity or tensor exponent is required to be positive.
-/
noncomputable section
open Module PiTensorProduct
set_option autoImplicit false
namespace Positive.Active.Deng

/-- Transport a positive definite form without installing any global norm instance. -/
@[instance_reducible] private def pullbackHilbertCore {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (c : InnerProductSpace.Core ℂ Y) (f : X →ₗ[ℂ] Y)
    (hf : Function.Injective f) : InnerProductSpace.Core ℂ X where
  inner x y := c.inner (f x) (f y)
  conj_inner_symm x y := c.conj_inner_symm (f x) (f y)
  re_inner_nonneg x := c.re_inner_nonneg (f x)
  add_left x y z := by rw [map_add]; exact c.add_left _ _ _
  smul_left x y a := by rw [map_smul]; exact c.smul_left _ _ _
  definite x hx := hf ((c.definite (f x) hx).trans (map_zero f).symm)

namespace TensorBlocks
open TensorAlt
variable {ι : Type*} [Fintype ι]

section Grouping
variable (r : ι → ℕ) (κ : Type*) [Fintype κ]
local notation "H" => EuclideanSpace ℂ κ

/-- Realize each block first, and then realize the outer tensor product. -/
def groupedRealization : Grouped r H ≃ₗ[ℂ] EuclideanSpace ℂ (∀ i, Fin (r i) → κ) :=
  (PiTensorProduct.congr (fun i ↦ tensorRealization (fun _ : Fin (r i) ↦ κ))).trans
    (tensorRealization (fun i ↦ Fin (r i) → κ))

variable {r κ} in
@[simp] theorem groupedRealization_tprod (x : ∀ i, Row r H i) :
    groupedRealization r κ (tprod ℂ x) =
      hilbertPure (fun i ↦ tensorRealization (fun _ : Fin (r i) ↦ κ) (x i)) := by
  rw [groupedRealization, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
    tensorRealization_tprod]

variable [DecidableEq ι]

/-- The iterated Hilbert metric on the whole product of row spaces. -/
@[instance_reducible] def groupedHilbertCore : InnerProductSpace.Core ℂ (Grouped r H) :=
  pullbackHilbertCore (InnerProductSpace.toCore (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (∀ i, Fin (r i) → κ)))
    (groupedRealization r κ).toLinearMap (groupedRealization r κ).injective

/-- Currying a multi-index is a permutation of the Hilbert coordinates. -/
def curryCoordinates :
    EuclideanSpace ℂ (Slots r → κ) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (∀ i, Fin (r i) → κ) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.piCurry (fun i (_ : Fin (r i)) ↦ κ))

variable {r κ}

/-- The two realizations commute with regrouping on *all* tensors. -/
theorem groupedRealization_group (x : Flat r H) :
    groupedRealization r κ (group r H x) =
      curryCoordinates r κ (tensorRealization (fun _ : Slots r ↦ κ) x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    simp only [map_smul, group_tprod, groupedRealization_tprod, tensorRealization_tprod]
    apply congrArg (a • ·)
    apply PiLp.ext
    intro p
    change (∏ i, ∏ j : Fin (r i), v ⟨i, j⟩ (p i j)) = ∏ s : Slots r, v s (p s.1 s.2)
    exact (Fintype.prod_sigma (fun s : Slots r ↦ v s (p s.1 s.2))).symm
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The iterated pullback agrees with the single flat Hilbert pairing. -/
theorem inner_group (x y : Flat r H) :
    inner ℂ (groupedRealization r κ (group r H x)) (groupedRealization r κ (group r H y)) =
      tensorHilbertInner x y := by
  rw [groupedRealization_group, groupedRealization_group, LinearIsometryEquiv.inner_map_map]
  rfl

theorem groupedHilbertCore_inner (x y : Flat r H) :
    (groupedHilbertCore r κ).inner (group r H x) (group r H y) = tensorHilbertInner x y :=
  inner_group x y

theorem norm_group (x : Flat r H) :
    ‖groupedRealization r κ (group r H x)‖ = tensorHilbertNorm x := by
  rw [groupedRealization_group, LinearIsometryEquiv.norm_map]
  rfl

/-- The rows themselves can be arbitrary tensors, not just pure tensors. -/
theorem inner_flatten_tprod (x y : ∀ i, Row r H i) :
    tensorHilbertInner ((group r H).symm (tprod ℂ x)) ((group r H).symm (tprod ℂ y)) =
      ∏ i, tensorHilbertInner (x i) (y i) := by
  rw [← inner_group, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    groupedRealization_tprod, groupedRealization_tprod, inner_hilbertPure]
  rfl

theorem norm_flatten_tprod (x : ∀ i, Row r H i) :
    tensorHilbertNorm ((group r H).symm (tprod ℂ x)) = ∏ i, tensorHilbertNorm (x i) := by
  rw [← norm_group, LinearEquiv.apply_symm_apply, groupedRealization_tprod, norm_hilbertPure]
  rfl

end Grouping

/-- The normalization is per block, not the factorial of the total number of slots. -/
def blockScale (r : ι → ℕ) : ℂ := ∏ i, (↑((Real.sqrt ((r i).factorial : ℝ))⁻¹) : ℂ)

theorem blockScale_eq (r : ι → ℕ) :
    blockScale r = ↑((Real.sqrt (∏ i, ((r i).factorial : ℝ)))⁻¹) := by
  rw [blockScale, ← Complex.ofReal_prod, Finset.prod_inv_distrib,
    Real.sqrt_prod _ (fun _ _ ↦ Nat.cast_nonneg _)]

theorem blockScale_ne_zero (r : ι → ℕ) : blockScale r ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr
    (Nat.cast_pos.mpr (Nat.factorial_pos (r i)))))

variable {r : ι → ℕ}
section Normalization
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Flatten the product of the normalized alternating maps. -/
def normalizedMultiAlt (v : ∀ i, Fin (r i) → V) : Flat r V :=
  (group r V).symm (tprod ℂ (fun i ↦ normalizedAltTensor V (r i) (v i)))

theorem normalizedMultiAlt_eq_smul (v : ∀ i, Fin (r i) → V) :
    normalizedMultiAlt v = blockScale r • multiAlt v := by
  simp only [normalizedMultiAlt, normalizedAltTensor, AlternatingMap.smul_apply]
  rw [MultilinearMap.map_smul_univ, map_smul]
  rfl

theorem map_normalizedMultiAlt (f : V →ₗ[ℂ] W) (v : ∀ i, Fin (r i) → V) :
    PiTensorProduct.map (fun _ : Slots r ↦ f) (normalizedMultiAlt v) =
      normalizedMultiAlt (fun i ↦ f ∘ v i) := by
  rw [normalizedMultiAlt_eq_smul, map_smul, map_multiAlt, normalizedMultiAlt_eq_smul]

end Normalization

section Metric
variable [DecidableEq ι] {κ : Type*} [Fintype κ]
local notation "H" => EuclideanSpace ℂ κ

/-- The unscaled signed sums retain one factorial per block. -/
theorem inner_multiAlt (v w : ∀ i, Fin (r i) → H) :
    tensorHilbertInner (multiAlt v) (multiAlt w) =
      ∏ i, ((r i).factorial : ℂ) * (Matrix.of fun j k ↦ inner ℂ (v i j) (w i k)).det := by
  simp only [multiAlt, inner_flatten_tprod, inner_altTensor]

theorem norm_sq_multiAlt (v : ∀ i, Fin (r i) → H) :
    tensorHilbertNorm (multiAlt v) ^ 2 =
      ∏ i, ((r i).factorial : ℝ) * (Matrix.gram ℂ (v i)).det.re := by
  simp only [multiAlt, norm_flatten_tprod, ← Finset.prod_pow, norm_sq_altTensor]

/-- The determinant pairing, without any orthogonality hypothesis between blocks. -/
theorem inner_normalizedMultiAlt (v w : ∀ i, Fin (r i) → H) :
    tensorHilbertInner (normalizedMultiAlt v) (normalizedMultiAlt w) =
      ∏ i, (Matrix.of fun j k ↦ inner ℂ (v i j) (w i k)).det := by
  simp only [normalizedMultiAlt, inner_flatten_tprod, inner_normalizedAltTensor]

theorem norm_sq_normalizedMultiAlt (v : ∀ i, Fin (r i) → H) :
    tensorHilbertNorm (normalizedMultiAlt v) ^ 2 = ∏ i, (Matrix.gram ℂ (v i)).det.re := by
  simp only [normalizedMultiAlt, norm_flatten_tprod, ← Finset.prod_pow, norm_sq_normalizedAltTensor]

/-- The Gram determinant is a nonnegative real, also for dependent columns. -/
theorem gram_det_re_eq_norm {n : ℕ} (v : Fin n → H) :
    (Matrix.gram ℂ v).det.re = ‖(Matrix.gram ℂ v).det‖ := by
  rw [Matrix.gram, ← inner_normalizedAltTensor, tensorHilbertInner, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.norm_of_nonneg (sq_nonneg _)]

end Metric
end TensorBlocks

namespace GriffithsPower
open TensorBlocks
variable {ι : Type*} [Fintype ι] (N : ℕ) (p r : ι → ℕ)

/-- Collapse the actual repeated blocks, including zero multiplicities. -/
theorem prod_copies {M : Type*} [CommMonoid M] (f : ι → M) :
    (∏ c : Copies N p, f c.1) = (∏ i, f i ^ p i) ^ N := by
  rw [← Finset.prod_pow]
  simp only [Copies, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change (∏ _ : Fin (N * p i), f i) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm N, pow_mul]

theorem blockScale_sizeAt : blockScale (sizeAt N p r) =
    ↑((Real.sqrt ((∏ i, ((r i).factorial : ℝ) ^ p i) ^ N))⁻¹) := by
  rw [blockScale_eq, ← prod_copies]

section Inclusion
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ℤ → Submodule ℂ V)

/-- The normalized map on the tensor product of exterior powers, independent of frames. -/
def normalizedInclusion : source N p r A →ₗ[ℂ] Flat (sizeAt N p r) V :=
  blockScale (sizeAt N p r) • inclusion N p r A

theorem normalizedInclusion_injective : Function.Injective (normalizedInclusion N p r A) := by
  intro x y h
  simp only [normalizedInclusion, LinearMap.smul_apply] at h
  exact inclusion_injective N p r A ((smul_right_inj (blockScale_ne_zero _)).mp h)

variable {p r A}

theorem range_normalizedInclusion (b : Frame p r A) :
    LinearMap.range (normalizedInclusion N p r A) = line N b := by
  rw [normalizedInclusion, LinearMap.range_smul _ _ (blockScale_ne_zero _), range_inclusion N b]

/-- Arbitrary decomposable wedges, not necessarily bases or in top degree. -/
theorem normalizedInclusion_tprod_ιMulti
    (v : ∀ c : Copies N p, Fin (r c.1) → A (p c.1)) :
    normalizedInclusion N p r A (tprod ℂ (fun c ↦ exteriorPower.ιMulti ℂ (r c.1) (v c))) =
      normalizedMultiAlt (r := sizeAt N p r) (fun c j ↦ (v c j).val) := by
  rw [normalizedInclusion, LinearMap.smul_apply, inclusion, normalizedMultiAlt_eq_smul]
  exact congrArg (blockScale (sizeAt N p r) • ·)
    (detInclusion_tprod_ιMulti (r := sizeAt N p r) (U := terms N p A) v)

/-- The product of top basis wedges in the actual source of the Griffiths inclusion. -/
def frameWedge (b : Frame p r A) : source N p r A :=
  tprod ℂ (fun c : Copies N p ↦ exteriorPower.ιMulti ℂ (r c.1) (b c.1))

theorem inclusion_frameWedge (b : Frame p r A) : inclusion N p r A (frameWedge N b) = vector N b :=
  detInclusion_tprod_basis (r := sizeAt N p r) (U := terms N p A) (fun c ↦ b c.1)

/-- The normalized ambient generator has the same weight and spans the same line. -/
def normalizedVector (b : Frame p r A) : Flat (sizeAt N p r) V :=
  normalizedMultiAlt (r := sizeAt N p r) fun c j ↦ (b c.1 j : V)

theorem normalizedVector_eq_smul (b : Frame p r A) :
    normalizedVector N b = blockScale (sizeAt N p r) • vector N b :=
  normalizedMultiAlt_eq_smul (r := sizeAt N p r) (fun c j ↦ (b c.1 j : V))

theorem normalizedInclusion_frameWedge (b : Frame p r A) :
    normalizedInclusion N p r A (frameWedge N b) = normalizedVector N b := by
  rw [normalizedInclusion, LinearMap.smul_apply, inclusion_frameWedge, normalizedVector_eq_smul]

theorem normalizedVector_ne_zero (b : Frame p r A) : normalizedVector N b ≠ 0 := by
  rw [normalizedVector_eq_smul]
  exact smul_ne_zero (blockScale_ne_zero _) (vector_ne_zero N b)

theorem normalizedVector_mem (b : Frame p r A) :
    normalizedVector N b ∈ TensorGrading.grade (Factors N p r) A (index N p r) := by
  rw [normalizedVector_eq_smul]
  exact Submodule.smul_mem _ _ (vector_mem N b)

theorem span_normalizedVector (b : Frame p r A) : ℂ ∙ normalizedVector N b = line N b := by
  rw [normalizedVector_eq_smul,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (blockScale_ne_zero _)), line]

theorem normalizedVector_change (b d : Frame p r A) :
    normalizedVector N d = (∏ i, (b i).det (d i) ^ p i) ^ N • normalizedVector N b := by
  rw [normalizedVector_eq_smul, vector_change N b d, normalizedVector_eq_smul, smul_comm]

end Inclusion

section Metric
variable [DecidableEq ι] {κ : Type*} [Fintype κ]
variable (A : ℤ → Submodule ℂ (EuclideanSpace ℂ κ))

/-- A positive definite Hermitian metric on the actual product of exterior powers.
The construction does not use a basis of any of the summands. -/
@[instance_reducible] def determinantCore : InnerProductSpace.Core ℂ (source N p r A) :=
  pullbackHilbertCore (tensorHilbertCore (fun _ : Factors N p r ↦ κ))
    (normalizedInclusion N p r A) (normalizedInclusion_injective N p r A)

variable {p r A}

theorem determinantCore_inner (x y : source N p r A) :
    (determinantCore N p r A).inner x y =
      tensorHilbertInner (normalizedInclusion N p r A x) (normalizedInclusion N p r A y) := rfl

/-- The normalized pullback gives the product of determinant metrics even when
vectors in different copies of the same block are chosen independently. -/
theorem determinantCore_tprod_ιMulti
    (v w : ∀ c : Copies N p, Fin (r c.1) → A (p c.1)) :
    (determinantCore N p r A).inner
      (tprod ℂ (fun c ↦ exteriorPower.ιMulti ℂ (r c.1) (v c)))
      (tprod ℂ (fun c ↦ exteriorPower.ιMulti ℂ (r c.1) (w c))) =
        ∏ c : Copies N p, (Matrix.of fun j k ↦ inner ℂ (v c j).val (w c k).val).det := by
  rw [determinantCore_inner, normalizedInclusion_tprod_ιMulti, normalizedInclusion_tprod_ιMulti,
    inner_normalizedMultiAlt]

/-- Unnormalized metric of the existing Griffiths generator, with `N * p i` copies. -/
theorem inner_vector (b d : Frame p r A) :
    tensorHilbertInner (vector N b) (vector N d) =
      (∏ i, (((r i).factorial : ℂ) *
        (Matrix.of fun j k ↦ inner ℂ (b i j).val (d i k).val).det) ^ p i) ^ N := by
  rw [vector, vector, inner_multiAlt, ← prod_copies]

theorem norm_sq_vector (b : Frame p r A) :
    tensorHilbertNorm (vector N b) ^ 2 =
      (∏ i, (((r i).factorial : ℝ) * (Matrix.gram ℂ (fun j ↦ (b i j).val)).det.re) ^ p i) ^ N := by
  rw [vector, norm_sq_multiAlt, ← prod_copies]

/-- Mixed Hermitian pairing of two normalized Griffiths frames. -/
theorem inner_normalizedVector (b d : Frame p r A) :
    tensorHilbertInner (normalizedVector N b) (normalizedVector N d) =
      (∏ i, (Matrix.of fun j k ↦ inner ℂ (b i j).val (d i k).val).det ^ p i) ^ N := by
  rw [normalizedVector, normalizedVector, inner_normalizedMultiAlt, ← prod_copies]

/-- The `N`-th power of the Griffiths determinant metric, without factorials. -/
theorem norm_sq_normalizedVector (b : Frame p r A) :
    tensorHilbertNorm (normalizedVector N b) ^ 2 =
      (∏ i, (Matrix.gram ℂ (fun j ↦ (b i j).val)).det.re ^ p i) ^ N := by
  rw [normalizedVector, norm_sq_normalizedMultiAlt, ← prod_copies]

/-- The determinant pairing on the source, evaluated on products of basis wedges. -/
theorem determinantCore_frameWedge (b d : Frame p r A) :
    (determinantCore N p r A).inner (frameWedge N b) (frameWedge N d) =
      (∏ i, (Matrix.of fun j k ↦ inner ℂ (b i j).val (d i k).val).det ^ p i) ^ N := by
  rw [determinantCore_inner, normalizedInclusion_frameWedge, normalizedInclusion_frameWedge,
    inner_normalizedVector]

/-- Squared length of a basis wedge in the metric on the source itself. -/
theorem determinantCore_frameWedge_self (b : Frame p r A) :
    ((determinantCore N p r A).inner (frameWedge N b) (frameWedge N b)).re =
      (∏ i, (Matrix.gram ℂ (fun j ↦ (b i j).val)).det.re ^ p i) ^ N := by
  rw [determinantCore_inner, normalizedInclusion_frameWedge,
    ← tensorHilbertNorm_sq_eq_re_inner, norm_sq_normalizedVector]

/-- Change of frame multiplies the local squared length by the squared modulus
of the very same transition character as for the algebraic inclusion. -/
theorem weighted_gram_change (b d : Frame p r A) :
    (∏ i, (Matrix.gram ℂ (fun j ↦ (d i j).val)).det.re ^ p i) ^ N =
      ‖(∏ i, (b i).det (d i) ^ p i) ^ N‖ ^ 2 *
        (∏ i, (Matrix.gram ℂ (fun j ↦ (b i j).val)).det.re ^ p i) ^ N := by
  rw [← norm_sq_normalizedVector N d, ← norm_sq_normalizedVector N b,
    normalizedVector_change N b d, tensorHilbertNorm, map_smul, norm_smul, mul_pow]
  rfl

theorem norm_sq_normalizedVector_eq_prod_norm (b : Frame p r A) :
    tensorHilbertNorm (normalizedVector N b) ^ 2 =
      (∏ i, ‖(Matrix.gram ℂ (fun j ↦ (b i j).val)).det‖ ^ p i) ^ N := by
  simp only [norm_sq_normalizedVector, gram_det_re_eq_norm]

/-- Positivity follows from the injective realization and the nonzero generator. -/
theorem weighted_gram_pos (b : Frame p r A) :
    0 < (∏ i, (Matrix.gram ℂ (fun j ↦ (b i j).val)).det.re ^ p i) ^ N := by
  rw [← norm_sq_normalizedVector N b]
  exact sq_pos_of_ne_zero ((tensorHilbertNorm_eq_zero_iff _).not.mpr (normalizedVector_ne_zero N b))

end Metric

section Readout
variable [DecidableEq ι] {κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℂ V]
    {p r} {A : ℤ → Submodule ℂ V} (L : V →ₗ[ℂ] EuclideanSpace ℂ κ)

/-- Read a frame in Hilbert coordinates. No injectivity or isometry of `L` is needed:
the determinants on the right are formed from the measured columns themselves. -/
theorem inner_map_normalizedVector (b d : Frame p r A) :
    tensorHilbertInner
      (PiTensorProduct.map (fun _ : Factors N p r ↦ L) (normalizedVector N b))
      (PiTensorProduct.map (fun _ : Factors N p r ↦ L) (normalizedVector N d)) =
      (∏ i, (Matrix.of fun j k ↦ inner ℂ (L (b i j).val) (L (d i k).val)).det ^ p i) ^ N := by
  simp only [normalizedVector, map_normalizedMultiAlt, inner_normalizedMultiAlt, Function.comp_apply]
  rw [← prod_copies]

theorem norm_sq_map_normalizedVector (b : Frame p r A) :
    tensorHilbertNorm (PiTensorProduct.map (fun _ : Factors N p r ↦ L) (normalizedVector N b)) ^ 2 =
      (∏ i, (Matrix.gram ℂ (fun j ↦ L (b i j).val)).det.re ^ p i) ^ N := by
  simp only [normalizedVector, map_normalizedMultiAlt, norm_sq_normalizedMultiAlt, Function.comp_def]
  rw [← prod_copies]

end Readout
end GriffithsPower
end Positive.Active.Deng
end
