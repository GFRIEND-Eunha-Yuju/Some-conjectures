import DengWeightStalk
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-! # The product metric in Deng (3.8)

For a finite family of factors (e.g. the summands in one ordered Hodge type),
use multi-indices for tensor coordinates. The metric in each factor is measured
by a point-dependent linear map into a finite Hilbert space. We compute the
Kronecker map and its norm on pure tensors, then pass to zero-weight germs.
No extension of these metric maps across the boundary is required. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] {κ : ι → Type*} {η : ι → Type*}

/-- Coordinates of a pure tensor. The factors can have different ranks. -/
def tensorCoords (v : ∀ i, κ i → ℂ) (k : ∀ i, κ i) : ℂ := ∏ i, v i (k i)

section Metric
variable [DecidableEq ι] [∀ i, Fintype (η i)]

/-- The same construction in the orthonormal coordinates of the metric fibres. -/
def hilbertPure (v : ∀ i, EuclideanSpace ℂ (η i)) : EuclideanSpace ℂ (∀ i, η i) :=
  WithLp.toLp 2 (tensorCoords (κ := η) fun i => (v i).ofLp)

theorem inner_hilbertPure (v w : ∀ i, EuclideanSpace ℂ (η i)) :
    inner ℂ (hilbertPure v) (hilbertPure w) = ∏ i, inner ℂ (v i) (w i) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, hilbertPure,
    tensorCoords, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i j => (w i) j * (starRingEnd ℂ) ((v i) j))).symm

theorem norm_hilbertPure (v : ∀ i, EuclideanSpace ℂ (η i)) :
    ‖hilbertPure v‖ = ∏ i, ‖v i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp
  simp only [← Finset.prod_pow, EuclideanSpace.norm_sq_eq, hilbertPure,
    tensorCoords, norm_prod]
  exact (Fintype.prod_sum (fun i j => ‖(v i) j‖ ^ 2)).symm

variable [∀ i, Fintype (κ i)]

/-- The linear Kronecker map on *all* tensor coordinates, with columns given by
products of the columns of the individual metric maps. -/
def tensorMetric (m : ∀ i, (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i)) :
    ((∀ i, κ i) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (∀ i, η i) where
  toFun x := WithLp.toLp 2 fun b => ∑ k : ∀ i, κ i,
    x k * ∏ i, m i (Pi.basisFun ℂ (κ i) (k i)) (b i)
  map_add' x y := by
    apply PiLp.ext; intro b
    simp only [PiLp.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply PiLp.ext; intro b
    simp only [RingHom.id_apply, PiLp.smul_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem metric_row {A B : Type*} [Fintype A] [Fintype B]
    (L : (A → ℂ) →ₗ[ℂ] EuclideanSpace ℂ B) (v : A → ℂ) (b : B) :
    L v b = ∑ j, v j * L (Pi.basisFun ℂ A j) b := by
  let e := (PiLp.proj (𝕜 := ℂ) 2 (fun _ : B => ℂ) b).toLinearMap.comp L
  have h := congrArg e ((Pi.basisFun ℂ A).sum_repr v).symm
  simp only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul] at h
  exact h

theorem tensorMetric_pure (m : ∀ i, (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i))
    (v : ∀ i, κ i → ℂ) :
    tensorMetric m (tensorCoords v) = hilbertPure (fun i => m i (v i)) := by
  apply PiLp.ext; intro b
  change (∑ k : ∀ i, κ i, (∏ i, v i (k i)) *
    ∏ i, m i (Pi.basisFun ℂ (κ i) (k i)) (b i)) = ∏ i, m i (v i) (b i)
  conv_rhs => arg 2; ext i; rw [metric_row]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

/-- The exact pointwise estimate, not an operator bound assumed of the tensor. -/
theorem norm_tensorMetric_pure (m : ∀ i, (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i))
    (v : ∀ i, κ i → ℂ) : ‖tensorMetric m (tensorCoords v)‖ = ∏ i, ‖m i (v i)‖ := by
  rw [tensorMetric_pure, norm_hilbertPure]

end Metric

/-- Finite products at the same equation. The local upper bound on the radius
is used only for the empty product, which is the constant section `1`. -/
theorem Slow.fintype_prod {X : Type*} {l : Filter X} {r : X → ℝ} {f : ι → X → ℝ}
    (hr : ∀ᶠ x in l, 0 < r x) {B : ℝ} (hB : 0 < B) (hb : ∀ᶠ x in l, r x ≤ B)
    (hn : ∀ i x, 0 ≤ f i x) (hf : ∀ i, Slow l r (f i)) :
    Slow l r (fun x => ∏ i, f i x) := by
  classical
  suffices ∀ t : Finset ι, Slow l r (fun x => ∏ i ∈ t, f i x) from this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨B ^ ε, Real.rpow_pos_of_pos hB _, ?_⟩
    filter_upwards [hr, hb] with x hx hxb
    rw [Finset.prod_empty, Real.rpow_neg hx.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hx _), one_mul]
    exact Real.rpow_le_rpow hx.le hxb hε.le
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih hr (Eventually.of_forall (hn i))
      (Eventually.of_forall fun x => Finset.prod_nonneg fun j _ => hn j x)

/-- The pointwise tensor of representatives, before taking any germs. -/
def tensorSection {X : Type*} (s : ∀ i, X → κ i → ℂ) (p : X) : (∀ i, κ i) → ℂ :=
  tensorCoords (fun i => s i p)

variable [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, Fintype (η i)]

/-- Point-dependent product metric, in the form expected by `WeightNear`. -/
def tensorMetricField {X : Type*}
    (m : ∀ i, X → (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i)) (p : X) :
    ((∀ i, κ i) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (∀ i, η i) :=
  tensorMetric (fun i => m i p)

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {m : ∀ i, OffOn D U → (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i)}
  {s : ∀ i, OffOn D U → κ i → ℂ}

/-- At a fixed centre and local equation the metric estimate follows from
the factor estimates alone, including at crossings of boundary components. -/
theorem Slow.tensor_pure (hD : IsClosed D) (a : Equation D y)
    (hs : ∀ i, Slow (punctOn D y U) (fun p => a.radius p.val.val)
      (fun p => ‖m i p (s i p)‖)) :
    Slow (punctOn D y U) (fun p => a.radius p.val.val)
      (fun p => ‖tensorMetricField m p (tensorSection s p)‖) := by
  have ht := punctOn_val D y U
  have ha : ContinuousAt a.radius y := a.holAt_evalFn.continuousAt.norm
  have hu := ha.tendsto.eventually_lt_const (lt_add_one _)
  simp only [tensorMetricField, tensorSection, norm_tensorMetric_pure]
  exact Slow.fintype_prod (f := fun i p => ‖m i p (s i p)‖)
    (ht.eventually ((punct_val D y).eventually (a.pos hD)))
    (B := a.radius y + 1) (add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos)
    (ht.eventually ((punct_nhds D y).eventually (hu.mono fun _ h => h.le)))
    (fun _ _ => norm_nonneg _) hs

/-- Closure of zero-weight sections over the whole punctured open. -/
theorem ZeroWeight.tensor (hD : IsClosed D) (hs : ∀ i, ZeroWeight (m i) (s i)) :
    ZeroWeight (tensorMetricField m) (tensorSection s) where
  hol k p := RegAt.prod (f := fun i q => s i q (k i)) (fun i _ => (hs i).hol (k i) p)
  slow z hz a := Slow.tensor_pure hD a (fun i => (hs i).slow z hz a)

/-- One common representative works near `y`, with the growth estimate at
**every nearby centre** and for every local equation there. -/
theorem WeightNear.tensor (hD : IsClosed D) (hs : ∀ i, WeightNear (m i) y (s i)) :
    WeightNear (tensorMetricField m) y (tensorSection s) := by
  constructor
  · have hh := eventually_all.mpr (fun i => (hs i).1)
    filter_upwards [hh] with p hp k
    exact RegAt.prod (f := fun i q => s i q (k i)) (fun i _ => hp i (k i))
  · have hg := eventually_all.mpr (fun i => (hs i).2)
    filter_upwards [hg] with z hz a
    exact Slow.tensor_pure hD a (fun i => hz i a)

theorem WeightNear.tensor_mem (hD : IsClosed D) (hs : ∀ i, WeightNear (m i) y (s i)) :
    (↑(tensorSection s) : Germ (punctOn D y U) ((∀ i, κ i) → ℂ)) ∈
      weightStalk (tensorMetricField m) y :=
  ⟨_, WeightNear.tensor hD hs, rfl⟩

section Germs
omit [∀ i, Fintype (κ i)]

/-- Pull back the coordinates of factor `i` along the projection of multi-indices. -/
private def tensorSlot (D : Set Y.X) (y : Y.ratPt) (U : Set Y.ratPt)
    (κ : ι → Type*) (i : ι) :
    Germ (punctOn D y U) (κ i → ℂ) →ₗ[HolOs y] Germ (punctOn D y U) ((∀ j, κ j) → ℂ) where
  toFun := Germ.map (fun v k => v (k i))
  map_add' g h := by
    refine Germ.inductionOn₂ g h ?_
    intro u v; rfl
  map_smul' c g := by
    refine Germ.inductionOn g ?_
    intro u; rfl

private theorem punctured_smul_mul {A : Type*} (c : HolOs y)
    (g h : Germ (punctOn D y U) (A → ℂ)) : (c • g) * h = c • (g * h) := by
  refine Germ.inductionOn₂ g h ?_
  intro u v
  change (↑(fun p k => (c.rep p.val.val * u p k) * v p k) : Germ (punctOn D y U) (A → ℂ)) =
    ↑(fun p k => c.rep p.val.val * (u p k * v p k))
  simp only [mul_assoc]

private theorem tensorSlot_update (g : ∀ i, Germ (punctOn D y U) (κ i → ℂ)) (i : ι)
    (x : Germ (punctOn D y U) (κ i → ℂ)) :
    (∏ j, tensorSlot D y U κ j (Function.update g i x j)) =
      tensorSlot D y U κ i x * ∏ j ∈ Finset.univ \ {i}, tensorSlot D y U κ j (g j) := by
  let f := fun j => ⇑(tensorSlot D y U κ j)
  refine (Finset.prod_congr rfl fun j _ => Function.apply_update f g i x j).trans ?_
  exact Finset.prod_update_of_mem (Finset.mem_univ i) _ _

/-- Tensoring punctured germs is multilinear over the *analytic local ring*,
acting by `punctureHom`. No choice of representatives enters this map. -/
def puncturedTensor (D : Set Y.X) (y : Y.ratPt) (U : Set Y.ratPt) (κ : ι → Type*) :
    MultilinearMap (HolOs y) (fun i => Germ (punctOn D y U) (κ i → ℂ))
      (Germ (punctOn D y U) ((∀ i, κ i) → ℂ)) := by
  refine MultilinearMap.mk' (fun g => ∏ i, tensorSlot D y U κ i (g i)) ?_ ?_
  · intro g i x z
    rw [tensorSlot_update, tensorSlot_update, tensorSlot_update, map_add, add_mul]
  · intro g i c x
    rw [tensorSlot_update, tensorSlot_update, map_smul, punctured_smul_mul]

theorem puncturedTensor_coe (y : Y.ratPt) (s : ∀ i, OffOn D U → κ i → ℂ) :
    puncturedTensor D y U κ (fun i => ↑(s i)) = ↑(tensorSection s) := by
  refine (Germ.coe_prod (punctOn D y U) ((∀ i, κ i) → ℂ)
    (fun i p k => s i p (k i)) Finset.univ).symm.trans ?_
  apply Germ.coe_eq.mpr
  filter_upwards with p
  funext k
  simp only [Finset.prod_apply, tensorSection, tensorCoords]

end Germs

theorem puncturedTensor_mem (hD : IsClosed D) (g : ∀ i, weightStalk (m i) y) :
    puncturedTensor D y U κ (fun i => (g i).val) ∈ weightStalk (tensorMetricField m) y := by
  have h : ∀ i, ∃ t, WeightNear (m i) y t ∧ (↑t : Germ (punctOn D y U) (κ i → ℂ)) =
      (g i).val := fun i => (g i).property
  choose t ht he using h
  rw [← funext he, puncturedTensor_coe]
  exact WeightNear.tensor_mem hD ht

/-- Restrict each slot and the target to the corresponding zero-weight stalks. -/
def weightStalkTensorMultilinear (hD : IsClosed D) (y : Y.ratPt)
    (m : ∀ i, OffOn D U → (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i)) :
    MultilinearMap (HolOs y) (fun i => ↥(weightStalk (m i) y))
      (weightStalk (tensorMetricField m) y) :=
  ((puncturedTensor D y U κ).compLinearMap (fun i => (weightStalk (m i) y).subtype)).codRestrict
    (weightStalk (tensorMetricField m) y) (puncturedTensor_mem hD)

/-- The induced linear map **from** the tensor product of the zero-weight
stalks. No surjectivity onto the zero-weight extension of the tensor is asserted. -/
def weightStalkTensor (hD : IsClosed D) (y : Y.ratPt)
    (m : ∀ i, OffOn D U → (κ i → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (η i)) :
    PiTensorProduct (HolOs y) (fun i => ↥(weightStalk (m i) y)) →ₗ[HolOs y]
      weightStalk (tensorMetricField m) y :=
  PiTensorProduct.lift (weightStalkTensorMultilinear hD y m)

theorem weightStalkTensor_tprod (hD : IsClosed D) (g : ∀ i, weightStalk (m i) y) :
    (weightStalkTensor hD y m (PiTensorProduct.tprod (HolOs y) g)).val =
      puncturedTensor D y U κ (fun i => (g i).val) := by
  rw [weightStalkTensor, PiTensorProduct.lift.tprod]
  rfl

/-- Computation on any choice of zero-weight representatives. -/
theorem weightStalkTensor_representatives (hD : IsClosed D) (hs : ∀ i, WeightNear (m i) y (s i)) :
    weightStalkTensor hD y m (PiTensorProduct.tprod (HolOs y)
      (fun i => (⟨↑(s i), s i, hs i, rfl⟩ : weightStalk (m i) y))) =
      ⟨↑(tensorSection s), WeightNear.tensor_mem hD hs⟩ := by
  apply Subtype.ext
  rw [weightStalkTensor_tprod]
  exact puncturedTensor_coe y s

#print axioms inner_hilbertPure
#print axioms norm_tensorMetric_pure
#print axioms Slow.tensor_pure
#print axioms ZeroWeight.tensor
#print axioms WeightNear.tensor
#print axioms WeightNear.tensor_mem
#print axioms weightStalkTensorMultilinear
#print axioms weightStalkTensor
#print axioms weightStalkTensor_representatives
end Positive.Active.Deng
end
