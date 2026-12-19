import DengWeightHiggs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Deng (6.4): change of logarithmic coframe at a stalk

Rows of a matrix over the analytic local ring act on the punctured coefficients.
We derive holomorphicity and the varying-metric estimates for the new coefficients
from the old ones. Only the coordinate relation is required on the punctured germ.
For two coframes the matrix takes old coordinates to new coordinates; its columns
are the old covectors written in the new coframe.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι κ : Type*} [DecidableEq ι]
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {A B : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- Changing an operator away from the punctured germ does not change its estimates
at nearby centres or the holomorphicity of its entries near the puncture. -/
theorem HiggsNear.congr (hA : HiggsNear m n y A) (he : A =ᶠ[punctOn D y U] B) :
    HiggsNear m n y B := by
  have he' : ∀ᶠ z in 𝓝 y, A =ᶠ[punctOn D z U] B := by
    simp only [Filter.EventuallyEq, punctOn, punct, comap_comap, away, eventually_comap] at he ⊢
    exact eventually_nhds_nhdsWithin.mpr he
  constructor
  · have ht := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hA.hol, ht.eventually he'] with p hp hp' i k
    have hq : Tendsto (fun q : OffOn D U ↦ q) (𝓝 p) (punctOn D p.val.val U) := by
      refine tendsto_comap_iff.mpr (tendsto_comap_iff.mpr ?_)
      exact tendsto_nhdsWithin_iff.mpr ⟨(hol_val_val p).continuousAt,
        Eventually.of_forall fun q ↦ q.val.property⟩
    apply (hp i k).congr
    filter_upwards [hq.eventually hp'] with q h
    exact congrArg (fun L ↦ L (Pi.single i 1) k) h
  filter_upwards [hA.growth, he'] with z hz hz' a ε hε
  obtain ⟨C, hC, hb⟩ := hz a ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hb, hz'] with p hp heq
  rwa [← heq]

/-- The two uniform bounds can be added with the same exponent. -/
theorem HiggsNear.add (hA : HiggsNear m n y A) (hB : HiggsNear m n y B) :
    HiggsNear m n y (fun p ↦ A p + B p) := by
  constructor
  · filter_upwards [hA.hol, hB.hol] with p ha hb i k using (ha i k).add (hb i k)
  filter_upwards [hA.growth, hB.growth] with z ha hb a ε hε
  obtain ⟨C, hC, hc⟩ := ha a ε hε
  obtain ⟨K, hK, hk⟩ := hb a ε hε
  refine ⟨C + K, add_pos hC hK, ?_⟩
  filter_upwards [hc, hk] with p hp hq v
  rw [LinearMap.add_apply, map_add, add_mul, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hp v) (hq v))

/-- The multiplier is an actual holomorphic germ, bounded separately at each nearby
centre. The bound need not be uniform in the centre, but is uniform in the vector. -/
theorem HiggsNear.smul (hA : HiggsNear m n y A) (c : HolOs y) :
    HiggsNear m n y (fun p ↦ c.rep p.val.val • A p) := by
  constructor
  · have ht := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hA.hol, ht.eventually c.holAt_rep.eventually] with p hp hc i k
    exact (hc.comp (hol_val_val p)).mul (hp i k)
  filter_upwards [hA.growth, c.holAt_rep.eventually] with z hz hc a ε hε
  obtain ⟨C, hC, hb⟩ := hz a ε hε
  have ht := (punct_nhds D z).comp (punctOn_val D z U)
  have hu := (hc.continuousAt.tendsto.comp ht).norm.eventually_lt_const (lt_add_one _)
  refine ⟨(‖c.rep z‖ + 1) * C, by positivity, ?_⟩
  filter_upwards [hb, hu] with p hp h v
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc (‖c.rep z‖ + 1),
    mul_assoc (‖c.rep z‖ + 1)]
  exact mul_le_mul h.le (hp v) (norm_nonneg _) (by positivity)

variable {I J : Type*} [Fintype I]
  {F : I → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {G : J → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- A row of coefficients, evaluated via representatives on the punctured open. -/
def higgsCombination (c : I → HolOs y) (F : I → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (p : OffOn D U) : (ι → ℂ) →ₗ[ℂ] (κ → ℂ) := ∑ i, (c i).rep p.val.val • F i p

/-- Finite holomorphic combinations preserve `HiggsNear`, including the empty sum. -/
theorem HiggsNear.combination (hF : ∀ i, HiggsNear m n y (F i)) (c : I → HolOs y) :
    HiggsNear m n y (higgsCombination c F) := by
  classical
  unfold higgsCombination
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨Eventually.of_forall fun _ _ _ ↦ regAt_const, ?_⟩
    filter_upwards with z a ε _
    refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards with p v
    rw [LinearMap.zero_apply, map_zero, norm_zero, one_mul]
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hF i).smul (c i)).add ih

/-- A rectangular matrix suffices. No `HiggsNear` data for `G` are needed. -/
theorem HiggsNear.of_change (M : Matrix J I (HolOs y)) (hF : ∀ i, HiggsNear m n y (F i))
    (he : ∀ j, G j =ᶠ[punctOn D y U] higgsCombination (M j) F) :
    ∀ j, HiggsNear m n y (G j) :=
  fun j ↦ (HiggsNear.combination hF (M j)).congr (he j).symm

variable [Fintype ι]

/-- The induced action is linear in the operator with scalars in the full local ring. -/
theorem weightHiggs_combination (hD : IsClosed D) (hF : ∀ i, HiggsNear m n y (F i))
    (c : I → HolOs y) :
    weightHiggs hD (HiggsNear.combination hF c) = ∑ i, c i • weightHiggs hD (hF i) := by
  apply LinearMap.ext
  rintro ⟨_, s, hs, rfl⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  apply Subtype.ext
  rw [weightHiggs_rep hD _ hs]
  refine Eq.trans ?_ (weightMap_apply (fun i ↦ (hF i).apply hD hs) c).symm
  apply Germ.coe_eq.mpr
  filter_upwards with p
  simp only [higgsCombination, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Row formula for actual representatives of the new coefficients. -/
theorem weightHiggs_change (hD : IsClosed D) (M : Matrix J I (HolOs y))
    (hF : ∀ i, HiggsNear m n y (F i))
    (he : ∀ j, G j =ᶠ[punctOn D y U] higgsCombination (M j) F) (j : J) :
    weightHiggs hD (HiggsNear.of_change M hF he j) = ∑ i, M j i • weightHiggs hD (hF i) := by
  exact (weightHiggs_congr hD _ (HiggsNear.combination hF (M j)) (he j)).trans
    (weightHiggs_combination hD hF (M j))

variable [DecidableEq I] [Fintype J] [DecidableEq J]

/-- On the right free factor of a tensor product, matrix multiplication acts by
rows on the module-valued coordinates. -/
theorem piScalarRight_lTensor_mulVecLin {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    (M : Matrix J I R) (x : N ⊗[R] (I → R)) (j : J) :
    TensorProduct.piScalarRight R R N J (M.mulVecLin.lTensor N x) j =
      ∑ i, M j i • TensorProduct.piScalarRight R R N I x i := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Finset.sum_smul, mul_smul]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]

/-- With coordinates `G = M F` on the punctured germ, the tensorial action changes
by `id ⊗ M` on the stalk, even for a non-invertible matrix. -/
theorem weightHiggsTensor_change (hD : IsClosed D) (M : Matrix J I (HolOs y))
    (hF : ∀ i, HiggsNear m n y (F i))
    (he : ∀ j, G j =ᶠ[punctOn D y U] higgsCombination (M j) F) :
    weightHiggsTensor hD (HiggsNear.of_change M hF he) =
      (M.mulVecLin.lTensor (weightStalk n y)).comp (weightHiggsTensor hD hF) := by
  apply LinearMap.ext
  intro g
  apply (TensorProduct.piScalarRight (HolOs y) (HolOs y) (weightStalk n y) J).injective
  funext j
  rw [weightHiggsTensor_component, weightHiggs_change hD M hF he j, LinearMap.comp_apply,
    piScalarRight_lTensor_mulVecLin]
  simp only [weightHiggsTensor_component, LinearMap.sum_apply, LinearMap.smul_apply]

section Coframes
variable {Ω : Type*} [AddCommGroup Ω] [Module (HolOs y) Ω]

/-- Transition from `eI` coordinates to `eJ` coordinates in the same log cotangent module. -/
def higgsCoframeMatrix (eI : (I → HolOs y) ≃ₗ[HolOs y] Ω)
    (eJ : (J → HolOs y) ≃ₗ[HolOs y] Ω) : Matrix J I (HolOs y) :=
  LinearMap.toMatrix' (eJ.symm.toLinearMap.comp eI.toLinearMap)

omit [Fintype J] [DecidableEq J] in
theorem higgsCoframeMatrix_spec (eI : (I → HolOs y) ≃ₗ[HolOs y] Ω)
    (eJ : (J → HolOs y) ≃ₗ[HolOs y] Ω) :
    eJ.toLinearMap.comp (higgsCoframeMatrix eI eJ).mulVecLin = eI.toLinearMap := by
  apply LinearMap.ext
  intro v
  simp [higgsCoframeMatrix]

/-- The two coordinate expressions give the same map into the tensor product with `Ω`.
No bound on any new coefficient, nor an inverse coordinate relation, is assumed. -/
theorem weightHiggsTensor_coframe (hD : IsClosed D)
    (eI : (I → HolOs y) ≃ₗ[HolOs y] Ω) (eJ : (J → HolOs y) ≃ₗ[HolOs y] Ω)
    (hF : ∀ i, HiggsNear m n y (F i))
    (he : ∀ j, G j =ᶠ[punctOn D y U] higgsCombination (higgsCoframeMatrix eI eJ j) F) :
    (eJ.toLinearMap.lTensor (weightStalk n y)).comp
        (weightHiggsTensor hD (HiggsNear.of_change (higgsCoframeMatrix eI eJ) hF he)) =
      (eI.toLinearMap.lTensor (weightStalk n y)).comp (weightHiggsTensor hD hF) := by
  rw [weightHiggsTensor_change hD (higgsCoframeMatrix eI eJ) hF he, ← LinearMap.comp_assoc,
    ← LinearMap.lTensor_comp, higgsCoframeMatrix_spec]
end Coframes

#print axioms HiggsNear.of_change
#print axioms weightHiggs_change
#print axioms weightHiggsTensor_change
#print axioms weightHiggsTensor_coframe
end Positive.Active.Deng
end
