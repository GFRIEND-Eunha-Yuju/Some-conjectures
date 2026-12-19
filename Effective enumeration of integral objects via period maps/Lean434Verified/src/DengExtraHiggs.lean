import DengExtraBoundary
import DengWeightHiggsChange

/-! # Deng (6.4): compatibility with extra boundary components

Restrict the coefficient operators from the complement of `D` to that of `E`.
Divisibility of equations suffices for the same exponent and the same uniformity
in the vector. First keep the free differential factor fixed. Then allow a matrix
on this factor, for instance the matrix of the inclusion of logarithmic forms.
We do not assume that this matrix is invertible or that the new operators obey
any independent analytic estimates.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}

/-- A one-sided comparison suffices for negative powers, even where the quotient
of the equations vanishes. The constant is independent of the metric fibres. -/
theorem Equation.extra_neg_rpow (a : Equation D y) (b : Equation E y) (i : D ⊆ E)
    (hE : IsClosed E) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in away E y, a.radius p ^ (-ε) ≤ K * b.radius p ^ (-ε) := by
  obtain ⟨C, hC, hb⟩ := a.extra_bound b i
  have hi := inv_pos.mpr hC
  refine ⟨(C⁻¹) ^ (-ε), Real.rpow_pos_of_pos hi _, ?_⟩
  filter_upwards [b.pos hE, hb.filter_mono nhdsWithin_le_nhds] with p hp h
  rw [← Real.mul_rpow hi.le hp.le]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos hi hp) ((inv_mul_le_iff₀ hC).mpr h)
    (neg_nonpos.mpr hε)

variable {ι κ : Type*} [DecidableEq ι]
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- Enlarging the boundary preserves the entrywise holomorphicity and the
operator bound. Only the smaller boundary needs local equations. -/
theorem HiggsNear.extra (hA : HiggsNear m n y A) (i : D ⊆ E) (hE : IsClosed E)
    (hc : (boundaryIdeal D).IsCartier) :
    HiggsNear (V := fun p ↦ V (OffOn.forget i p)) (W := fun p ↦ W (OffOn.forget i p))
      (extraMetric i m) (extraMetric i n) y (A ∘ OffOn.forget i) := by
  constructor
  · filter_upwards [(punctOn_forget i y U).eventually hA.hol] with p hp j k
    exact (hp j k).comp (OffOn.hol_forget i p)
  filter_upwards [hA.growth] with z hz b ε hε
  obtain ⟨a⟩ := equation_exists hc z
  obtain ⟨C, hC, hb⟩ := hz a ε hε
  obtain ⟨K, hK, hk⟩ := a.extra_neg_rpow b i hE hε.le
  refine ⟨C * K, mul_pos hC hK, ?_⟩
  have ht := (punct_val E z).comp (punctOn_val E z U)
  filter_upwards [(punctOn_forget i z U).eventually hb, ht.eventually hk] with p hp h v
  rw [mul_assoc C K]
  exact (hp v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC.le)
    (norm_nonneg _))

variable [Fintype ι]

/-- Restricting before or after applying a coefficient gives the same germ. -/
theorem weightHiggs_extra (hA : HiggsNear m n y A) (i : D ⊆ E) (hD : IsClosed D)
    (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier) (g : weightStalk m y) :
    weightHiggs hE (hA.extra i hE hc) (weightExtra m y i hE hc g) =
      weightExtra n y i hE hc (weightHiggs hD hA g) := by
  obtain ⟨_, s, hs, rfl⟩ := g
  rfl

theorem weightHiggs_extra_square (hA : HiggsNear m n y A) (i : D ⊆ E) (hD : IsClosed D)
    (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier) :
    (weightHiggs hE (hA.extra i hE hc)).comp (weightExtra m y i hE hc) =
      (weightExtra n y i hE hc).comp (weightHiggs hD hA) :=
  LinearMap.ext (weightHiggs_extra hA i hD hE hc)

variable {I J : Type*} [Fintype I] [DecidableEq I]
  {F : I → OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}
  {G : J → OffOn E U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- Applying a map to the first tensor factor acts componentwise in the second. -/
theorem piScalarRight_rTensor_apply {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] Q) (x : P ⊗[R] (I → R)) (j : I) :
    TensorProduct.piScalarRight R R Q I (f.rTensor (I → R) x) j =
      f (TensorProduct.piScalarRight R R P I x j) := by
  induction x using TensorProduct.inductionOn with
  | tmul u v =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, map_smul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- The tensor square with the log coordinates held fixed: `weightExtra ⊗ id`. -/
theorem weightHiggsTensor_extra (hF : ∀ j, HiggsNear m n y (F j)) (i : D ⊆ E)
    (hD : IsClosed D) (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier) :
    (weightHiggsTensor hE (fun j ↦ (hF j).extra i hE hc)).comp (weightExtra m y i hE hc) =
      ((weightExtra n y i hE hc).rTensor (I → HolOs y)).comp (weightHiggsTensor hD hF) := by
  apply LinearMap.ext
  intro g
  apply (TensorProduct.piScalarRight (HolOs y) (HolOs y) _ I).injective
  funext j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, weightHiggsTensor_component,
    piScalarRight_rTensor_apply, weightHiggsTensor_component]
  exact weightHiggs_extra (hF j) i hD hE hc g

omit [DecidableEq I] in
/-- A row in the new log coordinates need only agree as a punctured germ with the
specified linear combination of restricted coefficients. -/
theorem weightHiggs_extra_change (hF : ∀ k, HiggsNear m n y (F k)) (i : D ⊆ E)
    (hD : IsClosed D) (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier)
    (M : Matrix J I (HolOs y))
    (he : ∀ j, G j =ᶠ[punctOn E y U] higgsCombination (M j) (fun k ↦ F k ∘ OffOn.forget i))
    (j : J) :
    (weightHiggs hE (HiggsNear.of_change M (fun k ↦ (hF k).extra i hE hc) he j)).comp
        (weightExtra m y i hE hc) =
      (weightExtra n y i hE hc).comp (∑ k, M j k • weightHiggs hD (hF k)) := by
  rw [weightHiggs_change hE M (fun k ↦ (hF k).extra i hE hc) he j]
  apply LinearMap.ext
  intro g
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun k _ ↦ congrArg (M j k • ·) (weightHiggs_extra (hF k) i hD hE hc g)

variable [Fintype J] [DecidableEq J]

/-- Simultaneous change of boundary and differential factor. The only relation on
`G` is the punctured coordinate identity, not an estimate or an extension. -/
theorem weightHiggsTensor_extra_change (hF : ∀ k, HiggsNear m n y (F k)) (i : D ⊆ E)
    (hD : IsClosed D) (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier)
    (M : Matrix J I (HolOs y))
    (he : ∀ j, G j =ᶠ[punctOn E y U] higgsCombination (M j) (fun k ↦ F k ∘ OffOn.forget i)) :
    (weightHiggsTensor hE (HiggsNear.of_change M (fun k ↦ (hF k).extra i hE hc) he)).comp
        (weightExtra m y i hE hc) =
      (TensorProduct.map (weightExtra n y i hE hc) M.mulVecLin).comp (weightHiggsTensor hD hF) := by
  rw [weightHiggsTensor_change hE M (fun k ↦ (hF k).extra i hE hc) he,
    LinearMap.comp_assoc, weightHiggsTensor_extra hF i hD hE hc,
    ← LinearMap.comp_assoc, LinearMap.lTensor_comp_rTensor]

section LogFactors
variable {ΩD ΩE : Type*} [AddCommGroup ΩD] [Module (HolOs y) ΩD]
  [AddCommGroup ΩE] [Module (HolOs y) ΩE]

/-- Matrix of the supplied map of differential factors in the two log coframes.
Unlike a change of coframe for a fixed divisor, this need not be an isomorphism. -/
def extraHiggsMatrix (eD : (I → HolOs y) ≃ₗ[HolOs y] ΩD)
    (eE : (J → HolOs y) ≃ₗ[HolOs y] ΩE) (L : ΩD →ₗ[HolOs y] ΩE) : Matrix J I (HolOs y) :=
  LinearMap.toMatrix' (eE.symm.toLinearMap.comp (L.comp eD.toLinearMap))

/-- In the differential modules themselves, the comparison on the target is
`weightExtra ⊗ L`. The geometric log inclusion and its coordinate relation on the
complement are inputs, not a presumed commutative square on the extended stalks. -/
theorem weightHiggsTensor_extra_log (hF : ∀ k, HiggsNear m n y (F k)) (i : D ⊆ E)
    (hD : IsClosed D) (hE : IsClosed E) (hc : (boundaryIdeal D).IsCartier)
    (eD : (I → HolOs y) ≃ₗ[HolOs y] ΩD) (eE : (J → HolOs y) ≃ₗ[HolOs y] ΩE)
    (L : ΩD →ₗ[HolOs y] ΩE)
    (he : ∀ j, G j =ᶠ[punctOn E y U]
      higgsCombination (extraHiggsMatrix eD eE L j) (fun k ↦ F k ∘ OffOn.forget i)) :
    (eE.toLinearMap.lTensor _).comp
        ((weightHiggsTensor hE (HiggsNear.of_change (extraHiggsMatrix eD eE L)
          (fun k ↦ (hF k).extra i hE hc) he)).comp (weightExtra m y i hE hc)) =
      (TensorProduct.map (weightExtra n y i hE hc) L).comp
        ((eD.toLinearMap.lTensor _).comp (weightHiggsTensor hD hF)) := by
  have hM : eE.toLinearMap.comp (extraHiggsMatrix eD eE L).mulVecLin = L.comp eD.toLinearMap := by
    apply LinearMap.ext
    intro v
    simp [extraHiggsMatrix]
  rw [weightHiggsTensor_extra_change hF i hD hE hc (extraHiggsMatrix eD eE L) he]
  simp only [← LinearMap.comp_assoc, LinearMap.lTensor_comp_map, LinearMap.map_comp_lTensor, hM]
end LogFactors

#print axioms HiggsNear.extra
#print axioms weightHiggs_extra_square
#print axioms weightHiggsTensor_extra
#print axioms weightHiggs_extra_change
#print axioms weightHiggsTensor_extra_change
#print axioms weightHiggsTensor_extra_log
end Positive.Active.Deng
end
