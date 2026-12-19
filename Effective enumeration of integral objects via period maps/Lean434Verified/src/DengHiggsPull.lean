import DengWeightTensor
import DengWeightHiggs

/-! # Compatibility of the analytic pullback inclusion with Higgs coefficients

We work before applying the logarithmic differential of the map of pairs.
The coefficient bound is transported through the actual reduced inverse image,
including at ramification points. No operator estimate is assumed upstairs.
The resulting commuting square uses base change over the analytic local rings.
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

section Algebra
variable {R S M N P Q : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]

theorem scalarExtension_intertwine (f : M →ₛₗ[algebraMap R S] P) (g : N →ₛₗ[algebraMap R S] Q)
    (A : M →ₗ[R] N) (B : P →ₗ[S] Q) (h : ∀ x, B (f x) = g (A x)) :
    B.comp (scalarExtension f) = (scalarExtension g).comp (A.baseChange S) := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      scalarExtension_tmul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
end Algebra

private theorem coefficient_bound {ε r t C B : ℝ} {N : ℕ}
    (hε : 0 < ε) (hr : 0 < r) (hC : 0 < C) (hB : 0 < B) (hN : 0 < N)
    (ht : r ^ N ≤ B * t) :
    C * t ^ (-(ε / N)) ≤ C * (B⁻¹) ^ (-(ε / N)) * r ^ (-ε) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hB) (pow_pos hr N))
    ((inv_mul_le_iff₀ hB).mpr ht) (neg_nonpos.mpr (div_pos hε hn).le)
  refine (mul_le_mul_of_nonneg_left h hC.le).trans_eq ?_
  rw [Real.mul_rpow (inv_pos.mpr hB).le (pow_pos hr N).le, ← Real.rpow_natCast,
    ← Real.rpow_mul hr.le, show (N : ℝ) * -(ε / N) = -ε by field_simp, mul_assoc]

variable {Y Z : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {T : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt} {ι κ : Type*} [DecidableEq ι]
  {V W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p}
  {A : OffOn D U → (ι → ℂ) →ₗ[ℂ] (κ → ℂ)}

/-- The exponent is divided by a single positive power furnished by the
radical comparison. In particular, the constant is still independent of v. -/
theorem HiggsNear.pullback (hA : HiggsNear m n (μ.pt z) A) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) (h : Set.MapsTo μ.pt T U) :
    HiggsNear (V := fun p => V (restrictMapOn μ D h p))
      (W := fun p => W (restrictMapOn μ D h p)) (pullMetric h m) (pullMetric h n) z
      (A ∘ restrictMapOn μ D h) := by
  constructor
  · filter_upwards [(punctOn_map μ D z h).eventually hA.hol] with p hp i k
    exact (hp i k).comp (hol_down h p)
  obtain ⟨N,hN,hp⟩ := reduced_power μ hD
  filter_upwards [(μ.regAt_pt (k := .hol) z).continuousAt.tendsto.eventually hA.growth]
    with x hx b ε hε
  obtain ⟨a⟩ := equation_exists hc (μ.pt x)
  obtain ⟨B,hB,hbound⟩ := a.local_bound b hp
  obtain ⟨C,hC,hbound'⟩ := hx a (ε / N) (div_pos hε (by exact_mod_cast hN))
  refine ⟨C * (B⁻¹) ^ (-(ε / N)), mul_pos hC (Real.rpow_pos_of_pos (inv_pos.mpr hB) _), ?_⟩
  have ht := punctOn_val (μ.hom ⁻¹' D) x T
  filter_upwards [(punctOn_map μ D x h).eventually hbound',
    ht.eventually ((punct_val _ _).eventually (b.pos (hD.preimage μ.hom.continuous))),
    ht.eventually ((punct_nhds _ _).eventually hbound)] with p h1 h2 h3 v
  exact (h1 v).trans
    (mul_le_mul_of_nonneg_right (coefficient_bound hε h2 hC hB hN h3) (norm_nonneg _))

variable [Fintype ι]

theorem weightHiggs_pull (hA : HiggsNear m n (μ.pt z) A) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) (h : Set.MapsTo μ.pt T U) (g : weightStalk m (μ.pt z)) :
    weightHiggs (hD.preimage μ.hom.continuous) (hA.pullback hD hc h) (weightPull m z hD hc h g) =
      weightPull n z hD hc h (weightHiggs hD hA g) := by
  obtain ⟨_,s,hs,rfl⟩ := g
  rfl

/-- The image of (6.3) is invariant under pulled-back coefficients of (6.4).
This does not use flatness or any dual estimate, even downstairs. -/
theorem weightHiggs_tensor_square (hA : HiggsNear m n (μ.pt z) A) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) (h : Set.MapsTo μ.pt T U) :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    (weightHiggs (hD.preimage μ.hom.continuous) (hA.pullback hD hc h)).comp
      (scalarExtension (R := HolOs (μ.pt z)) (S := HolOs z) (weightPull m z hD hc h)) =
    (scalarExtension (R := HolOs (μ.pt z)) (S := HolOs z) (weightPull n z hD hc h)).comp
      ((weightHiggs hD hA).baseChange (HolOs z)) := by
  letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  exact scalarExtension_intertwine (R := HolOs (μ.pt z)) (S := HolOs z) _ _ _ _
    (weightHiggs_pull hA hD hc h)

#print axioms HiggsNear.pullback
#print axioms weightHiggs_pull
#print axioms weightHiggs_tensor_square
end Positive.Active.Deng
end
