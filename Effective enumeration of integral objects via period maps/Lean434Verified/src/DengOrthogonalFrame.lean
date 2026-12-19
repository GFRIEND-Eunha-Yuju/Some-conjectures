import DengMetricDual
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Orthogonal measured frames for the zero-weight stalk

Orthogonality is tested in the measured fibres, not in the coordinate space.
A uniformly bounded-below linear map may distort the angles. Only the final
sections must be zero-weight; the reference vectors need not vary regularly. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {ι : Type*} [Fintype ι]

section Fibre
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}

/-- Pythagoras for a finite linear combination; the vectors need not be unit vectors. -/
theorem norm_sum_smul_sq_of_orthogonal
    (ho : Pairwise fun i j => inner ℂ (v i) (v j) = 0) (u : ι → ℂ) :
    ‖∑ i, u i • v i‖ ^ 2 = ∑ i, (‖u i‖ * ‖v i‖) ^ 2 := by
  let z (i : ι) := u i • v i
  have h (i : ι) : inner ℂ (z i) (∑ j, z j) = inner ℂ (z i) (z i) := by
    rw [inner_sum]
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
    intro j _ hji
    simp only [z, inner_smul_left, inner_smul_right, ho hji.symm, mul_zero]
  calc
    ‖∑ i, z i‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
      simp only [@norm_sq_eq_re_inner ℂ, sum_inner, h, map_sum]
    _ = _ := by simp only [z, norm_smul]

/-- The coefficient space has its usual finite sup norm, so no dimension
factor is lost in passing from the individual length bounds to synthesis. -/
theorem metric_lower_of_orthogonal (ho : Pairwise fun i j => inner ℂ (v i) (v j) = 0)
    {c : ℝ} (hc : 0 < c) (hv : ∀ i, c ≤ ‖v i‖) (u : ι → ℂ) :
    ‖u‖ ≤ c⁻¹ * ‖∑ i, u i • v i‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))).mpr
  intro i
  apply (le_inv_mul_iff₀' hc).mpr
  refine (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _)).trans ?_
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [norm_sum_smul_sq_of_orthogonal ho]
  exact Finset.single_le_sum (f := fun j => (‖u j‖ * ‖v j‖) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Images of an orthogonal family need not be orthogonal. The lower bound
on the transformation costs precisely the factor `δ⁻¹` in the estimate. -/
theorem metric_lower_of_orthogonal_image {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℂ F] {T : E →ₗ[ℂ] F} {δ c : ℝ} (hδ : 0 < δ)
    (hT : ∀ x, δ * ‖x‖ ≤ ‖T x‖) (ho : Pairwise fun i j => inner ℂ (v i) (v j) = 0)
    (hc : 0 < c) (hv : ∀ i, c ≤ ‖v i‖) (u : ι → ℂ) :
    ‖u‖ ≤ (δ * c)⁻¹ * ‖∑ i, u i • T (v i)‖ := by
  rw [le_inv_mul_iff₀ (mul_pos hδ hc), mul_assoc]
  have h := (le_inv_mul_iff₀ hc).mp (metric_lower_of_orthogonal ho hc hv u)
  refine (mul_le_mul_of_nonneg_left h hδ.le).trans ?_
  simpa only [map_sum, map_smul] using hT (∑ i, u i • v i)
end Fibre

/-- Make the exponent and lower constant uniform over a finite frame. At a
centre where the radius does not vanish one cannot just assume `r ≤ 1`. -/
private theorem common_frame_lower {P : Type*} {l : Filter P} {r : P → ℝ} {r₀ : ℝ}
    {g : P → ι → ℝ} (ht : Tendsto r l (𝓝 r₀)) (hr : ∀ᶠ p in l, 0 < r p)
    (h : ∀ i, ∃ a k : ℝ, a < 1 ∧ 0 < k ∧ ∀ᶠ p in l, k * r p ^ a ≤ g p i) :
    ∃ b c : ℝ, b < 1 ∧ 0 < c ∧ ∀ᶠ p in l, ∀ i, c * r p ^ b ≤ g p i := by
  choose a k ha hk hg using h
  have hb : ∀ᶠ b in 𝓝[<] (1 : ℝ), b < 1 := self_mem_nhdsWithin
  have hab : ∀ᶠ b in 𝓝[<] (1 : ℝ), ∀ i, a i < b :=
    eventually_all.mpr fun i => (eventually_gt_nhds (ha i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, hab⟩ := (hb.and hab).exists
  have hc : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c := self_mem_nhdsWithin
  have hck : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i, c * r₀ ^ (b - a i) < k i := by
    refine eventually_all.mpr fun i => ?_
    exact (((continuous_mul_const (r₀ ^ (b - a i))).tendsto 0).eventually_lt_const
      (by simpa only [zero_mul] using hk i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨c, hc, hck⟩ := (hc.and hck).exists
  refine ⟨b, c, hb, hc, eventually_all.mpr fun i => ?_⟩
  have hp := (ht.rpow_const (.inr (sub_nonneg.mpr (hab i).le))).const_mul c
  filter_upwards [hr, hg i, hp.eventually_lt_const (hck i)] with p hrp hgi hci
  calc
    c * r p ^ b = (c * r p ^ (b - a i)) * r p ^ a i := by
      rw [mul_assoc, ← Real.rpow_add hrp, sub_add_cancel]
    _ ≤ k i * r p ^ a i := mul_le_mul_of_nonneg_right hci.le (Real.rpow_nonneg hrp.le _)
    _ ≤ g p i := hgi

section Stalk
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p} {w : ι → OffOn D U → ι → ℂ}

/-- The same measured estimate that gives surjectivity also detects all
linear relations in the original coordinates, even if `m` is not assumed injective. -/
theorem weightMap_bijective_of_metric_lower (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hw : ∀ i, ZeroWeight m (w i)) {α B : ℝ} (hα : α < 1) (hB : 0 < B)
    (hl : ∀ᶠ p in punctOn D y U, ∀ u : ι → ℂ,
      ‖u‖ ≤ (B * a.radius p.val.val ^ (-α)) * ‖∑ i, u i • m p (w i p)‖) :
    Function.Bijective (weightMap (fun i => (hw i).near (hU.mem_nhds hy))) := by
  classical
  refine ⟨weightMap_injective hD hU hy _ ?_,
    weightMap_surjective_of_metric_lower hD hU hy a hw hα hB hl⟩
  filter_upwards [hl] with p hp
  apply Fintype.linearIndependent_iff.mpr
  intro u hu i
  have he := congrArg (m p) hu
  simp only [map_sum, map_smul, map_zero] at he
  have h := hp u
  rw [he, norm_zero, mul_zero] at h
  exact congrFun (norm_le_zero_iff.mp h) i

/-- A possibly nonorthogonal measured frame obtained by uniformly bounded-below
maps from orthogonal reference frames. Exponents, constants and punctured
neighbourhoods for the lower length estimates may depend on the column. -/
theorem weightStalk_free_of_orthogonal_image (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hw : ∀ i, ZeroWeight m (w i))
    {E : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℂ (E p)]
    {v : (p : OffOn D U) → ι → E p} {T : (p : OffOn D U) → E p →ₗ[ℂ] V p}
    {δ : ℝ} (hδ : 0 < δ) (hT : ∀ᶠ p in punctOn D y U, ∀ x, δ * ‖x‖ ≤ ‖T p x‖)
    (he : ∀ᶠ p in punctOn D y U, ∀ i, m p (w i p) = T p (v p i))
    (ho : ∀ᶠ p in punctOn D y U, Pairwise fun i j => inner ℂ (v p i) (v p j) = 0)
    (hn : ∀ i, ∃ α c : ℝ, α < 1 ∧ 0 < c ∧ ∀ᶠ p in punctOn D y U,
      c * a.radius p.val.val ^ α ≤ ‖v p i‖) :
    Module.Free (HolOs y) (weightStalk m y) := by
  have ht := (punct_val D y).comp (punctOn_val D y U)
  have hr : ∀ᶠ p in punctOn D y U, 0 < a.radius p.val.val := ht.eventually (a.pos hD.isClosed)
  have ha : ContinuousAt a.radius y := a.holAt_evalFn.continuousAt.norm
  obtain ⟨α, c, hα, hc, hv⟩ := common_frame_lower (g := fun p i => ‖v p i‖)
    (ha.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)) hr hn
  apply Module.Free.of_equiv (LinearEquiv.ofBijective _
    (weightMap_bijective_of_metric_lower hD hU hy a hw hα (inv_pos.mpr (mul_pos hδ hc)) ?_))
  filter_upwards [hT, he, ho, hv, hr] with p hTp hep hop hvp hrp u
  have h := metric_lower_of_orthogonal_image (T := T p) (v := v p) hδ hTp hop
    (mul_pos hc (Real.rpow_pos_of_pos hrp α)) hvp u
  rw [← mul_assoc, mul_inv, ← Real.rpow_neg hrp.le] at h
  simpa only [hep] using h
end Stalk

section OrthogonalStalk
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p} {w : ι → OffOn D U → ι → ℂ}

/-- Orthogonality and individual subcritical length bounds in the actual fibres
suffice for freeness of the zero-weight stalk over the analytic local ring. -/
theorem weightStalk_free_of_orthogonal (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hw : ∀ i, ZeroWeight m (w i))
    (ho : ∀ᶠ p in punctOn D y U, Pairwise fun i j => inner ℂ (m p (w i p)) (m p (w j p)) = 0)
    (hn : ∀ i, ∃ α c : ℝ, α < 1 ∧ 0 < c ∧ ∀ᶠ p in punctOn D y U,
      c * a.radius p.val.val ^ α ≤ ‖m p (w i p)‖) :
    Module.Free (HolOs y) (weightStalk m y) := by
  refine weightStalk_free_of_orthogonal_image hD hU hy a hw (E := V)
    (v := fun p i => m p (w i p)) (T := fun _ => LinearMap.id) (δ := 1) zero_lt_one
    (Eventually.of_forall fun p x => ?_) (Eventually.of_forall fun _ _ => rfl) ho hn
  exact (one_mul ‖x‖).le

/-- With positive constant lower bounds per column no equation is needed as input. -/
theorem weightStalk_free_of_uniform_orthogonal (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hw : ∀ i, ZeroWeight m (w i))
    (ho : ∀ᶠ p in punctOn D y U, Pairwise fun i j => inner ℂ (m p (w i p)) (m p (w j p)) = 0)
    (hn : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ p in punctOn D y U, c ≤ ‖m p (w i p)‖) :
    Module.Free (HolOs y) (weightStalk m y) := by
  obtain ⟨a⟩ := equation_exists hD.isCartier y
  refine weightStalk_free_of_orthogonal hD hU hy a hw ho fun i => ?_
  obtain ⟨c, hc, hi⟩ := hn i
  exact ⟨0, c, zero_lt_one, hc, by simpa only [Real.rpow_zero, mul_one] using hi⟩
end OrthogonalStalk

#print axioms norm_sum_smul_sq_of_orthogonal
#print axioms metric_lower_of_orthogonal
#print axioms metric_lower_of_orthogonal_image
#print axioms weightMap_bijective_of_metric_lower
#print axioms weightStalk_free_of_orthogonal_image
#print axioms weightStalk_free_of_orthogonal
#print axioms weightStalk_free_of_uniform_orthogonal
end Positive.Active.Deng
end
