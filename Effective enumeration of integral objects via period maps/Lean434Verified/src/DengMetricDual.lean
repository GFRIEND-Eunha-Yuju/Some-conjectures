import DengWeightMap
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! # Metric lower bounds for zero-weight frames

The inverse of the synthesis map is bounded on its range. Extend each of its
coordinates by complex Hahn–Banach. Only the coordinates are finite dimensional;
the measured fibres need not be separated or complete. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A quantitative lower bound on synthesis supplies biorthogonal continuous
linear forms with the same bound, even for a seminorm on the ambient space. -/
theorem exists_metric_dual {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {v : ι → E} {K : ℝ} (hl : ∀ u : ι → ℂ, ‖u‖ ≤ K * ‖∑ i, u i • v i‖) :
    ∃ d : ι → E →L[ℂ] ℂ, (∀ i, ‖d i‖ ≤ K) ∧
      ∀ i j, d i (v j) = if i = j then 1 else 0 := by
  let T := Fintype.linearCombination ℂ v
  change ∀ u, ‖u‖ ≤ K * ‖T u‖ at hl
  have hinj : Function.Injective T := by
    intro u w he
    have h := hl (u - w)
    rw [map_sub, he, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let e := LinearEquiv.ofInjective T hinj
  have coord (i : ι) : ∃ g : E →L[ℂ] ℂ, ‖g‖ ≤ K ∧ ∀ u, g (T u) = u i := by
    -- Derive positivity only when an index is present, so the empty frame is allowed.
    have h1 := (norm_le_pi_norm (1 : ι → ℂ) i).trans (hl 1)
    have hK : 0 ≤ K := (pos_of_mul_pos_left
      ((show 0 < ‖(1 : ι → ℂ) i‖ by simp).trans_le h1) (norm_nonneg _)).le
    let f : LinearMap.range T →ₗ[ℂ] ℂ := (LinearMap.proj i).comp e.symm.toLinearMap
    have hf (x : LinearMap.range T) : ‖f x‖ ≤ K * ‖x‖ := by
      have hx := (norm_le_pi_norm (e.symm x) i).trans (hl (e.symm x))
      rw [show T (e.symm x) = x.val from congrArg Subtype.val (e.apply_symm_apply x)] at hx
      exact hx
    obtain ⟨g, hg, hn⟩ := exists_extension_norm_eq (LinearMap.range T) (f.mkContinuous K hf)
    refine ⟨g, hn.le.trans (f.mkContinuous_norm_le hK hf), fun u => ?_⟩
    exact (hg (e u)).trans (congrFun (e.symm_apply_apply u) i)
  choose d hd he using coord
  refine ⟨d, hd, fun i j => ?_⟩
  simpa only [T, Fintype.linearCombination_apply_single, one_smul, Pi.single_apply] using
    he i (Pi.single j 1)

/-- Select the duals on the good locus of a varying family of measured fibres.
There is no regularity requirement on the choice as a function of the base point. -/
theorem exists_eventually_metric_dual {P : Type*} {l : Filter P} {V : P → Type*}
    [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    {v : (p : P) → ι → V p} {K : P → ℝ}
    (hl : ∀ᶠ p in l, ∀ u : ι → ℂ, ‖u‖ ≤ K p * ‖∑ i, u i • v p i‖) :
    ∃ d : ι → (p : P) → V p →L[ℂ] ℂ, (∀ᶠ p in l, ∀ i, ‖d i p‖ ≤ K p) ∧
      ∀ᶠ p in l, ∀ i j, d i p (v p j) = if i = j then 1 else 0 := by
  have h := hl.mono fun p hp => exists_metric_dual (v := v p) hp
  obtain ⟨d, hd⟩ := Filter.skolem.mp h
  exact ⟨fun i p => d p i, hd.mono fun _ hp => hp.1, hd.mono fun _ hp => hp.2⟩

section WeightMap
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p} {w : ι → OffOn D U → ι → ℂ}

/-- A subcritical inverse bound on the measured frame gives surjectivity at
weight zero. No dual frame or bound on a chosen dual is assumed. -/
theorem weightMap_surjective_of_metric_lower (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hw : ∀ i, ZeroWeight m (w i)) {α B : ℝ} (hα : α < 1) (hB : 0 < B)
    (hl : ∀ᶠ p in punctOn D y U, ∀ u : ι → ℂ,
      ‖u‖ ≤ (B * a.radius p.val.val ^ (-α)) * ‖∑ i, u i • m p (w i p)‖) :
    Function.Surjective (weightMap (fun i => (hw i).near (hU.mem_nhds hy))) := by
  obtain ⟨d, hb, hd⟩ := exists_eventually_metric_dual (V := V)
    (v := fun p i => m p (w i p)) (K := fun p => B * a.radius p.val.val ^ (-α)) hl
  exact weightMap_surjective (d := d) hD hU hy a hw hd
    (fun i => ⟨α, B, hα, hB, hb.mono fun _ hp => hp i⟩)

/-- For a uniform lower bound neither a local equation nor a growth exponent
needs to be supplied. -/
theorem weightMap_surjective_of_uniform_lower (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hw : ∀ i, ZeroWeight m (w i)) {K : ℝ}
    (hl : ∀ᶠ p in punctOn D y U, ∀ u : ι → ℂ, ‖u‖ ≤ K * ‖∑ i, u i • m p (w i p)‖) :
    Function.Surjective (weightMap (fun i => (hw i).near (hU.mem_nhds hy))) := by
  obtain ⟨a⟩ := equation_exists hD.isCartier y
  refine weightMap_surjective_of_metric_lower hD hU hy a hw (α := 0) (B := max K 1)
    zero_lt_one (zero_lt_one.trans_le (le_max_right _ _)) ?_
  filter_upwards [hl] with p hp u
  rw [neg_zero, Real.rpow_zero, mul_one]
  exact (hp u).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
end WeightMap

#print axioms exists_metric_dual
#print axioms exists_eventually_metric_dual
#print axioms weightMap_surjective_of_metric_lower
#print axioms weightMap_surjective_of_uniform_lower
end Positive.Active.Deng
end
