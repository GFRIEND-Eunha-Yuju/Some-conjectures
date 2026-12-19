import GenusHyperplane40
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Finiteness.Cofinite
import Mathlib.Tactic.Abel

/-!
# Finite codimension for compact perturbations of surjections

The target quotient can be purely algebraic. In particular no Hausdorff
or closed-range assumption on the coboundaries occurs in `finite_classes`.
The argument uses a finite net, then corrects its errors in the source.
-/

open Function Filter Metric Set Topology
set_option autoImplicit false
namespace Positive.CartanPerturbation
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- It suffices to solve a linear equation up to an error of relative size 1/2
and a vector in a fixed finite dimensional space. Only the preimages, not the
finite-dimensional correction terms, require a quantitative bound. -/
theorem range_of_corrections (u : E →L[ℂ] F) (V : Submodule ℂ F) (fg : V.FG)
    {C : ℝ}
    (approx : ∀ y : F, ∃ x : E, ∃ v ∈ V, ‖x‖ ≤ C * ‖y‖ ∧
      ‖y - u x - v‖ ≤ 1 / 2 * ‖y‖) : Codisjoint V (LinearMap.range u.toLinearMap) := by
  classical
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr fg
  choose x v h using approx
  rw [codisjoint_iff]
  refine top_unique (fun y _ ↦ ?_)
  let step (a : F) := a - u (x a) - v a
  let r (n : ℕ) := step^[n] y
  have recu (n : ℕ) : r (n+1) = r n - u (x (r n)) - v (r n) :=
    iterate_succ_apply' step n y
  have bound (n : ℕ) : ‖r n‖ ≤ (1/2)^n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [recu, pow_succ', mul_assoc]
      exact (h (r n)).2.2.trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have sr : Summable (fun n ↦ ‖r n‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) bound (summable_geometric_two.mul_right _)
  have sx : Summable (fun n ↦ x (r n)) :=
    .of_norm_bounded (sr.mul_left C) fun n ↦ (h (r n)).2.1
  let a := ∑' n, x (r n)
  have hlim : Tendsto (fun n ↦ y - r n - u (∑ i ∈ Finset.range n, x (r i)))
      atTop (𝓝 (y - u a)) := by
    have h0 : Tendsto r atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr sr.tendsto_atTop_zero
    simpa only [sub_zero, Function.comp_apply] using (tendsto_const_nhds (x := y) |>.sub h0).sub
      ((u.continuous.tendsto a).comp sx.hasSum.tendsto_sum_nat)
  have remainder (n : ℕ) : y - r n - u (∑ i ∈ Finset.range n, x (r i)) ∈ V := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, recu]
      convert V.add_mem ih (h (r n)).1 using 1
      abel
  exact Submodule.mem_sup.mpr ⟨y - u a,V.closed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall remainder),u a,⟨a,rfl⟩,sub_add_cancel _ _⟩

variable [CompleteSpace F]

/-- Banach version of the compact perturbation lemma. The surjection need not
split continuously and its kernel need not be finite dimensional. -/
theorem cofg_of_compact (u k : E →L[ℂ] F) (onto : Surjective (u + k))
    (compact : IsCompactOperator k) : (LinearMap.range u.toLinearMap).CoFG := by
  obtain ⟨C,_,pre⟩ := (u + k).exists_preimage_norm_le onto
  have hk : IsCompactOperator k.toLinearMap := compact
  obtain ⟨t,_,ht,net⟩ := exists_finite_cover_balls_of_isCompact_closure
    (hk.isCompact_closure_image_closedBall C) (show (0 : ℝ) < 1/2 by norm_num)
  let V := Submodule.span ℂ t
  have fg : V.FG := Submodule.fg_span ht
  apply fg.cofg_of_codisjoint
  apply range_of_corrections u V fg
  intro y
  obtain ⟨x,hx,hb⟩ := pre y
  change u x + k x = y at hx
  by_cases h : y = 0
  · exact ⟨0,0,V.zero_mem,by simp [h],by simp [h]⟩
  let z : ℂ := (‖y‖ : ℝ)
  have hz : ‖z‖ = ‖y‖ := by simp [z]
  have p : 0 < ‖z‖ := hz.symm ▸ norm_pos_iff.mpr h
  have nz : z ≠ 0 := norm_pos_iff.mp p
  have mem : z⁻¹ • x ∈ closedBall (0 : E) C := by
    rw [mem_closedBall, dist_zero_right, norm_smul, norm_inv, inv_mul_le_iff₀ p, hz, mul_comm]
    exact hb
  obtain ⟨v,hv,hd⟩ := mem_iUnion₂.mp (net ⟨_,mem,rfl⟩)
  refine ⟨x,z • v,V.smul_mem z (Submodule.subset_span hv),hb,?_⟩
  change k (z⁻¹ • x) ∈ ball v (1/2) at hd
  rw [mem_ball, dist_eq_norm] at hd
  have eq : y - u x - z • v = z • (k (z⁻¹ • x) - v) := by
    rw [smul_sub, map_smul, smul_inv_smul₀ nz, ← hx, add_sub_cancel_left]
  rw [eq,norm_smul,hz,mul_comm]
  exact mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)

/-- A space of classes is finite if its representatives are covered by
coboundaries and a compact correction. No topology on the classes is used. -/
theorem finite_classes {H : Type*} [AddCommGroup H] [Module ℂ H]
    (q : F →ₗ[ℂ] H) (surj : Surjective q) (u k : E →L[ℂ] F)
    (zero : ∀ x, q (u x) = 0) (onto : Surjective (u + k))
    (compact : IsCompactOperator k) : Module.Finite ℂ H := by
  let B := LinearMap.range u.toLinearMap
  have : B.CoFG := cofg_of_compact u k onto compact
  have h : B ≤ LinearMap.ker q := by
    rintro _ ⟨x,rfl⟩
    exact zero x
  apply Module.Finite.of_surjective (B.liftQ q h)
  intro y
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨B.mkQ x,rfl⟩

#print axioms range_of_corrections
#print axioms cofg_of_compact
#print axioms finite_classes
end Positive.CartanPerturbation

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- Cartan's two-cover step for H¹. Here `E` is the space of small-cover
0-cochains, `F` the small-cover cocycles, `G` the large-cover cocycles, `δ`
the coboundary and `j` restriction. Only algebraic exactness of the class map
is needed. In particular this does not assume H¹ is Hausdorff or normable. -/
theorem finH1_of_compact_restriction {X : Type} [TopologicalSpace X]
    {R : RingSh.{0} (TopSite X)} (α : ℂ →+* R.Sections) (P : ModSh.{0,0,0} R)
    (δ : E →L[ℂ] F) (j : G →L[ℂ] F) (compact : IsCompactOperator j) :
    letI := P.scalar α
    ∀ q : F →ₗ[ℂ] P.H 1, Function.Exact δ q → Surjective (q ∘ j) → FinH1 α P := by
  let := P.scalar α
  intro q exactness reps
  let a := ContinuousLinearMap.fst ℂ E G
  let b := ContinuousLinearMap.snd ℂ E G
  have onto : Surjective (δ.comp a + j.comp b) := by
    intro y
    obtain ⟨g,hg⟩ := reps (q y)
    have hz : q (y - j g) = 0 := by rw [map_sub,show q (j g) = q y from hg,sub_self]
    obtain ⟨e,he⟩ := (exactness (y - j g)).mp hz
    exact ⟨(e,g),show δ e + j g = y by rw [he,sub_add_cancel]⟩
  exact Positive.CartanPerturbation.finite_classes q (fun y ↦ by
    obtain ⟨g,hg⟩ := reps y
    exact ⟨j g,hg⟩) (δ.comp a) (j.comp b) (fun z ↦
      (exactness _).mpr ⟨a z,rfl⟩) onto (compact.comp_clm b)

#print axioms finH1_of_compact_restriction
end Positive.Active.Deng.AlgebraicBlocks.CartierSlice
