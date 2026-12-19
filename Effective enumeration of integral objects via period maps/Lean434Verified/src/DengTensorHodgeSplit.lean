import PureFrameTate
import DengTensorSplit

/-! # Tensor Hodge grading on the effective frame fibre

The first Hodge index adds across the slots. We retain the pure-tensor spans as
pieces and construct the degree operator from their internal direct sum. At a
selected frame the purity of the original lifts supplies compatibility.
-/

noncomputable section
set_option autoImplicit false
open Q478.Hodge Module

namespace Positive.Active.Deng

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- Act by the integer label on each summand of an internal direct sum. -/
private def gradingOfSplit (U : ℤ → Submodule ℂ E) (h : DirectSum.IsInternal U) :
    HodgeGrading ℂ E := by
  classical
  letI := DirectSum.IsInternal.chooseDecomposition U h
  let T := DirectSum.toModule ℂ ℤ E (fun i ↦ (i : ℂ) • (U i).subtype)
  refine { piece := U, degree := T.comp (DirectSum.decomposeLinearEquiv U).toLinearMap,
           homogeneous := ?_, decompose := ?_ }
  · intro i x hx
    change T (DirectSum.decomposeLinearEquiv U x) = _
    rw [DirectSum.decomposeLinearEquiv_apply_coe U i ⟨x, hx⟩]
    simp only [T, DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.subtype_apply]
  · intro x
    exact ⟨(DirectSum.decompose U x).support, fun i ↦ (DirectSum.decompose U x i : E),
      fun i _ ↦ (DirectSum.decompose U x i).property, (DirectSum.sum_support_decompose U x).symm⟩

variable (ι : Type*) [Fintype ι] (D : HodgeGrading ℂ E)

/-- The Hodge grading on the actual indexed tensor product. -/
def tensorHodgeGrading : HodgeGrading ℂ (PiTensorProduct ℂ (fun _ : ι ↦ E)) :=
  gradingOfSplit _ (tensorWeightSpace_isInternal ι id D.piece D.internal)

theorem tensorHodgeGrading_piece :
    (tensorHodgeGrading ι D).piece = tensorWeightSpace ι id D.piece := rfl

theorem tensorHodgeGrading_degree_tprod {w : ι → ℤ} {v : ι → E}
    (hv : ∀ i, v i ∈ D.piece (w i)) :
    (tensorHodgeGrading ι D).degree (PiTensorProduct.tprod ℂ v) =
      ((∑ i, w i : ℤ) : ℂ) • PiTensorProduct.tprod ℂ v :=
  (tensorHodgeGrading ι D).homogeneous _ _ (tprod_mem_tensorWeightSpace (p := id) rfl hv)

variable {ι} {κ : Type*} {p : κ → ℤ} {U : κ → Submodule ℂ E} {k : ℤ}

/-- Exact support, also for repeated labels and the empty tensor product. For the
reverse implication, test one nonzero basis coordinate in each slot. -/
theorem tensorWeightSpace_ne_bot_iff :
    tensorWeightSpace ι p U k ≠ ⊥ ↔
      ∃ w : ι → κ, (∑ i, p (w i)) = k ∧ ∀ i, U (w i) ≠ ⊥ := by
  classical
  constructor
  · intro hk
    by_contra hn
    apply hk
    apply Submodule.span_eq_bot.mpr
    rintro _ ⟨w, v, hw, hv, rfl⟩
    by_contra ht
    refine hn ⟨w, hw, fun i hi ↦ ht ((PiTensorProduct.tprod ℂ).map_coord_zero i ?_)⟩
    simpa only [hi, Submodule.mem_bot] using hv i
  · rintro ⟨w, hw, hu⟩
    choose x hx hn using fun i ↦ Submodule.exists_mem_ne_zero_of_ne_bot (hu i)
    let b := Basis.ofVectorSpace ℂ E
    have hex : ∀ i, ∃ j, b.repr (x i) j ≠ 0 := by
      intro i
      by_contra! h0
      exact hn i (b.repr.injective (by ext j; simp only [h0, map_zero, Finsupp.zero_apply]))
    choose a ha using hex
    intro he
    have hx0 := tprod_mem_tensorWeightSpace hw hx
    rw [he, Submodule.mem_bot] at hx0
    have hcoef := Basis.piTensorProduct_repr_tprod_apply (fun _ : ι ↦ b) x a
    rw [hx0, map_zero, Finsupp.zero_apply] at hcoef
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha i) hcoef.symm

/-- An interval for the occupied labels scales by the number of factors. -/
theorem tensorWeightSpace_bounds {lo hi : ℤ}
    (h : ∀ a, U a ≠ ⊥ → lo ≤ p a ∧ p a ≤ hi) (hk : tensorWeightSpace ι p U k ≠ ⊥) :
    (Fintype.card ι : ℤ) * lo ≤ k ∧ k ≤ (Fintype.card ι : ℤ) * hi := by
  obtain ⟨w, rfl, hw⟩ := tensorWeightSpace_ne_bot_iff.mp hk
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (h _ (hw i)).1)
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ (h _ (hw i)).2)

end Positive.Active.Deng

open Q478.Twelve.PeriodFrames
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive.TransportAdapter Positive.Active.Deng
open Positive.PathGeneration Positive.PathGeneration.FlagIsometry
open scoped TensorProduct

namespace Positive.Active.PureFrameTate
attribute [local instance] discreteGL discreteGL_spec

private theorem steps_of_bounds {E : Type*} [AddCommGroup E] [Module ℂ E]
    (D : HodgeGrading ℂ E) {n : ℤ} (h : ∀ k, D.piece k ≠ ⊥ → 0 ≤ k ∧ k ≤ n) :
    D.step 0 = ⊤ ∧ D.step (n + 1) = ⊥ := by
  constructor
  · apply top_unique
    rw [← D.internal.submodule_iSup_eq_top]
    refine iSup_le fun i ↦ ?_
    by_cases hi : D.piece i = ⊥
    · exact hi.le.trans bot_le
    exact D.piece_le_step (h i hi).1
  · apply bot_unique
    refine iSup₂_le fun i hi ↦ le_of_eq ?_
    by_contra hn
    exact (not_le_of_gt (Int.lt_of_add_one_le hi)) (h i hn).2

section Frame
variable {W V N G : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup N] [Module ℝ N] [Group G] [DistribMulAction G W] [SMulCommClass G ℝ W]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {X A I : Type} [TopologicalSpace X] [TopologicalSpace A]
  {M : Model V} [MulAction G (Flag M)] {U : I → Set X} {q : I → X → Flag M}
  {s t : A → X} {e : X → A} {m : Composition s t}
  (C : FrameCover G W N U q s t e m) (H : PureFrameGrading.Compatible b G U q)
  (z : C.Z.TotalSpace) (ι : Type*) [Fintype ι]

/-- The effective grading itself supplies the splitting of the factors. -/
theorem effective_tensor_isInternal :
    DirectSum.IsInternal (tensorWeightSpace ι id (effective C H z).piece) :=
  tensorWeightSpace_isInternal ι id _ (effective C H z).internal

/-- Both tensor Hodge indices are nonnegative, uniformly in the frame. -/
theorem effective_tensor_bounds {k : ℤ}
    (hk : tensorWeightSpace ι id (effective C H z).piece k ≠ ⊥) :
    0 ≤ k ∧ k ≤ (Fintype.card ι : ℤ) * (2 * width M) := by
  have h := tensorWeightSpace_bounds (lo := 0) (hi := 2 * width M) (fun _ ha ↦
    let h := nonnegative C H z ha
    ⟨h.1, sub_nonneg.mp h.2⟩) hk
  simpa only [mul_zero] using h

/-- A weight outside the effective interval is the zero submodule. -/
theorem effective_tensor_eq_bot {k : ℤ}
    (hk : k < 0 ∨ (Fintype.card ι : ℤ) * (2 * width M) < k) :
    tensorWeightSpace ι id (effective C H z).piece k = ⊥ := by
  by_contra hn
  obtain ⟨hl, hu⟩ := effective_tensor_bounds C H z ι hn
  exact hk.elim (not_lt.mpr hl) (not_lt.mpr hu)

/-- The tensor filtration starts full and ends at zero. -/
theorem effective_tensor_step_bounds :
    (tensorHodgeGrading ι (effective C H z)).step 0 = ⊤ ∧
    (tensorHodgeGrading ι (effective C H z)).step ((Fintype.card ι : ℤ) * (2 * width M) + 1) = ⊥ :=
  steps_of_bounds _ (fun _ ↦ effective_tensor_bounds C H z ι)

end Frame

section Selected
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Twelve Q478.Twelve.PolarizedFrames
open Positive.HodgeAdapter PeriodDomainInput
universe u
variable {W V : Type} [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {R : Data W} {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)}
  {hΓ : Γ ≤ realIsometries R.Q} {S S₀ : Scheme.{0}} {D : Atlas S} {D₀ : Atlas S₀}
  {J : ComplexAtlas D} {J₀ : ComplexAtlas D₀} {f : J.obj ⟶ J₀.obj}
  {P : FinitePatch J} [Countable Γ] (L : R.Lifts.{u} b Γ hΓ J₀.reduced)

/-- On the selected atlas, compatibility follows from purity of the actual lifts. -/
theorem selected_tensor_split (ι : Type*) [Fintype ι] :
    letI := finiteDimensional_real b
    letI := R.flagAction b Γ hΓ
    ∀ (F : SelectedFrame Γ W (actual L) f P) (z : F.C.Z.TotalSpace),
      let B := tensorWeightSpace ι id (effective F.C (selected_compatible L F) z).piece
      DirectSum.IsInternal B ∧
        ∀ k, B k ≠ ⊥ → 0 ≤ k ∧ k ≤ (Fintype.card ι : ℤ) * (2 * width (R.model b)) := by
  let := finiteDimensional_real b
  let := R.flagAction b Γ hΓ
  intro F z
  let H := selected_compatible L F
  exact ⟨effective_tensor_isInternal F.C H z ι, fun _ ↦ effective_tensor_bounds F.C H z ι⟩

end Selected
end Positive.Active.PureFrameTate
