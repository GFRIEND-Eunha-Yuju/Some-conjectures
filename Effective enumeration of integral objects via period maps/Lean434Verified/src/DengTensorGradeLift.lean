import DengGraphGradeGlobal
import DengTensorFiltration
noncomputable section
open Module PiTensorProduct Q478.Hodge
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng
open TensorGrading TensorBlocks

/-! # Changing filtered representatives in the ordinary tensor power

A change by one filtration step at one slot raises the total filtration by
one. This applies to each term of the alternating determinant blocks, without
requiring any of the holomorphic lifts to be orthogonal. -/
section Tensor
variable {E ι : Type*} [AddCommGroup E] [Module ℂ E] [Fintype ι]
    (D : HodgeGrading ℂ E) (w : ι → ℤ) {x y : ι → E}

theorem tensorLift_sub (hx : ∀ i, x i ∈ D.step (w i)) (hy : ∀ i, y i ∈ D.step (w i))
    (h : ∀ i, x i - y i ∈ D.step (w i + 1)) :
    tprod ℂ x - tprod ℂ y ∈ (tensorHodgeGrading ι D).step ((∑ i, w i) + 1) := by
  classical
  let z (s : Finset ι) (i : ι) := if i ∈ s then x i else y i
  suffices he : ∀ s, tprod ℂ (z s) - tprod ℂ y ∈
      (tensorHodgeGrading ι D).step ((∑ i, w i) + 1) by
    simpa [z] using he Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [z]
  | @insert i s hi ih =>
    rw [← sub_add_sub_cancel _ (tprod ℂ (z s)) (tprod ℂ y)]
    refine Submodule.add_mem _ ?_ ih
    have ex : z (insert i s) = Function.update (z s) i (x i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [z]
      · simp [z,hj]
    have ey : Function.update (z s) i (y i) = z s := by
      rw [show y i = z s i by simp [z,hi], Function.update_eq_self]
    have hxy := (PiTensorProduct.tprod ℂ).map_update_sub (z s) i (x i) (y i)
    rw [ey] at hxy
    rw [ex, ← hxy, tensorHodgeGrading_step]
    refine Submodule.subset_span ⟨Function.update w i (w i + 1), _, ?_, ?_, rfl⟩
    · rw [Finset.sum_update_of_mem (Finset.mem_univ i), add_right_comm,
        Finset.sdiff_singleton_eq_erase, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    · intro j
      by_cases hj : j = i
      · subst j; simpa only [Function.update_self] using h i
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        unfold z
        split
        · exact hx j
        · exact hy j

variable {r : ι → ℕ} {a b : ∀ i, Fin (r i) → E}

theorem multiAltLift_sub (ha : ∀ i j, a i j ∈ D.step (w i)) (hb : ∀ i j, b i j ∈ D.step (w i))
    (h : ∀ i j, a i j - b i j ∈ D.step (w i + 1)) :
    multiAlt a - multiAlt b ∈ (tensorHodgeGrading (Slots r) D).step
      ((∑ i, (r i : ℤ) * w i) + 1) := by
  classical
  have hw : (∑ s : Slots r, w s.1) = ∑ i, (r i : ℤ) * w i := by
    simp [Slots, Fintype.sum_sigma]
  rw [multiAlt_eq_sum, multiAlt_eq_sum, ← Finset.sum_sub_distrib, ← hw]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (tensorLift_sub D (fun s : Slots r ↦ w s.1)
    (fun s ↦ ha s.1 (σ s.1 s.2)) (fun s ↦ hb s.1 (σ s.1 s.2)) (fun s ↦ h s.1 (σ s.1 s.2)))

end Tensor

/-- Equality in the associated graded is determined by any representative
modulo the next step. Only one of the two representatives has to split. -/
theorem tensorProj_eq {E : Type*} [AddCommGroup E] [Module ℂ E] (D : HodgeGrading ℂ E)
    {p : ℤ} {x y : E} (hy : y ∈ D.piece p) (h : x - y ∈ D.step (p+1)) : D.proj p x = y := by
  have hz : D.step (p+1) ≤ LinearMap.ker (D.proj p) := by
    refine iSup₂_le fun k hk v hv ↦ ?_
    exact (D.proj_piece p k v hv).trans (ite_eq_right (by omega))
  have he := LinearMap.mem_ker.mp (hz h)
  rwa [map_sub, D.proj_piece p p y hy, ite_eq_left rfl, sub_eq_zero] at he

namespace GradeDet
open Higgs.Plucker HodgeAdapter GriffithsPower
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {Q : Flag M} {s : Finset ℤ} {r : s → ℕ} (n : ℕ)

/-- Alternating blocks formed from lifts in the filtration, before projection. -/
def liftVector (v : ∀ i : s, Fin (r i) → V) : Flat (sizeAt n (weight s) r) V :=
  multiAlt (r := sizeAt n (weight s) r) fun c ↦ v c.1

variable {v : ∀ i : s, Fin (r i) → V}

theorem liftVector_sub (hs : ∀ i : s, 0 ≤ i.val) (g : Frames Q r)
    (hv : ∀ i j, v i j ∈ Q.fil i.val) (hg : ∀ i j, Q.Q i.val (v i j) = (g i j : V)) :
    liftVector n v - gradedVector n g ∈ (tensorHodgeGrading (Factors n (weight s) r)
      (grading Q)).step ((index n (weight s) r : ℤ) + 1) := by
  rw [← index_eq]
  refine multiAltLift_sub (grading Q) (fun c : Copies n (weight s) ↦ (weight s c.1 : ℤ)) ?_ ?_ ?_
  · intro c j
    rw [grading_step, weight, Int.toNat_of_nonneg (hs c.1)]
    exact hv c.1 j
  · intro c j
    rw [grading_step, weight, Int.toNat_of_nonneg (hs c.1)]
    exact (g c.1 j).property.1
  · intro c j
    rw [grading_step, weight, Int.toNat_of_nonneg (hs c.1)]
    exact (projected_eq_iff Q (hv c.1 j) (g c.1 j).property.1).mp
      ((hg c.1 j).trans ((Q_on_grade Q c.1.val (g c.1 j).property).trans (ite_eq_left rfl)).symm)

theorem liftVector_proj (hs : ∀ i : s, 0 ≤ i.val) (g : Frames Q r)
    (hv : ∀ i j, v i j ∈ Q.fil i.val) (hg : ∀ i j, Q.Q i.val (v i j) = (g i j : V)) :
    (tensorHodgeGrading (Factors n (weight s) r) (grading Q)).proj
      (index n (weight s) r) (liftVector n v) = gradedVector n g :=
  tensorProj_eq _ (gradedVector_mem n hs g) (liftVector_sub n hs g hv hg)

theorem liftVector_mem (hs : ∀ i : s, 0 ≤ i.val) (g : Frames Q r)
    (hv : ∀ i j, v i j ∈ Q.fil i.val) (hg : ∀ i j, Q.Q i.val (v i j) = (g i j : V)) :
    liftVector n v ∈ (tensorHodgeGrading (Factors n (weight s) r)
      (grading Q)).step (index n (weight s) r) := by
  let T := tensorHodgeGrading (Factors n (weight s) r) (grading Q)
  rw [← sub_add_cancel (liftVector n v) (gradedVector n g)]
  exact Submodule.add_mem _ (T.step_antitone (by omega) (liftVector_sub n hs g hv hg))
    (T.piece_le_step le_rfl (gradedVector_mem n hs g))

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
private theorem hol_tprod_probe {X ι : Type*} [TopologicalSpace X] [Plots X] [Fintype ι]
    {x : X} (v : X → ι → V) (hv : ∀ i (a : V →ₗ[ℂ] ℂ), HolAt (fun y ↦ a (v y i)) x)
    (l : PiTensorProduct ℂ (fun _ : ι ↦ V) →ₗ[ℂ] ℂ) :
    HolAt (fun y ↦ l (tprod ℂ (v y))) x := by
  classical
  let b := finBasis ℂ V
  let c := Basis.piTensorProduct (fun _ : ι ↦ b)
  have expand (y : X) : l (tprod ℂ (v y)) =
      ∑ k : ι → Fin (finrank ℂ V), (∏ i, b.repr (v y i) (k i)) * l (c k) := by
    conv_lhs => rw [← c.sum_repr (tprod ℂ (v y))]
    simp only [map_sum, map_smul, smul_eq_mul, c, Basis.piTensorProduct_repr_tprod_apply]
  simp only [expand]
  apply RegAt.sum
  intro k _
  apply RegAt.mul _ regAt_const
  apply RegAt.prod
  exact fun i _ ↦ hv i (b.coord (k i))

/-- A holomorphic representative of the determinant class can be tested by
any scalar probe in the flat space. Its Hodge projection need not pass this test. -/
theorem hol_liftVector {X : Type*} [TopologicalSpace X] [Plots X] {x : X}
    (u : X → ∀ i : s, Fin (r i) → V)
    (hu : ∀ i j (l : V →ₗ[ℂ] ℂ), HolAt (fun y ↦ l (u y i j)) x)
    (l : Flat (sizeAt n (weight s) r) V →ₗ[ℂ] ℂ) :
    HolAt (fun y ↦ l (liftVector n (u y))) x := by
  classical
  simp only [liftVector, multiAlt_eq_sum, map_sum, map_smul, smul_eq_mul]
  apply RegAt.sum
  intro σ _
  apply RegAt.mul regAt_const
  refine hol_tprod_probe _ ?_ l
  exact fun i a ↦ hu i.1.1 (σ i.1 i.2) a

end GradeDet
end Positive.Active.Deng
end
