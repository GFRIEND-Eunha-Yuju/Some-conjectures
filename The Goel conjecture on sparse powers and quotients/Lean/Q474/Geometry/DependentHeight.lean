import Q474.TensorHeight

open OAI.NumberTheory.Transcendence.Arith
open scoped Classical
namespace Q474.Geometry
variable {F ι R S V W : Type} [Field F] [NumberField F]
    [Fintype R] [Fintype S] [Fintype V] [Fintype W]

theorem outer_height (x : R → F) (y : S → F) (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveHeight (fun j : R × S => x j.1 * y j.2) =
      projectiveHeight x + projectiveHeight y := by
  rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _),
    projectiveHeight_eq (Set.finite_range _), Height.logHeight_fun_mul_eq hx hy, add_div]

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)] [Fintype ι]

theorem dependent_height (t : ∀ i, κ i → F) (ht : ∀ i b, t i b ≠ 0) :
    projectiveHeight (fun a : ∀ i, κ i => ∏ i, t i (a i)) =
      ∑ i, projectiveHeight (t i) := by
  have h : ∀ i, t i ≠ 0 := fun i e => ht i _ (congrFun e (Classical.arbitrary (κ i)))
  simp only [projectiveHeight_eq (Set.finite_range _), Height.logHeight_fun_prod_eq h,
    Finset.sum_div]

end Q474.Geometry
