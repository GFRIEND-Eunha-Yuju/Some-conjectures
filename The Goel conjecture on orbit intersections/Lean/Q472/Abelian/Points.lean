import Q472.Presentation.AffineMaps

/-!
Transport from the (multiplicatively written) geometric points to a concrete
additive representation. Neither equality nor the group operations need to
be computed on scheme hom-sets. The equivalence is used only in proofs.
-/

namespace Q472.Abelian

open Q472.Presentation

variable {A X : Type*} [CommGroup A] [AddCommGroup X]

theorem points_noetherian (h : Group.FG A) : IsNoetherian ℤ (Additive A) := by
  letI : Module.Finite ℤ (Additive A) :=
    Module.Finite.iff_addGroup_fg.mpr (GroupFG.iff_add_fg.mp h)
  infer_instance

theorem coordinates_noetherian (e : X ≃+ Additive A) (h : Group.FG A) :
    IsNoetherian ℤ X := by
  letI : AddGroup.FG (Additive A) := GroupFG.iff_add_fg.mp h
  letI : Module.Finite ℤ X := Module.Finite.iff_addGroup_fg.mpr
    (AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective)
  infer_instance

variable (e : X ≃+ Additive A)

/-- The identity is transported to the evaluator, without applying the inverse
coordinate map in the executable part of the algorithm. -/
theorem affine_of_evaluation (f : X → X) (L : Additive A →+ Additive A)
    (t : Additive A) (h : ∀ x, e (f x) = L (e x) + t) :
    AffineIdentity f := by
  intro x y
  apply e.injective
  rw [map_add, map_add, h, h, h, h, map_add, map_add, map_zero, map_zero]
  abel

theorem evaluation_iterate (f : X → X) (F : Additive A → Additive A)
    (h : ∀ x, e (f x) = F (e x)) (p : X) (n : ℕ) :
    F^[n] (e p) = e (f^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

variable [DecidableEq X] [IsNoetherian ℤ X]
variable (f g : X → X) (hf : AffineIdentity f) (hg : AffineIdentity g)
variable (tests : FibreTests X) (p q : X)

/-- Only operations on the encoded points are used for compilation. -/
def pointJobs :=
  compileGroup (additivePart f hf) (additivePart g hg) tests p q (f 0) (g 0)

theorem pointJobs_hit (F H : Additive A → Additive A)
    (ef : ∀ x, e (f x) = F (e x)) (eg : ∀ x, e (g x) = H (e x)) :
    (∃ n m : ℕ, F^[n] (e p) = H^[m] (e q)) ↔
      ∃ c ∈ pointJobs f g hf hg tests p q, ∃ k l : ℕ, c.problem.Hit k l := by
  have hc := compileGroup_hit (additivePart f hf) (additivePart g hg) tests p q (f 0) (g 0)
  rw [restore, restore] at hc
  refine Iff.trans ?_ hc
  simp only [evaluation_iterate e f F ef, evaluation_iterate e g H eg, e.injective.eq_iff]

end Q472.Abelian
