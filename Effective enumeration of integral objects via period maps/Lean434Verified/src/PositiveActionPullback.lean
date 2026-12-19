import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Positive
noncomputable section
variable {U R X Y Z : Scheme.{0}} (t : R ⟶ U) (a : X ⟶ U)
    {b : Y ⟶ U} {c : Z ⟶ U} (j : Y ⟶ X) (i : Z ⟶ Y)

def actionPullbackMap (hj : j ≫ a = b) : pullback t b ⟶ pullback t a :=
  pullback.lift (pullback.fst t b) (pullback.snd t b ≫ j)
    (by rw [Category.assoc, hj, pullback.condition])

@[reassoc] theorem actionPullbackMap_fst (hj : j ≫ a = b) :
    actionPullbackMap t a j hj ≫ pullback.fst t a = pullback.fst t b :=
  pullback.lift_fst _ _ _

@[reassoc] theorem actionPullbackMap_snd (hj : j ≫ a = b) :
    actionPullbackMap t a j hj ≫ pullback.snd t a = pullback.snd t b ≫ j :=
  pullback.lift_snd _ _ _

theorem actionPullbackMap_square (hj : j ≫ a = b) :
    IsPullback (actionPullbackMap t a j hj) (pullback.snd t b) (pullback.snd t a) j := by
  refine IsPullback.of_right ?_ (actionPullbackMap_snd t a j hj) (IsPullback.of_hasPullback t a)
  rw [actionPullbackMap_fst, hj]
  exact IsPullback.of_hasPullback t b

theorem action_pullback :
    ∃ k : pullback t (j ≫ a) ⟶ pullback t a,
      IsPullback k (pullback.snd t (j ≫ a)) (pullback.snd t a) j ∧
      k ≫ pullback.fst t a = pullback.fst t (j ≫ a) :=
  ⟨actionPullbackMap t a j rfl, actionPullbackMap_square t a j rfl,
    actionPullbackMap_fst t a j rfl⟩

theorem actionPullbackMap_comp (hj : j ≫ a = b) (hi : i ≫ b = c) :
    actionPullbackMap t b i hi ≫ actionPullbackMap t a j hj =
      actionPullbackMap t a (i ≫ j) (show (i ≫ j) ≫ a = c by rw [Category.assoc,hj,hi]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, actionPullbackMap_fst, actionPullbackMap_fst, actionPullbackMap_fst]
  · rw [Category.assoc, actionPullbackMap_snd, actionPullbackMap_snd_assoc,
      actionPullbackMap_snd]

#print axioms action_pullback
#print axioms actionPullbackMap_comp
end
end Positive
