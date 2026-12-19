import PositiveSpreadDiagram
import PositiveActionPullback

/-!
# Backwards actions over a Cartesian coarse window

The target of an arrow lies over the window. Invariance there lets us lift
its source through the Cartesian square. Global invariance also identifies
the lifted action as a base change of the original backwards map.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Active

variable {S : Scheme.{0}} {D : Atlas S} {X Y Z B : Scheme.{0}}
    {a : X ⟶ D.U} {u : Y ⟶ X} {p : X ⟶ Z} {g : Y ⟶ B} {j : B ⟶ Z}

/-- It suffices to check invariance after pulling the target back to `Y`. -/
theorem backwardsAction_of_local_invariant (pb : IsPullback u g p j)
    (h : pullback D.t a ⟶ X) (hs : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hinv : (actionPullbackMap D.t a u rfl ≫ h) ≫ p =
      (pullback.snd D.t (u ≫ a) ≫ u) ≫ p) :
    ∃ k : pullback D.t (u ≫ a) ⟶ Y, k ≫ g = pullback.snd D.t (u ≫ a) ≫ g ∧
      k ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s ∧
      k ≫ u = actionPullbackMap D.t a u rfl ≫ h := by
  have w : (actionPullbackMap D.t a u rfl ≫ h) ≫ p =
      (pullback.snd D.t (u ≫ a) ≫ g) ≫ j := by
    rw [hinv, Category.assoc, pb.w, Category.assoc]
  refine ⟨pb.lift _ _ w, pb.lift_snd .., ?_, pb.lift_fst ..⟩
  rw [← Category.assoc, IsPullback.lift_fst, Category.assoc, hs, actionPullbackMap_fst_assoc]

/-- Window-local invariance and the source equation give the required action. -/
theorem hasAction_of_cartesian_of_local_invariant (pb : IsPullback u g p j)
    (h : pullback D.t a ⟶ X) (hs : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hinv : (actionPullbackMap D.t a u rfl ≫ h) ≫ p =
      (pullback.snd D.t (u ≫ a) ≫ u) ≫ p) :
    HasAction D (u ≫ a) g := by
  obtain ⟨k, hg, ha, _⟩ := backwardsAction_of_local_invariant pb h hs hinv
  exact ⟨k, hg, ha⟩

/-- For an invariant coarse map the square on backwards maps is Cartesian too. -/
theorem backwardsAction_of_cartesian (pb : IsPullback u g p j)
    (h : pullback D.t a ⟶ X) (hs : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hinv : h ≫ p = pullback.snd D.t a ≫ p) :
    ∃ k : pullback D.t (u ≫ a) ⟶ Y, k ≫ g = pullback.snd D.t (u ≫ a) ≫ g ∧
      k ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s ∧
      IsPullback (actionPullbackMap D.t a u rfl) k h u := by
  obtain ⟨k, hg, ha, hu⟩ := backwardsAction_of_local_invariant pb h hs (by
    rw [Category.assoc, hinv, ← Category.assoc, actionPullbackMap_snd])
  refine ⟨k, hg, ha, IsPullback.of_bot ?_ hu.symm pb⟩
  rw [hg, hinv]
  exact (actionPullbackMap_square D.t a u rfl).paste_vert pb

/-- Restrict `HasAction` along any Cartesian square, including a coarse open. -/
theorem hasAction_of_cartesian (pb : IsPullback u g p j) (ha : HasAction D a p) :
    HasAction D (u ≫ a) g := by
  obtain ⟨h, hinv, hs⟩ := ha
  obtain ⟨k, hg, hu, _⟩ := backwardsAction_of_cartesian pb h hs hinv
  exact ⟨k, hg, hu⟩

/-- A chosen étale backwards map remains étale on the coarse window. -/
theorem etaleAction_of_cartesian (pb : IsPullback u g p j)
    (h : pullback D.t a ⟶ X) (het : Etale h)
    (hs : h ≫ a = pullback.fst D.t a ≫ D.s) (hinv : h ≫ p = pullback.snd D.t a ≫ p) :
    ∃ k : pullback D.t (u ≫ a) ⟶ Y, Etale k ∧
      k ≫ g = pullback.snd D.t (u ≫ a) ≫ g ∧ k ≫ u ≫ a = pullback.fst D.t (u ≫ a) ≫ D.s := by
  obtain ⟨k, hg, hu, sq⟩ := backwardsAction_of_cartesian pb h hs hinv
  exact ⟨k, MorphismProperty.of_isPullback (P := @Etale) sq het, hg, hu⟩

/-- If the coarse map factors through the atlas, invariance only has to be
checked on its two legs. No base equation or étaleness of `h` is needed. -/
theorem hasAction_of_cartesian_of_atlas {q : D.U ⟶ Z} (pb : IsPullback u g (a ≫ q) j)
    (h : pullback D.t a ⟶ X) (hs : h ≫ a = pullback.fst D.t a ≫ D.s)
    (hinv : D.s ≫ q = D.t ≫ q) : HasAction D (u ≫ a) g := by
  refine hasAction_of_cartesian pb ⟨h, ?_, hs⟩
  rw [← Category.assoc, hs, Category.assoc, hinv, ← Category.assoc, pullback.condition,
    Category.assoc]

section Normalized

variable {W P : Scheme.{0}} {n : X ⟶ W} {b : W ⟶ D.U} {π : W ⟶ P}

/-- Use the very witness in the last hypothesis of `ChartStep`. The normalization
map `n` can be arbitrary. The conclusion is associated as in `ChartData`. -/
theorem hasAction_of_cartesian_of_normalized (pb : IsPullback u g p j)
    (he : ∃ h : pullback D.t (n ≫ b) ⟶ X, Etale h ∧
      h ≫ n ≫ π = pullback.snd D.t (n ≫ b) ≫ n ≫ π ∧
      h ≫ n ≫ b = pullback.fst D.t (n ≫ b) ≫ D.s)
    (hinv : he.choose ≫ p = pullback.snd D.t (n ≫ b) ≫ p) :
    HasAction D ((u ≫ n) ≫ b) g := by
  rw [Category.assoc]
  exact hasAction_of_cartesian pb ⟨he.choose, hinv, he.choose_spec.2.2⟩

/-- A monic chart graph forces every lift preserving the base and the source
to lie over the original backwards action. Thus a coarse map pulled back
from the chart only needs an invariance proof on the chart itself. -/
theorem hasAction_of_cartesian_of_chart {q : W ⟶ Z} [Mono (prod.lift π b)]
    (pb : IsPullback u g (n ≫ q) j) (hx : HasAction D b π)
    (hn : HasAction D (n ≫ b) (n ≫ π))
    (hinv : hx.choose ≫ q = pullback.snd D.t b ≫ q) :
    HasAction D ((u ≫ n) ≫ b) g := by
  obtain ⟨h, hπ, hs⟩ := hn
  have compat : h ≫ n = actionPullbackMap D.t b n rfl ≫ hx.choose := by
    apply (cancel_mono (prod.lift π b)).mp
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, hπ, hx.choose_spec.1,
        actionPullbackMap_snd_assoc]
    · simp only [Category.assoc, prod.lift_snd, hs, hx.choose_spec.2,
        actionPullbackMap_fst_assoc]
  rw [Category.assoc]
  refine hasAction_of_cartesian pb ⟨h, ?_, hs⟩
  rw [← Category.assoc, compat, Category.assoc, hinv, actionPullbackMap_snd_assoc]

end Normalized

#print axioms hasAction_of_cartesian
#print axioms hasAction_of_cartesian_of_local_invariant
#print axioms backwardsAction_of_cartesian
#print axioms etaleAction_of_cartesian
#print axioms hasAction_of_cartesian_of_atlas
#print axioms hasAction_of_cartesian_of_normalized
#print axioms hasAction_of_cartesian_of_chart

end Positive.Active
