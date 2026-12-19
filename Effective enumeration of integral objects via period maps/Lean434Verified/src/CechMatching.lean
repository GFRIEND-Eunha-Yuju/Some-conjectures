import CechSheaf

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T P : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} {p : P ⟶ T} (F : d.Frame (p ≫ b))

theorem matching_iff : F.Matching ↔
    F.restrict (pullback.fst p p) rfl =
      F.restrict (pullback.snd p p) (by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]) := by
  constructor
  · intro m
    apply Frame.ext
    intro V g x h
    dsimp only [restrict]
    apply m
    rw [Category.assoc, pullback.condition, Category.assoc]
  · intro he V i j x hi hj e
    have hk : pullback.lift i j e ≫ pullback.fst p p ≫ p ≫ b = x ≫ a := by
      rw [← Category.assoc, pullback.lift_fst, hi]
    have hv := congrArg (fun G : d.Frame (pullback.fst p p ≫ p ≫ b) =>
      G.val (pullback.lift i j e) x hk) he
    simpa only [restrict, pullback.lift_fst, pullback.lift_snd] using hv

theorem matching_of_restrict (G : d.Frame b) (q : P ⟶ T) :
    (G.restrict q rfl).Matching := by
  intro V i j x hi hj e
  dsimp only [restrict]
  congr 1 <;> exact e

end
end Bridge434.Cech.Datum.Frame
