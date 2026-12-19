import CechAction
import CechAnchor
import CechPull

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} (F : d.Frame b) [Etale a] [Surjective a]

theorem canAct_iff (r : T ⟶ D.R) : F.CanAct r ↔ r ≫ D.t = F.anchor := by
  constructor
  · intro h
    apply F.anchor_unique
    intro W g x e
    rw [← Category.assoc, h g x e]
  · intro h W g x e
    rw [Category.assoc, h, F.anchor_restrict g x e]

theorem anchor_pull {c : V ⟶ S} (k : V ⟶ T) (e : k ≫ b = c) :
    (F.restrict k e).anchor = k ≫ F.anchor := by
  symm
  apply anchor_unique
  intro W g x h
  rw [← Category.assoc]
  exact F.anchor_restrict (g ≫ k) x (by rw [Category.assoc, e, h])

variable [GroupoidLaws D]

theorem anchor_act (r : T ⟶ D.R) (hr : F.CanAct r) :
    (F.act r hr).anchor = r ≫ D.s := by
  symm
  apply anchor_unique
  intro W g x h
  dsimp only [act]
  rw [Atlas.join_s, Category.assoc]

theorem restrict_act {c : V ⟶ S} (k : V ⟶ T) (e : k ≫ b = c)
    (r : T ⟶ D.R) (hr : F.CanAct r) :
    (F.act r hr).restrict k e = (F.restrict k e).act (k ≫ r)
      (by rw [canAct_iff, Category.assoc, (F.canAct_iff r).mp hr, anchor_pull]) := by
  apply ext
  intro W g x h
  dsimp only [act, restrict]
  congr 1 <;> exact Category.assoc _ _ _

end
end Bridge434.Cech.Datum.Frame

