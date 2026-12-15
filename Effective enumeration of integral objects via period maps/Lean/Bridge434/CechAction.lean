import CechTorsor

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} (F : d.Frame b)

def CanAct (r : T ⟶ D.R) : Prop :=
  ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a),
    (g ≫ r) ≫ D.t = F.val g x h ≫ D.s

variable [GroupoidLaws D]

def act (r : T ⟶ D.R) (hr : F.CanAct r) : d.Frame b where
  val g x h := D.join (g ≫ r) (F.val g x h) (hr g x h)
  target g x h := by rw [Atlas.join_t, F.target]
  natural k g x h := by
    rw [D.pre_join]
    apply join_congr (D := D)
    · exact (Category.assoc k g r).symm
    · exact F.natural k g x h
  changeLift g x y h j := by
    rw [GroupoidLaws.assoc]
    congr 1 <;> exact F.changeLift g x y h j

theorem act_unit (z : T ⟶ D.U)
    (hz : ∀ {V : Scheme.{u}} (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a),
      g ≫ z = F.val g x h ≫ D.s) :
    F.act (z ≫ D.unit) (by
      intro V g x h
      rw [Category.assoc, Category.assoc, D.unit_t, Category.comp_id, hz g x h]) = F := by
  apply Frame.ext
  intro V g x h
  dsimp only [act]
  refine Eq.trans ?_ (GroupoidLaws.left (D := D) (F.val g x h))
  congr 1
  rw [← Category.assoc, hz g x h, Category.assoc]

theorem act_comp (r s : T ⟶ D.R) (hr : F.CanAct r) (hs : s ≫ D.t = r ≫ D.s) :
    (F.act r hr).act s (by
      intro V g x h
      dsimp only [act]
      rw [Atlas.join_s, Category.assoc, hs, Category.assoc]) =
    F.act (D.join s r hs) (by
      intro V g x h
      rw [Category.assoc, Atlas.join_t, ← Category.assoc]
      exact hr g x h) := by
  apply Frame.ext
  intro V g x h
  dsimp only [act]
  symm
  refine Eq.trans ?_ (GroupoidLaws.assoc (D := D) (g ≫ s) (g ≫ r) (F.val g x h)
    (by rw [Category.assoc, hs, Category.assoc]) (hr g x h))
  congr 1 <;> exact D.pre_join g s r hs

end
end Bridge434.Cech.Datum.Frame


