import CechTorsor
import CechEffective

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000

variable {S A T V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} (F : d.Frame b)

theorem source_eq (g g' : V ⟶ T) (x y : V ⟶ A)
    (h : g ≫ b = x ≫ a) (k : g' ≫ b = y ≫ a) (e : g = g') :
    F.val g x h ≫ D.s = F.val g' y k ≫ D.s := by
  subst g'
  rw [← F.changeLift g x y h k, Atlas.join_s]

variable [Etale a] [Surjective a]

theorem anchor_existsUnique :
    ∃! l : T ⟶ D.U, pullback.fst b a ≫ l =
      F.val (pullback.fst b a) (pullback.snd b a) pullback.condition ≫ D.s := by
  apply etale_desc_existsUnique
  rw [← Category.assoc, ← Category.assoc, F.natural, F.natural]
  exact F.source_eq _ _ _ _ _ _ pullback.condition

def anchor : T ⟶ D.U := F.anchor_existsUnique.exists.choose

theorem anchor_spec :
    pullback.fst b a ≫ F.anchor =
      F.val (pullback.fst b a) (pullback.snd b a) pullback.condition ≫ D.s :=
  F.anchor_existsUnique.exists.choose_spec

theorem anchor_restrict (g : V ⟶ T) (x : V ⟶ A) (h : g ≫ b = x ≫ a) :
    g ≫ F.anchor = F.val g x h ≫ D.s := by
  have e := congrArg (fun r => pullback.lift g x h ≫ r) F.anchor_spec
  try dsimp only at e
  rw [← Category.assoc, pullback.lift_fst, ← Category.assoc, F.natural] at e
  exact e.trans (F.source_eq _ _ _ _ _ _ (pullback.lift_fst ..))

theorem anchor_unique (l : T ⟶ D.U)
    (hl : ∀ {W : Scheme.{u}} (g : W ⟶ T) (x : W ⟶ A) (h : g ≫ b = x ≫ a),
      g ≫ l = F.val g x h ≫ D.s) : l = F.anchor :=
  F.anchor_existsUnique.unique (hl _ _ pullback.condition) F.anchor_spec

@[reassoc] theorem anchor_over : F.anchor ≫ D.p = b := by
  apply (cancel_epi (pullback.fst b a)).mp
  rw [← Category.assoc, F.anchor_spec, Category.assoc, D.over, ← Category.assoc,
    F.target, Category.assoc, d.over, pullback.condition]

end
end Bridge434.Cech.Datum.Frame

