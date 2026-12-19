import CechTorsor

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech.Datum.Frame
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T V W : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S} (F : d.Frame b)

def restrict {c : V ⟶ S} (k : V ⟶ T) (e : k ≫ b = c) : d.Frame c where
  val g x h := F.val (g ≫ k) x (by rw [Category.assoc, e, h])
  target g x h := F.target _ _ _
  natural l g x h := by
    rw [F.natural]
    congr 1
  changeLift g x y h j := F.changeLift (g ≫ k) x y (by rw [Category.assoc, e, h]) (by rw [Category.assoc, e, j])

@[simp] theorem restrict_id : F.restrict (𝟙 T) (Category.id_comp b) = F := by
  apply Frame.ext
  intro U g x h
  dsimp only [restrict]
  congr 1

theorem restrict_comp {c : V ⟶ S} {e : W ⟶ S} (k : V ⟶ T) (l : W ⟶ V)
    (hk : k ≫ b = c) (hl : l ≫ c = e) :
    (F.restrict k hk).restrict l hl =
      F.restrict (l ≫ k) (by rw [Category.assoc, hk, hl]) := by
  apply Frame.ext
  intro U g x h
  dsimp only [restrict]
  congr 1

end
end Bridge434.Cech.Datum.Frame




