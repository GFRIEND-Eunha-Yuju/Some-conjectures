import CechGeneric
import CechPull

open AlgebraicGeometry CategoryTheory Limits

namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 2400000
variable {S A T X V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {f : X ⟶ S}
  {d : GenericDatum D f a} {e : Datum D a} {b : T ⟶ X}

def GenericDatum.Frame.restrict (F : d.Frame b) (k : V ⟶ T) : d.Frame (k ≫ b) where
  val g x h := F.val (g ≫ k) x (by simpa only [Category.assoc] using h)
  target g x h := F.target _ _ _
  natural l g x h := by
    rw [F.natural]
    congr 1
  changeLift g x y h j := by
    obtain ⟨p, hp⟩ := F.changeLift (g ≫ k) x y
      (by simpa only [Category.assoc] using h) (by simpa only [Category.assoc] using j)
    have eq : (g ≫ k) ≫ b = g ≫ k ≫ b := Category.assoc _ _ _
    have ht : d.transition ((g ≫ k) ≫ b) x y
        (by simpa only [Category.assoc] using h) (by simpa only [Category.assoc] using j) =
      d.transition (g ≫ k ≫ b) x y
        (by simpa only [Category.assoc] using h) (by simpa only [Category.assoc] using j) := by
      congr 1 <;> exact eq
    rw [← ht]
    exact ⟨p, hp⟩

theorem genericEquiv_natural (ho : e.obj = d.obj)
    (he : pullback.snd f (base a) ≫ e.arrow = d.arrow)
    (k : V ⟶ T) (F : e.Frame (b ≫ f)) :
    (genericEquiv d e ho he b F).restrict k =
      genericEquiv d e ho he (k ≫ b) (F.restrict k (Category.assoc k b f).symm) := rfl

#print axioms genericEquiv_natural
end
end Bridge434.Cech

