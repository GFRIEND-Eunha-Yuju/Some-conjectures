import CechAll

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech.Datum.Frame
universe u

variable {S A T V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}

theorem fixed_of_arrow [GroupoidLaws D] (z : T ⟶ A) (F : d.Frame (z ≫ a))
    (k : T ⟶ T) (hz : k ≫ z = z)
    (hr : k ≫ F.val (𝟙 T) z (Category.id_comp _) =
      F.val (𝟙 T) z (Category.id_comp _)) :
    F.restrict k (by rw [← Category.assoc, hz]) = F := by
  apply (d.localTrivialization z).injective
  apply Subtype.ext
  change F.val (𝟙 T ≫ k) z _ = F.val (𝟙 T) z (Category.id_comp _)
  have e := (F.natural k (𝟙 T) z (Category.id_comp _)).symm.trans hr
  simpa only [Category.comp_id, Category.id_comp, hz] using e

theorem restrict_injective {b : T ⟶ S} (k : V ⟶ T) [Flat k] [Surjective k] :
    Function.Injective (fun F : d.Frame b => F.restrict k rfl) := by
  intro F G he
  apply Frame.ext
  intro W g x h
  let q := pullback.fst g k
  let j := pullback.snd g k
  have eq : q ≫ g = j ≫ k := pullback.condition
  have hk : j ≫ k ≫ b = (q ≫ x) ≫ a := by
    rw [← Category.assoc, ← eq, Category.assoc, h, Category.assoc]
  have ha := congrArg (fun U : d.Frame (k ≫ b) => U.val j (q ≫ x) hk) he
  dsimp only [restrict] at ha
  have : Epi q := Flat.epi_of_flat_of_surjective q
  apply (cancel_epi q).mp
  rw [F.natural, G.natural]
  simpa only [eq] using ha

#print axioms fixed_of_arrow
#print axioms restrict_injective
end Bridge434.Cech.Datum.Frame
