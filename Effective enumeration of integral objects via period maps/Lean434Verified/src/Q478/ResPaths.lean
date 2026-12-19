import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace Q478.Res

/- Interpret the groupoids as fundamental groupoids of the inverse image
of the neighbourhood, the resolution and the original space. Takayama's
injectivity and contractibility of the projected loops are external inputs. -/
variable {U Y X : Type*} [Groupoid U] [Groupoid Y] [Groupoid X]
  (incl : U ⥤ Y) (projection : Y ⥤ X)
  (injective : ∀ y : Y, Function.Injective
    (fun p : y ⟶ y => projection.map p))
  (contract : ∀ (u : U) (p : u ⟶ u),
    projection.map (incl.map p) = 𝟙 (projection.obj (incl.obj u)))

include projection injective contract

theorem loop_trivial (u : U) (p : u ⟶ u) :
    incl.map p = 𝟙 (incl.obj u) := by
  apply injective (incl.obj u)
  exact (contract u p).trans (projection.map_id (incl.obj u)).symm

theorem path_independence {u v : U} (p q : u ⟶ v) :
    incl.map p = incl.map q := by
  have h := loop_trivial incl projection injective contract u (p ≫ inv q)
  calc
    incl.map p = incl.map ((p ≫ inv q) ≫ q) := by simp
    _ = incl.map q := by rw [incl.map_comp, h, Category.id_comp]

/-- Transport of germs is assumed functorial on global homotopy classes.
The conclusion gives a parallel section with prescribed initial germ. -/
theorem single_valued_continuation (G : Y ⥤ Type*) (base : U)
    (reachable : ∀ v : U, Nonempty (base ⟶ v)) (initial : G.obj (incl.obj base)) :
    ∃ s : ∀ v : U, G.obj (incl.obj v), s base = initial ∧
      ∀ (u v : U) (p : u ⟶ v), G.map (incl.map p) (s u) = s v := by
  let path := fun v => Classical.choice (reachable v)
  refine ⟨fun v => G.map (incl.map (path v)) initial, ?_, ?_⟩
  · simp [loop_trivial incl projection injective contract base (path base)]
  · intro u v p
    have h := path_independence incl projection injective contract (path u ≫ p) (path v)
    simp only [← h, incl.map_comp, G.map_comp, types_comp_apply]

end Q478.Res
