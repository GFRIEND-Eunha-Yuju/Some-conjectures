import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations
import OAI.NumberTheory.EffectiveVojta.HeightRecipes

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000

def guardedRecipe (ps : List (List Poly)) : Recipe :=
  ps.flatMap fun p => p.map fun q => ((0 : ℕ), ([] : List Poly), [q], p)

open Primrec in
theorem guardedRecipe_primrec : Primrec guardedRecipe := by
  have h : Primrec (fun p : List Poly =>
      p.map fun q => ((0 : ℕ), ([] : List Poly), [q], p)) :=
    Primrec.id.list_map (.mk ((const 0).pair
      ((const []).pair ((list_cons.comp snd (const [])).pair fst))))
  exact Primrec.id.list_flatMap (.mk (h.comp snd))

noncomputable def guardedHeight (c : List (List Poly) × List Poly) : HeightCode :=
  (guardedRecipe c.1, Recipe.literal [] c.2)

theorem guardedHeight_primrec : Primrec guardedHeight :=
  (guardedRecipe_primrec.comp Primrec.fst).pair
    (Recipe.primrec_literal.comp (Primrec.const []) Primrec.snd)

#print axioms guardedRecipe_primrec
#print axioms guardedHeight_primrec

end Q478.External
