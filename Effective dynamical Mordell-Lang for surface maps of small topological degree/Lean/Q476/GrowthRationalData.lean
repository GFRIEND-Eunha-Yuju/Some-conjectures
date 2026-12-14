import Q476.GrowthSearchBasis
import Q476.GrowthRefine
import Q476.GrowthField

/-! Arithmetic data for projective heights from any rational basis. -/

namespace Q476.Growth.RationalTable

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- Combine the certified integral basis and the computed conjugate grid.
    Neither the basis of the integer ring nor the complex embeddings occur
    among the inputs to the algorithm. -/
def fieldData (t : RationalTable K) : FieldData K :=
  let u := t.integerTable
  let g := findGrid t u
  { rank := t.rank
    rank_eq := t.rank_eq
    den := fun x => (u.fraction x).1
    num := fun x => u.combine (u.fraction x).2
    positive := fun x => (u.fraction_spec x).1
    fraction := fun x => (u.fraction_spec x).2
    table := u.table
    encode := u.coordinates
    realPart := fun i j => (g.evaluation i j).re
    imagPart := fun i j => (g.evaluation i j).im
    correct := by
      obtain ⟨b, table⟩ := u.valid
      obtain ⟨e, he⟩ := g.evaluation_correct
      have values (i : Fin t.rank) (j : Fin u.rank) :
          (g.evaluation i j).Encloses (e i (b j : K)) := by
        rw [← table j]
        exact he i j
      exact ⟨b, e, table, u.coordinates_spec b table,
        fun i j => (values i j).1, fun i j => (values i j).2⟩ }

end Q476.Growth.RationalTable
