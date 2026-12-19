import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Q478.Desc

theorem splitJoin_finite (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    {ι : Type*} [Finite ι] (E : ι → IntermediateField K Ω)
    [∀ i, FiniteDimensional K ↥(E i)] :
    FiniteDimensional K ↥(⨆ i, E i) :=
  IntermediateField.finiteDimensional_iSup_of_finite (t := E)

end Q478.Desc
