import Q474.Geometry.GaussParameter
import Q474.Geometry.Transcendence
import Q474.Geometry.TranscendentalDerivation

/-! Generic finiteness of the logarithmic Gauss map via trace and residue. -/

namespace Q474.Geometry

variable {K G F κ ι : Type*} [Field K] [Field G] [Field F]
  [CharZero K] [CharZero G] [CharZero F]
  [Algebra K G] [Algebra K F] [Algebra G F] [IsScalarTower K G F]
  [Fintype ι] [Fintype κ]

set_option maxHeartbeats 1500000 in
/-- If the torus stabilizer is finite, a field containing the entries
of the logarithmic Gauss chart has algebraic function-field extension.
The input rows are actual derivations. -/
theorem logarithmic_gauss_algebraic
    (x : κ → F) (hx : ∀ i, x i ≠ 0)
    (hgen : IntermediateField.adjoin G (Set.range x) = ⊤)
    (hfin : NoEulerDirection (genericEquations K x))
    (B : ι → Derivation K F F) (a : ι → κ → G)
    (rows : ∀ l i, B l (x i) / x i = algebraMap G F (a l i))
    (j : ι → κ)
    (spanRows : ∀ T : Derivation K F F, ∀ i, T (x i) / x i =
      ∑ l, algebraMap G F (a l i) * (T (x (j l)) / x (j l))) :
    Algebra.IsAlgebraic G F := by
  by_contra nonalg
  obtain ⟨i₀, L, ht, hf⟩ := exists_transcendental_coordinate x hgen nonalg
  let _ : Algebra K L := ((algebraMap G L).comp (algebraMap K G)).toAlgebra
  have : IsScalarTower K L F := .of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K G F z]
    exact IsScalarTower.algebraMap_apply G L F (algebraMap K G z)
  let _ : Module.Finite (IntermediateField.adjoin L ({x i₀} : Set F)) F := hf
  obtain ⟨d, hd⟩ := exists_derivation_adjoin_transcendental L (x i₀) ht
  refine gauss_parameter_impossible x hx hfin B
    (fun l i => algebraMap G L (a l i)) ?_ j ?_ i₀ ht d hd
  · intro l i
    rw [← IsScalarTower.algebraMap_apply G L F]
    exact rows l i
  · intro T i
    simp only [← IsScalarTower.algebraMap_apply G L F]
    exact spanRows T i

end Q474.Geometry
