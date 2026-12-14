import Mathlib
import Q476.GrowthGenerators
import Q476.GrowthFactor
import Q476.GrowthLattice
import Q476.GrowthMatrixSearch
import Q476.GrowthIdealData

/-! The only lattice data are the coordinates of products of each input
    coordinate with each element of one fixed integral basis. -/

namespace Q476.Growth

open NumberField

variable {K : Type*} [Field K] [NumberField K] {r d : ℕ}

theorem coordinate_presentation (b : Module.Basis (Fin r) ℤ (𝓞 K))
    {y : Fin d → 𝓞 K} (hy : y ≠ 0) :
    ∃ A, SquarePresentation
      (b.toMatrix (fun ik : Fin d × Fin r => y ik.1 * b ik.2)) A ∧ IdealMatrix y A := by
  let I := Ideal.span (Set.range y)
  let basis : Module.Basis (Fin r) ℤ I := Ideal.selfBasis b I (coordinate_ideal_ne_bot hy)
  let generators := fun ik : Fin d × Fin r => y ik.1 * b ik.2
  let columns := fun j : Fin r => (basis j : 𝓞 K)
  have forward : ∃ P : Matrix (Fin d × Fin r) (Fin r) ℤ,
      b.toMatrix generators * P = b.toMatrix columns := by
    apply (matrix_factor_iff b generators columns).mpr
    intro j
    exact (ideal_generators y b (columns j)).mp (basis j).property
  have backward : ∃ Q : Matrix (Fin r) (Fin d × Fin r) ℤ,
      b.toMatrix columns * Q = b.toMatrix generators := by
    apply (matrix_factor_iff b columns generators).mpr
    intro ik
    have member : generators ik ∈ I := by
      rw [show generators ik = b ik.2 * y ik.1 from mul_comm _ _]
      exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self ik.1))
    let z : I := ⟨generators ik, member⟩
    refine ⟨fun j => basis.repr z j, ?_⟩
    let inclusion : I →+ 𝓞 K := I.subtype.toAddMonoidHom
    calc
      _ = ∑ j, inclusion (basis.repr z j • basis j) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (map_zsmul inclusion (basis.repr z j) (basis j)).symm
      _ = inclusion (∑ j, basis.repr z j • basis j) := (map_sum inclusion _ _).symm
      _ = generators ik := congrArg inclusion (basis.sum_repr z)
  obtain ⟨P, hp⟩ := forward
  obtain ⟨Q, hq⟩ := backward
  exact ⟨b.toMatrix columns, ⟨P, Q, hp, hq⟩, b, basis, rfl⟩

/-- The restricted search stops for every nonzero tuple. -/
theorem generator_matrix_halts (b : Module.Basis (Fin r) ℤ (𝓞 K))
    {y : Fin d → 𝓞 K} (hy : y ≠ 0)
    {G : Matrix (Fin r) (Fin d × Fin r) ℤ}
    (hG : G = b.toMatrix (fun ik : Fin d × Fin r => y ik.1 * b ik.2)) :
    ∃ A, SquarePresentation G A := by
  obtain ⟨A, hA, _⟩ := coordinate_presentation b hy
  exact ⟨A, hG.symm ▸ hA⟩

theorem searched_norm_correct (b : Module.Basis (Fin r) ℤ (𝓞 K))
    {y : Fin d → 𝓞 K} (hy : y ≠ 0)
    {G : Matrix (Fin r) (Fin d × Fin r) ℤ}
    (hG : G = b.toMatrix (fun ik : Fin d × Fin r => y ik.1 * b ik.2))
    (halt : ∃ A, SquarePresentation G A) :
    normFromMatrix (searchSquare G halt).val = (Ideal.span (Set.range y)).absNorm := by
  obtain ⟨A, hA, ideal⟩ := coordinate_presentation b hy
  rw [← hG] at hA
  refine Eq.trans ?_ (normFromMatrix_eq ideal)
  exact natAbs_det_of_generators (G := G) (A := (searchSquare G halt).val)
    (B := A) (searchSquare G halt).property hA

end Q476.Growth
