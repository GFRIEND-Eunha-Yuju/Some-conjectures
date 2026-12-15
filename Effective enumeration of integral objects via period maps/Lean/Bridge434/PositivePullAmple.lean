import JacPull
import BigRaw
import PositiveTargetConditions
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta Bridge434.Jac

namespace Positive

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}

theorem pullLine_ample (e : ProjectiveEmbedding π) : (pullLine e).IsAmple := by
  have : Finite e.ι := Finite.of_surjective e.index e.index.surjective
  have : IsAffineHom e.j := by
    apply isAffineHom_of_forall_exists_isAffineOpen
    intro x
    obtain ⟨i, hi⟩ := PSpace.exists_mem_chart x
    obtain ⟨j, rfl⟩ := e.index.surjective i
    exact ⟨_, hi, PSpace.isAffineOpen_chart (e.index j), (e.patch j).aff⟩
  exact (PSpace.isAmple_O1 e.ι).pull_affine e.j

open OAI.NumberTheory.Vojta.Geometry

theorem nonzero_section_of_eff [CharZero K] [IsIntegral X] (π : X ⟶ Sp K)
    [IsProper π] (L : X.Line) (hEff : Eff L) : ∃ s : Γ(Bridge.sheaf L, ⊤), s ≠ 0 := by
  letI := globalModule π L
  have h : 0 < Module.finrank K Γ(Bridge.sheaf L, ⊤) := (volumeSpec π L).eff.mp hEff
  have : Nontrivial Γ(Bridge.sheaf L, ⊤) := Module.nontrivial_of_finrank_pos h
  exact exists_ne 0

theorem hasSection_of_eff {M : IntermediateField ℚ ℂ} [IsIntegral X]
    {π : X ⟶ Sp M} [IsProper π] [Smooth π] (e : ProjectiveEmbedding π)
    {m : ℕ} (hm : 0 < m) (hEff : Eff (canonical π ^ m / pullLine e)) : HasSection π := by
  exact ⟨pullLine e, pullLine_ample e, m, hm, nonzero_section_of_eff π _ hEff⟩

#print axioms hasSection_of_eff
#print axioms pullLine_ample
end Positive

