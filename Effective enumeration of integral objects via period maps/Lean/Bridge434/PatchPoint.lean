import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.NumberTheory.NumberField.Basic

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem patch_point {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    (P : Patch π) (h : (P.U : Set X).Nonempty) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : X.pt F),
      π.pt x = Sp.pt (algebraMap K F) ∧ x.support ∈ P.U := by
  obtain ⟨y, hy⟩ := h
  let x : X.pt (X.residueField y) := ⟨X.fromSpecResidueField y⟩
  letI : Algebra K (X.residueField y) := (π.pt x).toRingHom.toAlgebra
  refine ⟨X.residueField y, inferInstance, inferInstance, x, (Sp.pt_toRingHom (π.pt x)).symm, ?_⟩
  have he : x.support = y :=
    X.fromSpecResidueField_apply y (IsLocalRing.closedPoint (X.residueField y))
  rw [he]
  exact hy

theorem exists_standard_patch {K : Type} [Field K] {X : Scheme.{0}} [Nonempty X]
    {π : X ⟶ Sp K} (e : ProjectiveEmbedding π) :
    ∃ i : Fin e.n, ((e.patch i).U : Set X).Nonempty := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨j, hj⟩ := PSpace.exists_mem_chart (e.j x)
  obtain ⟨i, rfl⟩ := e.index.surjective j
  exact ⟨i, x, hj⟩

end Q478.External
