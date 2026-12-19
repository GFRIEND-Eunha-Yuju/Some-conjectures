import OAI.NumberTheory.EffectiveVojta.ProjectivePatches
import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Bridge434.Jac

noncomputable section

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  (e : ProjectiveEmbedding π)

def pullLine : X.Line := e.j.lineMap (PSpace.O1 e.ι)

def pullCoords (i : Fin e.n) : X.Raw := e.j.rawMap (PSpace.X (e.index i))

theorem pullCoords_generates : (pullLine e).Generates (pullCoords e) := by
  refine ⟨fun i => (PSpace.generates_pull_X e.j).reg (e.index i), ?_⟩
  intro x
  obtain ⟨j, hj⟩ := (PSpace.generates_pull_X e.j).exists_isUnit x
  obtain ⟨i, rfl⟩ := e.index.surjective j
  exact ⟨i, hj⟩

theorem pullCoords_hasCoords :
    PSpace.HasCoords e.j (fun j => pullCoords e (e.index.symm j)) := by
  simp only [pullCoords, Equiv.apply_symm_apply]
  exact PSpace.hasCoords_pull_X e.j

theorem pullCoords_mem_chart (i : Fin e.n) (x : X) :
    e.j x ∈ PSpace.chart (e.index i) ↔ IsUnit (pullCoords e i x) :=
  (PSpace.hasCoords_pull_X e.j).mem_chart (e.index i) x

end

end Bridge434.Jac
