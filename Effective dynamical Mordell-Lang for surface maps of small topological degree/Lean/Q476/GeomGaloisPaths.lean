import Q476.AlgoBaseChange
import Q476.AlgoEmbedding

/-! The normalized points, chart choices and finite legal paths defined
over K are stable under K-automorphisms of the overfield. -/

namespace Q476.GeomGaloisPaths

open Algo

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}

theorem map_coeffs (σ : L ≃ₐ[K] L) (p : PolyExpr (Fin d) K) :
    (p.mapCoeffs (algebraMap K L)).mapCoeffs σ.toRingEquiv.toRingHom =
      p.mapCoeffs (algebraMap K L) := by
  induction p <;> simp only [PolyExpr.mapCoeffs, *]
  exact congrArg PolyExpr.const (σ.commutes _)

theorem map_charts (σ : L ≃ₐ[K] L) (charts : List (Fin d → PolyExpr (Fin d) K)) :
    (charts.map (mapChart (algebraMap K L))).map (mapChart σ.toRingEquiv.toRingHom) =
      charts.map (mapChart (algebraMap K L)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c _
  exact funext fun j => map_coeffs σ (c j)

theorem holds (σ : L ≃ₐ[K] L) (S : DNF (Fin d) K) (x : Fin d → L) :
    DNF.Holds (DNF.baseChange (algebraMap K L) S) (σ ∘ x) ↔
      DNF.Holds (DNF.baseChange (algebraMap K L) S) x := by
  have fixed : DNF.baseChange σ.toRingEquiv.toRingHom (DNF.baseChange (algebraMap K L) S) =
      DNF.baseChange (algebraMap K L) S := by
    simp only [DNF.baseChange, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Clause.baseChange, Function.comp_def, List.map_map, map_coeffs]
    <;> rfl
  have h := DNF.holds_baseChange_map σ.toRingEquiv.toRingHom
    (DNF.baseChange (algebraMap K L) S) x
  rw [fixed] at h
  exact h

theorem run [DecidableEq L] (σ : L ≃ₐ[K] L) (charts : List (Fin d → PolyExpr (Fin d) K))
    (k : ℕ) (x y : NormalPoint L d)
    (h : partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) k x = some y) :
    partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) k
      (mapNormal σ.toRingEquiv.toRingHom x) = some (mapNormal σ.toRingEquiv.toRingHom y) := by
  have he := partialIterate_map σ.toRingEquiv.toRingHom
    (charts.map (mapChart (algebraMap K L))) k x
  rw [map_charts, h] at he
  exact he

end Q476.GeomGaloisPaths
