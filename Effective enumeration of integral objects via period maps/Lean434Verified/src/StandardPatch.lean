import OAI.NumberTheory.EffectiveVojta.SolverTheorems
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Q478.External

private theorem ratio_formula {ι : Type} (i j : ι) :
    PSpace.coordinateRatio i j = ⟨PSpace.chart i, PSpace.ratio i j⟩ :=
  (eq_of_heq (Sigma.mk.inj (PSpace.chart_ratio_eq_proj i j)).2).symm

private theorem projective_coordinates_iff {ι F : Type} [Field F]
    (x : (PSpace ι).pt F) (v : ι → F) :
    PSpace.HasCoordinates x v ↔ PSpace.Rep x v := by
  unfold PSpace.HasCoordinates
  simp only [ratio_formula]
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu, ?_⟩
    intro T _ _ f i hi j
    rw [hi.normVec_def]
    exact h f i j hi
  · intro h
    refine ⟨h.unimod, ?_⟩
    intro T _ _ f i j hi
    have hc : PSpace.InChart (x.map f) i := hi
    have hv := h.on_chart f i hc j
    rw [hc.normVec_def] at hv
    exact hv

variable {K F : Type} [Field K] [Field F] {X : Scheme.{0}} {π : X ⟶ Sp K}
    {e : ProjectiveEmbedding π} {x : X.pt F} {u : Fin e.n → F} {i : Fin e.n}

theorem standard_coordinates_iff : e.HasCoordinates x u ↔ e.Rep x u :=
  projective_coordinates_iff _ _

theorem standard_mem_iff (hu : e.HasCoordinates x u) (i : Fin e.n) :
    x.support ∈ (e.patch i).U ↔ u i ≠ 0 :=
  ((standard_coordinates_iff.mp hu).mem_patch_iff i).trans isUnit_iff_ne_zero

theorem standard_coord (hu : e.HasCoordinates x u) (hx : x.support ∈ (e.patch i).U) :
    (e.patch i).coord x = (List.ofFn u).map (fun a => a / u i) := by
  rw [Patch.coord, List.map_ofFn]
  apply congrArg (List.ofFn (n := e.n))
  funext j
  change (e.patch i).ev x j = u j / u i
  apply (eq_div_iff ((standard_mem_iff hu i).mp hx)).mpr
  rw [mul_comm]
  exact (standard_coordinates_iff.mp hu).mul_patch_ev hx j

theorem standard_normalized (hx : x.support ∈ (e.patch i).U) :
    ∃ u, e.HasCoordinates x u ∧ List.ofFn u = (e.patch i).coord x ∧ u i = 1 :=
  ⟨(e.patch i).ev x, standard_coordinates_iff.mpr (ProjectiveEmbedding.rep_patch hx),
    rfl, ProjectiveEmbedding.patch_ev_self hx⟩

end Q478.External
