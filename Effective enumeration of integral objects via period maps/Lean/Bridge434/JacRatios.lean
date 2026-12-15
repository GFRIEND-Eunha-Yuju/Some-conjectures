import JacPull

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open Filter Topology

namespace Bridge434.Jac

variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  (e : ProjectiveEmbedding π)

theorem pullCoords_ratio (i j : Fin e.n) (x : X) (hx : x ∈ e.stdOpen i) :
    pullCoords e j x = pullCoords e i x * e.ratio i j x := by
  have hi : e.j x ∈ PSpace.chart (e.index i) := hx
  rw [ProjectiveEmbedding.ratio, Scheme.Hom.rawMap_apply]
  simp only [Scheme.rawOf, dif_pos hi]
  exact ((PSpace.hasCoords_pull_X e.j).mul_germ_ratio (e.index i) (e.index j) x hi).symm

theorem pullCoords_ratios_at (i : Fin e.n) (x : X) (hx : x ∈ e.stdOpen i) :
    (pullLine e).RegAt x (pullCoords e i) ∧ IsUnit (pullCoords e i x) ∧
    e.ratio i i x = 1 ∧ (∀ j, X.RegAt x (e.ratio i j)) ∧
    (∀ᶠ y in 𝓝 x, ∀ j, pullCoords e j y = pullCoords e i y * e.ratio i j y) := by
  have hi := (pullCoords_mem_chart e i x).mp hx
  refine ⟨(pullCoords_generates e).reg i x, hi, ?_, fun j => e.reg_ratio i j x hx, ?_⟩
  · apply hi.mul_right_inj.mp
    rw [mul_one]
    exact (pullCoords_ratio e i i x hx).symm
  · filter_upwards [(e.stdOpen i).isOpen.mem_nhds hx] with y hy
    exact fun j => pullCoords_ratio e i j y hy

theorem exists_pullCoords_ratios (x : X) :
    ∃ i : Fin e.n, x ∈ e.stdOpen i ∧
      (pullLine e).RegAt x (pullCoords e i) ∧ IsUnit (pullCoords e i x) ∧
      e.ratio i i x = 1 ∧ (∀ j, X.RegAt x (e.ratio i j)) ∧
      (∀ᶠ y in 𝓝 x, ∀ j, pullCoords e j y = pullCoords e i y * e.ratio i j y) := by
  obtain ⟨i, hi⟩ := (pullCoords_generates e).exists_isUnit x
  have hx : x ∈ e.stdOpen i := (pullCoords_mem_chart e i x).mpr hi
  exact ⟨i, hx, pullCoords_ratios_at e i x hx⟩

end Bridge434.Jac
