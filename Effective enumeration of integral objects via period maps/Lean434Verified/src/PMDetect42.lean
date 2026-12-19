import PMNested42

/-! # Detecting zero sections by complex values of stalk coordinates -/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Set Filter Topology TopologicalSpace

set_option autoImplicit false

namespace Positive.Nested42

variable {X : Type} [TopologicalSpace X] [Plots X]
  {M : ModSh.{0,0,0} (HolSheaf X)} {U : Opens X}

/-- A regular section vanishes if all its stalk coordinates have zero complex value
throughout the open set. The values at a single point would not determine its germ. -/
theorem detect_zero (hv : M.VB) (s : M.Raw) (hs : ∀ x ∈ U, M.RegAt x s)
    (hz : ∀ x ∈ U, ∀ l : M x →ₗ[HolSheaf X x] HolSheaf X x, value (l (s x)) = 0) :
    ∀ x ∈ U, s x = 0 := by
  intro x hx
  obtain ⟨J, hJ, V, hV, f, hf, hb⟩ := hv x
  obtain ⟨g, hg, hinv⟩ := (hf.homRegAt hV).exists_inverse (mem_of_superset hV hb)
  have hcoord := RingSh.free_regAt_iff_of_finite.mp (hg.regAt (hs x hx))
  have hzero : g x (s x) = 0 := by
    apply Finsupp.ext
    intro i
    have he : (fun y ↦ value (g y (s y) i)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy
      exact hz y hy ((Finsupp.lapply i).comp (g y))
    exact (HolSheaf.regAt_values (hcoord i)).2.symm.trans
      ((holGerm_congr he).trans ((holGerm_const 0).trans (map_zero _)))
  exact (hinv.self_of_nhds.2 (s x)).symm.trans ((congrArg (f x) hzero).trans (map_zero _))

/-- For a family of regular sections, continuity of the scalar tests suffices for
closedness of the zero locus. No topology on stalks or on raw sections is needed. -/
theorem closed_zero (hv : M.VB) (U : Opens X) {E : Type} [TopologicalSpace E]
    (s : E → M.Raw) (hs : ∀ a, ∀ x ∈ U, M.RegAt x (s a))
    (hc : ∀ x ∈ U, ∀ l : M x →ₗ[HolSheaf X x] HolSheaf X x,
      Continuous (fun a ↦ value (l (s a x)))) :
    IsClosed {a | ∀ x ∈ U, s a x = 0} := by
  have he : {a | ∀ x ∈ U, s a x = 0} =
      ⋂ x, ⋂ (_ : x ∈ U), ⋂ l : M x →ₗ[HolSheaf X x] HolSheaf X x,
        {a | value (l (s a x)) = 0} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h x hx l ↦ by rw [h x hx, map_zero, map_zero], detect_zero hv (s a) (hs a)⟩
  rw [he]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun hx ↦ isClosed_iInter fun l ↦
    isClosed_eq (hc x hx l) continuous_const

end Positive.Nested42
