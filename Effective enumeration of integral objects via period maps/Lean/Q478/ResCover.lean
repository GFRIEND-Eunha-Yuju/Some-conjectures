import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Analytic.Uniqueness

open Set Filter
open scoped Topology

namespace Q478.Res

/-- The family consists of all allowed translates of the second lift. -/
theorem exists_chart_translate {X Y G : Type*} [TopologicalSpace X]
    [BaireSpace X] [Nonempty X] [TopologicalSpace Y] [T2Space Y] [Countable G]
    (f : X → Y) (g : G → X → Y) (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (cover : ∀ x, ∃ i, f x = g i x)
    (identity : ∀ i, (interior {x | f x = g i x}).Nonempty → f = g i) :
    ∃ i, f = g i := by
  have closed : ∀ i, IsClosed {x | f x = g i x} := fun i => isClosed_eq hf (hg i)
  have whole : (⋃ i, {x | f x = g i x}) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (cover x)
  obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed closed whole
  exact ⟨i, identity i hi⟩

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {U : Set E}

/-- Analytic coordinate model on an open overlap. -/
theorem analytic_chart_translate {G : Type*} [Countable G] [BaireSpace U]
    (hU : IsOpen U) (hc : IsConnected U)
    {f : E → F} {g : G → E → F}
    (hf : AnalyticOnNhd 𝕜 f U) (hg : ∀ i, AnalyticOnNhd 𝕜 (g i) U)
    (cover : ∀ x ∈ U, ∃ i, f x = g i x) : ∃ i, EqOn f (g i) U := by
  let : Nonempty U := hc.nonempty.to_subtype
  have h : ∃ i, U.domRestrict f = U.domRestrict (g i) := by
    refine exists_chart_translate (U.domRestrict f) (fun i => U.domRestrict (g i))
      (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
      (fun i => continuousOn_iff_continuous_domRestrict.mp (hg i).continuousOn)
      (fun x => cover x x.property) ?_
    rintro i ⟨x, hx⟩
    have he : f =ᶠ[𝓝 (x : E)] g i := by
      have ho := hU.isOpenMap_subtype_val _ (isOpen_interior
        (s := {y : U | f y = g i y}))
      filter_upwards [ho.mem_nhds ⟨x, hx, rfl⟩] with y hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact (show interior {y : U | f y = g i y} ⊆ {y : U | f y = g i y} from interior_subset) hz
    funext y
    exact hf.eqOn_of_preconnected_of_eventuallyEq (hg i) hc.isPreconnected
      x.property he y.property
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun x hx => congrFun hi ⟨x, hx⟩⟩

/-- Two choices of translate matching the incoming germ give the same outgoing germ. -/
theorem continuation_germ_unique (hU : IsOpen U) (hc : IsPreconnected U)
    {f g incoming : E → F} {x y : E} (hx : x ∈ U) (hy : y ∈ U)
    (hf : AnalyticOnNhd 𝕜 f U) (hg : AnalyticOnNhd 𝕜 g U)
    (h₁ : f =ᶠ[𝓝 x] incoming) (h₂ : g =ᶠ[𝓝 x] incoming) :
    f =ᶠ[𝓝 y] g := by
  filter_upwards [hU.mem_nhds hy] with z hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc hx (h₁.trans h₂.symm) hz

end Q478.Res
