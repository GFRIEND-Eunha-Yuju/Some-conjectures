import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Analytic.Uniqueness

namespace Q478.Hodge

open Set Filter Topology

variable {Γ X Y : Type*} [Countable Γ]

/-- On an arrow chart, take the family of all translates of the source lift. -/
theorem exists_open_change [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {source : Γ → X → Y} {target : X → Y}
    (hs : ∀ g, Continuous (source g)) (ht : Continuous target)
    (orbit : ∀ x, ∃ g, source g x = target x) :
    ∃ g, ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ EqOn (source g) target U := by
  have cover : (⋃ g, {x | source g x = target x}) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr (orbit x)
  obtain ⟨g, hg⟩ := nonempty_interior_of_iUnion_of_closed
    (fun g => isClosed_eq (hs g) ht) cover
  exact ⟨g, _, isOpen_interior, hg, fun _ hx =>
    (show interior {y | source g y = target y} ⊆ {y | source g y = target y} from interior_subset) hx⟩

/-- The identity theorem on a possibly singular normal chart is a separate input. -/
theorem exists_global_change [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {source : Γ → X → Y} {target : X → Y}
    (hs : ∀ g, Continuous (source g)) (ht : Continuous target)
    (orbit : ∀ x, ∃ g, source g x = target x)
    (extend : ∀ g U, IsOpen U → Set.Nonempty U → EqOn (source g) target U →
      source g = target) : ∃ g, source g = target := by
  obtain ⟨g, U, ho, hn, he⟩ := exists_open_change hs ht orbit
  exact ⟨g, extend g U ho hn he⟩

/-- On a connected open domain in a normed space the analytic identity theorem
supplies the extension directly, for normed-space valued lifts. -/
theorem exists_analytic_change {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {D : Set E} [BaireSpace D] (ho : IsOpen D) (hc : IsConnected D)
    {source : Γ → E → F} {target : E → F}
    (hs : ∀ g, AnalyticOnNhd 𝕜 (source g) D) (ht : AnalyticOnNhd 𝕜 target D)
    (orbit : ∀ x ∈ D, ∃ g, source g x = target x) :
    ∃ g, EqOn (source g) target D := by
  let _ : Nonempty D := hc.nonempty.to_subtype
  obtain ⟨g, U, hu, ⟨x, hx⟩, he⟩ := exists_open_change
    (source := fun g (x : D) => source g x) (target := fun (x : D) => target x)
    (fun g => continuousOn_iff_continuous_domRestrict.mp (hs g).continuousOn)
    (continuousOn_iff_continuous_domRestrict.mp ht.continuousOn)
    (fun x => orbit x x.property)
  refine ⟨g, (hs g).eqOn_of_preconnected_of_eventuallyEq ht hc.isPreconnected x.property ?_⟩
  have hU : IsOpen (Subtype.val '' U : Set E) := ho.isOpenMap_subtype_val U hu
  filter_upwards [hU.mem_nhds (show x.val ∈ Subtype.val '' U from ⟨x, hx, rfl⟩)]
    with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact he hz

end Q478.Hodge
