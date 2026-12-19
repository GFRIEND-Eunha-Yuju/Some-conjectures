import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.Basic

namespace Q478.Res

variable {Y X D : Type*} [TopologicalSpace Y] [TopologicalSpace X] [MetricSpace D]

/-- Distances from a point fill an interval, which must be degenerate. -/
theorem countableConnectedImage {s : Set Y} (hc : IsPreconnected s)
    {f : Y → D} (hf : Continuous f) (ho : (f '' s).Countable) :
    (f '' s).Subsingleton := by
  rintro a ha b hb
  have hd : Continuous (fun z : D => dist a z) := continuous_const.dist continuous_id
  have hi := (hc.image f hf.continuousOn).intermediate_value ha hb hd.continuousOn
  have hle : dist a b ≤ dist a a :=
    Cardinal.Real.Icc_countable_iff.mp ((ho.image (fun z => dist a z)).mono hi)
  rw [dist_self] at hle
  exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)

/-- Continuous descent on a neighbourhood after single-valued continuation.
The quotient property and connected fibres are geometric inputs. -/
theorem kltDescent (π : Y → X) (f : Y → D)
    (hq : Topology.IsQuotientMap π) (hf : Continuous f)
    (hc : ∀ x, IsPreconnected (π ⁻¹' {x}))
    (ho : ∀ x, (f '' (π ⁻¹' {x})).Countable) :
    ∃! g : X → D, Continuous g ∧ ∀ y, g (π y) = f y := by
  choose σ hσ using hq.surjective
  have he : ∀ y, (f ∘ σ) (π y) = f y := fun y =>
    countableConnectedImage (hc (π y)) hf (ho (π y))
      ⟨σ (π y), hσ (π y), rfl⟩ ⟨y, rfl, rfl⟩
  refine ⟨f ∘ σ, ⟨hq.continuous_iff.mpr ?_, he⟩, ?_⟩
  · rw [show (f ∘ σ) ∘ π = f from funext he]
    exact hf
  · intro g hg
    funext x
    obtain ⟨y, rfl⟩ := hq.surjective x
    exact (hg.2 y).trans (he y).symm

end Q478.Res
