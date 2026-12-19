import TestSeven53Fibre

/-! # §7: both concrete period maps, including the exact nonlifting loci,
on the complex points of the two arithmetic atlases.

This is the existing `TheoremSeven.PeriodMap`, not a redefinition of the
pure Hodge-domain predicate `Positive.Whole.Seven44.SevenPeriod`.
-/
noncomputable section
namespace Q478.TheoremSeven.Seven53
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Branch.Surface Q478.Cone.QuotientModel
open Q478.Twelve.LegendreProduct Q478.Hodge.HodgeGrading
open PolarizedOrbit (SiegelTarget)
open Positive.Active.RelativeDiagonal Q478.Cone.QuotientModel.Resolution.ComplexCharts
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 500000
set_option synthInstance.maxSize 5900

section Transport
variable {n : ℕ} {T U Y : Type} [TopologicalSpace T] [Plots T]
    [TopologicalSpace U] [Plots U] [TopologicalSpace Y] [Plots Y]

private theorem lift_comp {f : T → SiegelTarget n} {g : U → T} {u : U}
    (hg : HolAt g u) (h : Lift f (g u)) : Lift (f ∘ g) u := by
  obtain ⟨Z, hZ, he⟩ := h
  exact ⟨Z ∘ g, fun j k ↦ (hZ j k).comp (f := g) hg, hg.continuousAt.eventually he⟩

private theorem transfer {r : Y → T} {f : T → SiegelTarget n} {x : T}
    (h : PeriodMap r f x) (i : T → U) (j : U → T)
    (hi : ∀ t, HolAt i t) (hj : ∀ u, HolAt j u)
    (hji : ∀ t, j (i t) = t) (inj : Function.Injective j) :
    PeriodMap (i ∘ r) (f ∘ j) (i x) := by
  have cancel : (f ∘ j) ∘ i = f := funext fun t ↦ congrArg f (hji t)
  have obstruction : ¬ Lift (f ∘ j) (i x) := by
    intro hl
    have hh := lift_comp (hi x) hl
    rw [cancel] at hh
    exact h.obstructed hh
  refine ⟨?_, fun y ↦ (hi (r y)).comp (f := r) (h.hol y),
    h.continuous.comp (continuous_iff_continuousAt.mpr fun u ↦ (hj u).continuousAt),
    ?_, ?_, obstruction, ?_⟩
  · intro u
    obtain ⟨y,hy⟩ := h.onto (j u)
    exact ⟨y, inj ((hji (r y)).trans hy)⟩
  · intro q
    change (j ⁻¹' {t | f t = q}).Finite
    exact (h.finite q).preimage inj.injOn
  · rw [← Function.comp_assoc, cancel]
    exact h.resolved
  · intro u
    constructor
    · rintro hu rfl
      exact obstruction hu
    · intro ne
      exact lift_comp (hj u) ((h.locus (j u)).mpr (fun e ↦ ne (inj (e.trans (hji x).symm))))
end Transport

/-- Both failures occur at the images of the original quarter sections. -/
theorem atlas_period_maps :
    PeriodMap surfaceDown surfaceMap (surfaceToAtlas (sx PeriodJoint.quarterUnit)) ∧
    PeriodMap coneDown coneMap (coneToAtlas (cx PeriodJoint.quarterUnit)) := by
  refine ⟨transfer surface_period surfaceToAtlas surfacePoint ?_ ?_ surface_roundtrip surface_injective,
    transfer cone_period coneToAtlas conePoint ?_ ?_ cone_roundtrip cone_injective⟩
  · exact surfaceIso.hom.regAt_an surface_over.1
  · exact surfaceIso.inv.regAt_an (by
      change surfaceIso.inv ≫ _ = (R₀ surfaceAtlas complexPoint).p
      rw [← surface_over.1, Iso.inv_hom_id_assoc])
  · exact coneIso.hom.regAt_an cone_over.1
  · exact coneIso.inv.regAt_an (by
      change coneIso.inv ≫ πX = (R₀ coneAtlas complexPoint).p
      rw [← cone_over.1, Iso.inv_hom_id_assoc])

end Q478.TheoremSeven.Seven53
end
