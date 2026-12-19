import TestSeven56Prime

noncomputable section
namespace Q478.TheoremSeven.Seven56
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44
open Seven53 Seven54 Seven55 Cone55
open scoped Classical TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Twelve.LegendreProduct
open PolarizedOrbit (integralSp)
open Positive.TheoremSix
open Filter Topology OAI.NumberTheory.Transcendence.Analytic
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Divisorial

/-! The curve-fibre criterion on the very morphism whose analytification
carries the horizontal lift. The unique point of failed local lifting is
not the whole non-klt locus. -/

private theorem fibre_iso_dim {X Y Z : Scheme.{0}} (f : X ⟶ Y) (e : Y ≅ Z) (x : Z) :
    topologicalKrullDim ((f ≫ e.hom).fiber x) = topologicalKrullDim (f.fiber (e.inv x)) := by
  have he : (f ≫ e.hom) ⁻¹' {x} = f ⁻¹' {e.inv x} := by
    ext y
    change e.hom (f y) = x ↔ f y = e.inv x
    exact ⟨fun h ↦ by rw [← h]; simp, fun h ↦ by rw [h]; simp⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ ((f ≫ e.hom).fiberHomeo x).isHomeomorph,
      IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo (e.inv x)).isHomeomorph, he]

theorem curve_fibres (x : placeX) :
    (¬ IsRegularLocalRing (placeX.Os x) ↔ topologicalKrullDim (coneR.fiber x) = 1) ∧
    (IsRegularLocalRing (placeX.Os x) → topologicalKrullDim (coneR.fiber x) = 0) := by
  rw [fibre_iso_dim Index.f coneChart x]
  have h := theorem_7_1_joint_normal.curves (coneChart.inv x)
  rw [normal_non_klt_locus.1] at h
  exact ⟨(not_congr (regular_transport coneChart.inv x)).symm.trans h.1,
    fun hx ↦ h.2 (not_not.mpr ((regular_transport coneChart.inv x).mpr hx))⟩

theorem strict_iff_curve (x : placeX) :
    (¬ ∃ (ω : RationalTopForms placeVariety 3) (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
      IsDivisorOfForm placeVariety 3 ω K ∧
      ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier place_normal Y.morphism
              (rationalize placeVariety.scheme K + 0) hQ E) ↔ topologicalKrullDim (coneR.fiber x) = 1 :=
  (place_non_klt_iff x).trans (curve_fibres x).1

private theorem cone_at (x : coneOpenJ.obj.ratPt) :
    newConeMap x = PeriodJoint.siegel (coneChart.inv.an place_over.1 x) := by
  apply congrArg PeriodJoint.siegel
  apply Subtype.ext; apply Scheme.pt.ext
  exact Category.assoc x.val.hom coneCompare.inv coneIso.inv

private theorem sieve (q : PolarizedOrbit.SiegelTarget 3) :
    (¬ ((newConeMap ∘ coneR.an coneR_over) ⁻¹' {q}).Countable) ↔
      ∃ x : coneOpenJ.obj.ratPt, newConeMap x = q ∧ topologicalKrullDim (coneR.fiber x.val.support) = 1 := by
  rw [same_analytic_arrows.2, same_composites.2, resolution_composites.2]
  refine (theorem_7_1_joint_normal.contracted q).trans ⟨?_,?_⟩
  · rintro ⟨x,hq,hd⟩
    let y := coneChart.hom.an cone_chart_over x
    have hy : coneChart.inv.an place_over.1 y = x := by
      apply Subtype.ext; apply Scheme.pt.ext
      change (x.val.hom ≫ coneChart.hom) ≫ coneChart.inv = x.val.hom
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine ⟨y,by rw [cone_at,hy,hq],?_⟩
    rw [fibre_iso_dim Index.f coneChart, ← Scheme.pt.support_pt]
    exact (congrArg (fun a : ComplexFibre.XAn ↦ topologicalKrullDim (Index.f.fiber a.val.support)) hy).trans hd
  · rintro ⟨x,hq,hd⟩
    refine ⟨coneChart.inv.an place_over.1 x,(cone_at x).symm.trans hq,?_⟩
    rw [fibre_iso_dim Index.f coneChart, ← Scheme.pt.support_pt] at hd
    exact hd

/-- Arbitrary target values, including ones outside the image of the
Siegel embedding. This refers to the original pure map, not a second map. -/
theorem contracted (c : Set (PureDomain 3)) :
    (¬ ((openConePure ∘ coneR.an coneR_over) ⁻¹' {c}).Countable) ↔
      ∃ x : coneOpenJ.obj.ratPt, openConePure x = c ∧ topologicalKrullDim (coneR.fiber x.val.support) = 1 := by
  by_cases h : ∃ q, siegelOrbit 3 q = c
  · obtain ⟨q, rfl⟩ := h
    have he : ((openConePure ∘ coneR.an coneR_over) ⁻¹' {siegelOrbit 3 q}) =
        ((newConeMap ∘ coneR.an coneR_over) ⁻¹' {q}) := by
      ext z
      exact (siegelOrbit 3).injective.eq_iff
    rw [he,sieve]
    exact exists_congr fun x ↦ and_congr_left' (siegelOrbit 3).injective.eq_iff.symm
  · constructor
    · intro hc
      exact (hc (Set.countable_empty.mono fun z hz ↦ (h ⟨_,hz⟩).elim)).elim
    · rintro ⟨x,hx,_⟩
      exact (h ⟨_,hx⟩).elim

end Q478.TheoremSeven.Seven56
end
