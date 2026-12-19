import TestCone55Locus
import TestSeven55Geometry

/-! # The same lc / non-klt comparison on the actual place-open instance of §7

The only chart used here is `Seven55.coneChart = coneIso.trans coneCompare`.
Both structural maps and the projection to the arithmetic cone are preserved.
-/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Branch Divisorial Seven53 Seven55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 550000
set_option synthInstance.maxSize 6500

abbrev placeX := (R₀ coneD atComplex).U

def placeVariety : ComplexVariety := by
  have : IsSFT coneOpenJ.obj.π := coneOpenJ.objFT
  exact ⟨placeX,coneOpenJ.obj.π,integral_fibres.2,inferInstance,inferInstance⟩

theorem place_normal : placeVariety.IsNormal := fun x ↦ (open_dimensions.2.2 x).2

theorem place_over : coneChart.inv ≫ πX = placeVariety.structural ∧
    coneChart.inv ≫ Resolution.ComplexCharts.base = uMap coneD atComplex := by
  constructor
  · rw [← cone_chart_over,Iso.inv_hom_id_assoc]; rfl
  · change (coneCompare.inv ≫ coneIso.inv) ≫ Resolution.ComplexCharts.base = _
    rw [Category.assoc,atlas_over.2]
    change coneCompare.inv ≫ uMap coneAtlas Seven53.complexPoint = _
    rw [← cone_compat.2,Iso.inv_hom_id_assoc]

def placeForm : RationalTopForms placeVariety 3 := topWedge placeVariety (coords placeVariety coneChart.inv)

theorem place_coordinates : coords placeVariety coneChart.inv = fun j ↦ placeVariety.scheme.atGen
    (![(uMap coneD atComplex).spCoord sCoord, (uMap coneD atComplex).spCoord aCoord,
        (uMap coneD atComplex).spCoord bCoord] j) := by
  unfold coords Glue.ordered
  rw [place_over.2]
  rfl

/-- No unknown comparison or canonical-divisor input on the actual complex
fibre of the number-field example. -/
theorem place_lc_not_klt :
    ∃ K : WeilDivisor placeVariety.scheme,
    ∃ hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0),
    IsLogCanonical placeVariety place_normal 3 placeForm K 0 hQ ∧
    ¬ ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
      ∃ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 placeForm) KY ∧
        ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
          pullbackQCartier place_normal Y.morphism (rationalize placeVariety.scheme K + 0) hQ E := by
  obtain ⟨K,hQ,hl⟩ := exists_lc placeVariety coneChart.inv place_normal place_over.1
  refine ⟨K,hQ,hl,fun ht ↦ ?_⟩
  obtain ⟨Y,E,hs,_,he⟩ := smooth_prime placeVariety coneChart.inv place_normal place_over.1
  obtain ⟨KY,hy,heq⟩ := he hl.1 hQ
  obtain ⟨LY,hly,h⟩ := ht Y hs
  rw [divisor_unique Y.variety Y.normal hy hly] at heq
  exact (ne_of_gt (h E)) heq

/-- Independent of the chosen form; the strict test fails precisely on the
nonregular locus, including the nonclosed points of the curve. -/
theorem place_non_klt_iff (x : placeX) :
    (¬ ∃ (ω : RationalTopForms placeVariety 3) (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
      IsDivisorOfForm placeVariety 3 ω K ∧
      ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier place_normal Y.morphism
              (rationalize placeVariety.scheme K + 0) hQ E) ↔ ¬ IsRegularLocalRing (placeX.Os x) := by
  refine (intrinsic_non_klt_iff placeVariety coneChart.inv place_normal place_over.1 x).trans ?_
  rw [normal_non_klt_locus.1]
  exact not_congr (regular_transport coneChart.inv x)

theorem place_non_klt_curve :
    topologicalKrullDim {x : placeX // ¬ ∃ (ω : RationalTopForms placeVariety 3)
        (K : WeilDivisor placeVariety.scheme)
        (hQ : IsQCartier placeVariety.scheme (rationalize placeVariety.scheme K + 0)),
      IsDivisorOfForm placeVariety 3 ω K ∧
      ∀ Y : BirationalModel placeVariety, Smooth Y.variety.structural →
        ∀ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 ω) KY →
          ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
            (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier place_normal Y.morphism
              (rationalize placeVariety.scheme K + 0) hQ E} = 1 :=
  non_klt_curve placeVariety coneChart.inv place_normal place_over.1

/-- At the special branch point the strict test fails, but its codimension
is three, whereas the generic centre of equality has codimension two. -/
theorem place_branch :
    ¬ IsRegularLocalRing (placeX.Os coneBranch.val.support) ∧
    Order.coheight coneBranch.val.support = 3 ∧
    Order.coheight (coneChart.hom (Index.f Exceptional.η)) = 2 := by
  have hx : coneBranch.val.support = coneChart.hom ComplexFibre.branchPoint.val.support := by
    rw [← PeriodJoint.quarter_branch]
    exact Scheme.pt.support_pt coneChart.hom _
  rw [hx]
  constructor
  · apply (not_congr (regular_transport coneChart.hom _)).mpr
    have h := quarter_singularity.1
    rw [normal_non_klt_locus.1] at h
    exact h
  · exact ⟨(coheight_eq_of_isOpenImmersion coneChart.hom).trans quarter_singularity.2.1,
      (coheight_eq_of_isOpenImmersion coneChart.hom).trans Exceptional.centre_codimension⟩
end Q478.TheoremSeven.Cone55
end
