import Q478.PositiveLines
import Q478.LegendrePeriod
import Q478.DyadicTorsor

/-!
# Example 5.2. The polarized analytic lifts and the actual class list

The atlas is given its explicit coordinate t on the punctured line. The two
projections from the μ₂ factor have the same t. The local lifts have the
specified elliptic invariant, including at the two branch values. The arithmetic
statement quantifies over arbitrary affine μ₂-torsors, not chosen equations.
-/
noncomputable section
open UpperHalfPlane Matrix.SpecialLinearGroup Set Filter Topology
open scoped UpperHalfPlane MatrixGroups
open Q478.Hodge.HodgeGrading
namespace Q478.Twelve.LegendrePeriod
open WeightOne KummerCover
set_option maxHeartbeats 1800000

/-- Coordinate chart for all complex points of the actual dyadic ring. -/
def atlasEquiv : (LegendreRing →+* ℂ) ≃ {t : ℂ // (legendreCurve t).IsElliptic} := by
  have hs (f : LegendreRing →+* ℂ) : f legendreCoord ∈ legendreFiber (f legendreChartJ) := by
    rw [← legendreCurveFiber_eq]
    exact legendreChartJ_specialize f
  refine Equiv.ofBijective (fun f ↦ ⟨f legendreCoord,(legendreCurve_isElliptic_iff _).mpr
    ⟨(hs f).1,(hs f).2.1⟩⟩) ⟨?_,?_⟩
  · intro f g he
    have h : f legendreCoord = g legendreCoord := congrArg Subtype.val he
    have hj := (hs f).2.2
    rw [h,(hs g).2.2] at hj
    exact (legendreChartJ_bijOn (f legendreChartJ)).injOn (show f legendreChartJ = _ from rfl) hj h
  · rintro ⟨t,ht⟩
    obtain ⟨h₀,h₁⟩ := (legendreCurve_isElliptic_iff t).mp ht
    obtain ⟨f,_,hf⟩ := (legendreChartJ_bijOn (Branch.legendreJ t)).surjOn
      (show t ∈ legendreFiber (Branch.legendreJ t) from ⟨h₀,h₁,rfl⟩)
    exact ⟨f, Subtype.ext hf⟩

def Chart.flag (C : Chart) (t : ℂ) := line (C.lift t)

theorem Chart.flag_fibers (C : Chart) (L : Submodule ℂ V) :
    {t ∈ C.domain | C.flag t = L}.Finite ∧ {t ∈ C.domain | C.flag t = L}.ncard ≤ 6 ∧
      IsDiscrete {t ∈ C.domain | C.flag t = L} := by
  by_cases h : Polarized L
  · obtain ⟨z, rfl, _⟩ := exists_unique_coordinate h
    simpa only [flag,line_injective.eq_iff] using C.fibers z
  · have e : {t ∈ C.domain | C.flag t = L} = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨_, rfl⟩
      exact h (polarized _)
    rw [e]
    exact ⟨finite_empty,by simp,finite_empty.isDiscrete⟩

theorem Chart.flag_orbit_iff (C D : Chart) {x y : ℂ} (hx : x ∈ C.domain) (hy : y ∈ D.domain) :
    (∃ g : 𝒮ℒ, (C.flag x).map (act g) = D.flag y) ↔
      Branch.legendreJ x = Branch.legendreJ y := by
  simpa only [flag,act_line,line_injective.eq_iff] using C.same_orbit_iff D hx hy

theorem Chart.flag_transition (C D : Chart) {x : ℂ} (hx : x ∈ C.domain) (hy : x ∈ D.domain) :
    ∃ g : 𝒮ℒ, ∀ᶠ t in 𝓝 x, (C.flag t).map (act g) = D.flag t := by
  obtain ⟨g,hg⟩ := C.transition_germ D hx hy
  exact ⟨g,hg.mono fun t ht ↦ by rw [flag,act_line,ht,flag]⟩

/-- Definition 1.2 on the explicit atlas. The last condition includes both
arrows over every parameter and uses a single change of marking on a germ. -/
theorem polarized_local_lifts :
    Countable 𝒮ℒ ∧
    (∀ (g : 𝒮ℒ) (v w : V), act g (bar v) = bar (act g v) ∧
      form (act g v) (act g w) = form v w) ∧
    (⋃ C : Chart, C.domain) = {t : ℂ | (legendreCurve t).IsElliptic} ∧
    (∀ C : Chart, IsOpen C.domain ∧ AnalyticOnNhd ℂ (fun t ↦ (C.lift t : ℂ)) C.domain ∧
      (∀ t ∈ C.domain, orbit (C.lift t) = period t ∧ Polarized (C.flag t) ∧
        IsCompl (C.flag t) (conjugateLine (C.lift t)) ∧
        HasSectionsAt (filtration C.lift) t ∧ HorizontalAt (filtration C.lift) t) ∧
      (∀ L, {t ∈ C.domain | C.flag t = L}.ncard ≤ 6 ∧ IsDiscrete {t ∈ C.domain | C.flag t = L})) ∧
    ∀ (C D : Chart) (x : ℂ), x ∈ C.domain → x ∈ D.domain →
      ∃ g : 𝒮ℒ, ∀ᶠ t in 𝓝 x, (C.flag t).map (act g) = D.flag t := by
  exact ⟨countable_group,fun g v w ↦ ⟨act_bar g v,isometry g v w⟩,chart_cover,
    fun C ↦ ⟨C.isOpen_domain,C.analytic,fun _ ht ↦ ⟨C.projects ht,polarized _,WeightOne.split _,
      sections (C.analytic _ ht),horizontal _ _⟩,fun L ↦ (C.flag_fibers L).2⟩,
    fun C D _ hx hy ↦ C.flag_transition D hx hy⟩

/-- The precise arithmetic extension test reads a single modular fibre. -/
theorem extends_iff_period (f : RationalLegendrePoint) :
    f.Extends ↔ period (f legendreCoord : ℂ) = quotientJ.symm 1728 := by
  have h : ((Rat.castHom ℂ).comp f.toRingHom) legendreCoord ∈
      legendreCurveFiber (((Rat.castHom ℂ).comp f.toRingHom) legendreChartJ) :=
    legendreChartJ_specialize _
  rw [legendreCurveFiber_eq] at h
  change (f legendreCoord : ℂ) ∈ legendreFiber _ at h
  rw [period,quotientJ.symm.injective.eq_iff,← show (f legendreCoord : ℂ) ∈ legendreFiber 1728 ↔
      Branch.legendreJ (f legendreCoord : ℂ) = 1728 from
    ⟨fun e ↦ e.2.2,fun e ↦ ⟨h.1,h.2.1,e⟩⟩,← legendreCurveFiber_eq,legendreCurveFiber_1728_eq_integral]
  rw [f.extends_iff]
  exact ⟨fun e ↦ ⟨_,e,rfl⟩,by rintro ⟨t,ht,he⟩; exact (Rat.cast_injective (α := ℂ) he) ▸ ht⟩

/-- The three parameters lie in one modular orbit. Their rational twists are
classified by the twelve distinct rows and admit a common rank-four cover. -/
theorem example_5_2 :
    (∀ p, {t : ℂ | (legendreCurve t).IsElliptic ∧ period t = p}.Finite ∧
      {t : ℂ | (legendreCurve t).IsElliptic ∧ period t = p}.ncard ≤ 6) ∧
    {t : ℂ | (legendreCurve t).IsElliptic ∧ period t = quotientJ.symm 1728}.ncard = 3 ∧
    (∀ X : RationalAffinePair, (period (X.point legendreCoord : ℂ) = quotientJ.symm 1728 ∧
      X.torsor.Extends) ↔ ∃! p : AffineEntry, (listedAffinePair p).val.IsIso X) ∧
    Function.Bijective listedAffineClass ∧ Nat.card AffineClasses = 12 ∧
    Module.finrank DyadicInt Splitting = 4 ∧ FiniteEtaleCover DyadicInt Splitting ∧
    Module.finrank ℚ GenericSplitting = 4 ∧ FiniteEtaleCover ℚ GenericSplitting ∧
    ∀ p : AffineEntry, TrivialOver GenericSplitting p.val.2 ∧
      ∃ C : Chart, (p.val.1 : ℂ) ∈ C.domain ∧ Polarized (C.flag (p.val.1 : ℂ)) ∧
        HorizontalAt (filtration C.lift) (p.val.1 : ℂ) ∧ modularJ (C.lift (p.val.1 : ℂ)) = 1728 := by
  refine ⟨period_fibers,?_,?_,listedAffineClass_bijective,affineClasses_card,
    splitting_rank,splitting_cover,generic_rank,generic_cover,?_⟩
  · rw [period_fiber, Homeomorph.apply_symm_apply, ← legendreCurveFiber_eq]
    exact legendreCurveFiber_1728_ncard
  · intro X
    rw [← extends_iff_period]
    exact X.eligible_iff
  · intro p
    have ht : (p.val.1 : ℂ) ∈ legendreCurveFiber 1728 := by
      rw [legendreCurveFiber_1728_eq_integral]
      exact ⟨_,(integral_listed_valid _ _ p.property).1,rfl⟩
    rw [legendreCurveFiber_eq] at ht
    obtain ⟨C,hC⟩ := exists_chart ht.1 ht.2.1
    exact ⟨listed_generic_trivialized p,C,hC,polarized _,horizontal _ _,(C.equation _ hC).trans ht.2.2⟩

#print axioms atlasEquiv
#print axioms Chart.flag_fibers
#print axioms Chart.flag_orbit_iff
#print axioms polarized_local_lifts
#print axioms extends_iff_period
#print axioms example_5_2
end Q478.Twelve.LegendrePeriod
