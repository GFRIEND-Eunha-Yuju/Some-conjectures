import DengBaseCompare
import DengSheetOpen

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

namespace SelectedFrame.Restriction
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (a : B ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))

open PolyDisc
open Metric LocalFrames
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open GriffithsPatch
attribute [local instance] WindowCompletion.inc
variable (W : WindowCompletion P.O) {A : SchFT ℂ} {π : A ⟶ P.O} {m n : ℕ}
    (D : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "𝓘" => r.ResolvedPluckerChart h D
local notation "𝓙" => F.GriffithsPatch P.wholeRefinement
local notation "𝓒" => r.griffithsCocycle h D
local notation "𝓑" => baseCocycle h W
local notation "α₀" => HolSheaf.map D.activeOpen D.activeHol
local notation "β₀" => HolSheaf.map D.baseOpen D.baseHol
local notation "Ω" => Off D.boundary.divisor

/-- The two ways to express membership in the domain of the very same sheet. -/
theorem base_mem (U : 𝓙) (t : D.C.ratPt) :
    D.baseOpen t ∈ (𝓑).domain U ↔ (D.v ≫ π).pt t ∈ U.domain h := by
  change W.inside (D.baseOpen t) ∈ U.domain h ↔ _
  rw [D.inside_baseOpen]

theorem factor_baseOpen (U T : 𝓙) (t : D.C.ratPt)
    (hu : (D.v ≫ π).pt t ∈ U.domain h) (ht : (D.v ≫ π).pt t ∈ T.domain h) :
    (𝓑).factor U T (D.baseOpen t) = U.factor T h hu ht rfl := by
  change baseFactor h W U T (D.baseOpen t) = _
  have aux (x : P.O.ratPt) (ex : W.inside (D.baseOpen t) = x)
      (h1 : x ∈ U.domain h) (h2 : x ∈ T.domain h) :
      baseFactor h W U T (D.baseOpen t) = U.factor T h h1 h2 rfl := by
    subst x
    exact baseFactor_eq h W U T h1 h2
  exact aux _ (D.inside_baseOpen t) hu ht

theorem metric_baseOpen (U : 𝓙) (t : D.C.ratPt) :
    baseMetric h W U (D.baseOpen t) = U.metric h ((D.v ≫ π).pt t) := by
  rw [baseMetric,D.inside_baseOpen]

/-- Actual comparison on the original sheet, before passing to any algebraic
extension. All resolved graph charts and every original sheet are allowed. -/
theorem compare_markings :
    ∃ g : (HolSheaf D.C.ratPt).Rawˣ,
      LineBundle.principal (HolSheaf D.C.ratPt) g * (α₀).lineMap (r.griffithsLine h D) =
        (β₀).lineMap (𝓑).line ∧
      ∀ (I : 𝓘) (U : 𝓙) (t : D.C.ratPt), D.w.pt t ∈ I.domain → (D.v ≫ π).pt t ∈ U.domain h →
        vals g.val t * vals ((𝓒).frame I).val (D.activeOpen t) =
          I.mixedFactor U t * vals ((𝓑).frame U).val (D.baseOpen t) := by
  have eq := base_mem h W D
  obtain ⟨g,eg,hg⟩ := (𝓒).mixed_iso (𝓑) D.activeOpen D.baseOpen D.activeHol D.baseHol
    (fun I U => I.mixedFactor U)
    (fun I U t hi hu => I.hol_mixedFactor U hi ((eq U t).mp hu))
    (fun I U t hi hu => I.mixedFactor_ne U hi ((eq U t).mp hu))
    (fun I K U t hi hk hu => I.mixedFactor_resolved K U hi hk ((eq U t).mp hu))
    (by
      intro I U T t hi hu ht
      have hu' := (eq U t).mp hu
      have ht' := (eq T t).mp ht
      rw [factor_baseOpen h W D U T t hu' ht']
      exact I.mixedFactor_sheet U T hi hu' ht')
  exact ⟨g,eg,fun I U t hi hu => hg I U t hi ((eq U t).mpr hu)⟩

private theorem norm_cancel {c a d u : ℂ} {s t : ℝ} (ha : a ≠ 0) (hs : 0 < s) (ht : 0 < t)
    (hc : c * a = d * u) (h : (‖a‖ * s)^2 = ‖d‖^2 * (‖u‖ * t)^2) : s = ‖c‖ * t := by
  have he := congrArg norm hc
  rw [norm_mul,norm_mul] at he
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr ha)
  rw [← mul_assoc,mul_comm ‖a‖ ‖c‖,he]
  rw [mul_assoc]
  exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) hs.le)
    (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) ht.le))).mp
    (by rw [h,mul_pow ‖d‖])

/-- The comparison is an isometry. The raw weights need not be continuous or
holomorphic on either side: they belong to the two different anchor gauges. -/
theorem compare_weight (v : Ω → ℝ) (hv : ∀ p, 0 < v p)
    (hm : ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
      I.metric p.val = (length v ((𝓒).frame I) p)^2) :
    ∃ g : (HolSheaf D.C.ratPt).Rawˣ,
      LineBundle.principal (HolSheaf D.C.ratPt) g * (α₀).lineMap (r.griffithsLine h D) =
        (β₀).lineMap (𝓑).line ∧
      ∀ t, v (D.activeOpen t) = ‖vals g.val t‖ * baseWeight h W (D.baseOpen t) := by
  obtain ⟨g,hg,he⟩ := r.compare_markings h W D
  refine ⟨g,hg,fun t => ?_⟩
  obtain ⟨I,hi⟩ := (𝓒).cover (D.activeOpen t)
  obtain ⟨U,hu⟩ := (𝓑).cover (D.baseOpen t)
  have hu' := (base_mem h W D U t).mp hu
  apply norm_cancel (vals_ne _ _) (hv _) (baseWeight_pos h W _) (he I U t hi hu')
  exact (hm I (D.activeOpen t) hi).symm.trans ((I.mixedFactor_metric U hi hu').trans
    (congrArg (fun z => ‖I.mixedFactor U t‖ ^ 2 * z)
      ((metric_baseOpen h W D U t).symm.trans (baseWeight_sq h W U _ hu))))

private theorem pow_three {A₁ A₂ A₃ A₄ : Type*} [Monoid A₁] [Monoid A₂] [Monoid A₃]
    [CommMonoid A₄] (i : A₁ →* A₄) (j : A₂ →* A₄) (k : A₃ →* A₄)
    (x : A₁) (y : A₂) (z : A₃) (e : i x * j y = k z) (n : ℕ) :
    i (x^n) * j (y^n) = k (z^n) := by
  rw [map_pow i,map_pow j,map_pow k,← mul_pow,e]

private theorem pow_vals {X : Type} [TopologicalSpace X] [Plots X]
    (g : (HolSheaf X).Rawˣ) (t : X) (n : ℕ) {s u : ℝ} (e : s = ‖vals g.val t‖ * u) :
    s^n = ‖vals (g^n).val t‖ * u^n := by
  have eu : (g ^ n).val = g.val ^ n := Units.val_pow_eq_pow_val _ _
  rw [e,mul_pow,eu,map_pow,Pi.pow_apply,norm_pow]

/-- The *same* comparison in all degrees, without any assertion equating
an extension of a tensor power to the power of an extension. -/
theorem compare_powers (v : Ω → ℝ) (hv : ∀ p, 0 < v p)
    (hm : ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain → I.metric p.val = (length v ((𝓒).frame I) p)^2) :
    ∃ g : (HolSheaf D.C.ratPt).Rawˣ, ∀ n : ℕ,
      LineBundle.principal (HolSheaf D.C.ratPt) (g^n) * (α₀).lineMap (r.griffithsLine h D ^ n) =
        (β₀).lineMap ((𝓑).line ^ n) ∧
      ∀ t, (v ^ n) (D.activeOpen t) = ‖vals (g ^ n).val t‖ * (baseWeight h W ^ n) (D.baseOpen t) := by
  obtain ⟨g,hg,he⟩ := r.compare_weight h W D v hv hm
  refine ⟨g,fun n => ⟨?_,fun t => ?_⟩⟩
  · exact pow_three (LineBundle.principal (HolSheaf D.C.ratPt)) (α₀).lineMap (β₀).lineMap
      g (r.griffithsLine h D) (𝓑).line hg n
  · rw [Pi.pow_apply v,Pi.pow_apply (baseWeight h W)]
    exact pow_vals g t n (he t)

/-- A marked base prolongation and a marked resolved prolongation agree
on the actual sheet. No boundary extension of the isomorphism is asserted. -/
theorem compare_prolongations {N : D.Z.X.Line} {M' : W.T.X.Line} {v : Ω → ℝ}
    (hN : Prolongs D.boundary.divisor (r.griffithsLine h D ^ n) v N)
    (hM : BasePower h W n M') :
    ((α₀).lineMap (restrictLine D.boundary.divisor (D.Z.holLine cxPt N))).Isomorphic
      ((β₀).lineMap (restrictLine W.edge (W.T.holLine cxPt M'))) := by
  obtain ⟨g,hg,_⟩ := r.compare_markings h W D
  have hb : Prolongs W.edge ((𝓑).line ^ n) (baseWeight h W ^ n) M' := hM
  refine ((α₀).isomorphic_lineMap hN.iso).trans
    (LineBundle.Isomorphic.trans ?_ ((β₀).isomorphic_lineMap hb.iso).symm)
  rw [map_pow,map_pow]
  exact (show ((α₀).lineMap (r.griffithsLine h D)).Isomorphic ((β₀).lineMap (𝓑).line)
    from ⟨g,hg⟩).pow n

#print axioms compare_powers
#print axioms compare_prolongations
#print axioms compare_markings
#print axioms compare_weight
end SelectedFrame.Restriction
end Positive.Active
end
