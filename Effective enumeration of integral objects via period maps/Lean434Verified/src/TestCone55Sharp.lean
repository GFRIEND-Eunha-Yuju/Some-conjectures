import TestCone55Transport
import TestCone55Atlas

/-! # The original exceptional prime, and all centres on the original atlas -/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial Seven53
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 6500

section General
variable (X : ComplexVariety) (p : X.scheme ⟶ Sp D) [IsIso p]
    (hn : X.IsNormal) (e : p ≫ πX = X.structural)
    {K : WeilDivisor X.scheme} (hK : IsDivisorOfForm X 3 (topWedge X (coords X p)) K)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))

include e hK in
/-- Both implications use the induced field map and actual canonical divisors. -/
theorem lc_iff : IsLogCanonical X hn 3 (topWedge X (coords X p)) K 0 hQ ↔
    ∀ {W : Scheme.{0}} (q : W ⟶ Sp D) [IsProper q] (b : Scheme.BirationalOver q (𝟙 _))
      (hw : nnNormal W) (z : W) (hz : Order.coheight z = 1), 0 ≤ normalLogDiscrepancy q b hw z hz := by
  constructor
  · intro hl W q hq b hw z hz
    obtain ⟨Y,E,_,he⟩ := lift_prime X p hn e hK hQ q b hw z hz
    obtain ⟨KY,hy,h⟩ := hl.2.2 Y
    have h' := h E
    rw [he _ hy] at h'
    unfold normalLogDiscrepancy
    linarith
  · intro ht
    refine ⟨hK,fun _ ↦ le_rfl,fun Y ↦ ?_⟩
    have := Y.proper
    obtain ⟨KY,hy⟩ := model_divisor X p hn e Y
    refine ⟨KY,hy,fun E ↦ ?_⟩
    have hi := ht (Y.morphism ≫ p) (birational_comp _ _ (model_birational Y)) (normal_model Y.normal) E.1 E.2
    rw [discrepancy_eq X p hn e hK Y hQ hy E]
    unfold normalLogDiscrepancy at hi
    linarith

include e hK in
/-- The equality witness is smooth, and works for *any* compatible choice
of canonical divisor upstairs. Its existence is not vacuous. -/
theorem sharp (f : Index.Y ⟶ X.scheme) [IsProper f]
    (hb : Scheme.BirationalOver f (𝟙 _)) (hf : f ≫ p = Index.f) :
    ∃ (Y : BirationalModel X) (E : PrimeDivisor Y.variety.scheme),
      Smooth Y.variety.structural ∧ Y.morphism E.1 = f Exceptional.η ∧
      (∃ KY, IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY) ∧
      ∀ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY →
        (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E = -1 := by
  let Y := overModel X f hb resolution_nnNormal
    (normal_model_integral (f ≫ p) (birational_comp _ _ hb) resolution_nnNormal)
  let E : PrimeDivisor Y.variety.scheme := ⟨Exceptional.η,Exceptional.coheight_eta⟩
  refine ⟨Y,E,?_,rfl,model_divisor X p hn e Y,fun KY hy ↦ ?_⟩
  · change Smooth (f ≫ X.structural)
    rw [← e,← Category.assoc,hf]
    exact (Glue.smooth_glued smoothN_πY).smooth
  · have := Y.proper
    rw [discrepancy_eq X p hn e hK Y hQ hy E]
    have hh := sharp_eq (f ≫ p) (birational_comp _ _ hb) hf
    exact (congrArg (fun k : ℤ ↦ (k : ℚ) / 2) hh).trans (by norm_num)

lemma regular_transport {V W : Scheme.{0}} (i : V ⟶ W) [IsOpenImmersion i] (x : V) :
    IsRegularLocalRing (W.Os (i x)) ↔ IsRegularLocalRing (V.Os x) := by
  let u := RingEquiv.ofBijective (i.mapOs x) (i.bijective_mapOs x)
  exact ⟨fun _ ↦ IsRegularLocalRing.of_ringEquiv u,fun _ ↦ IsRegularLocalRing.of_ringEquiv u.symm⟩
end General

section Atlas
variable {K : WeilDivisor atlasVariety.scheme} (hK : IsDivisorOfForm atlasVariety 3 atlasForm K)
    (hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0))

include hK in
theorem atlas_sharp : ∃ (Y : BirationalModel atlasVariety) (E : PrimeDivisor Y.variety.scheme),
    Smooth Y.variety.structural ∧ Y.morphism E.1 = atlasResolution Exceptional.η ∧
    (∃ KY, IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 atlasForm) KY) ∧
    ∀ KY : WeilDivisor Y.variety.scheme,
      IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 atlasForm) KY →
      (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism (rationalize atlasVariety.scheme K + 0) hQ E = -1 :=
  sharp atlasVariety coneIso.inv atlas_normal atlas_over.1 hK hQ atlasResolution atlas_birational atlas_resolution_comp

include hK in
theorem atlas_non_klt_iff (x : atlasX) :
    (¬ ∀ Y : BirationalModel atlasVariety, ∃ KY : WeilDivisor Y.variety.scheme,
      IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 atlasForm) KY ∧
      ∀ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 ⤳ x →
        (-1 : ℚ) < (KY E : ℚ) - pullbackQCartier atlas_normal Y.morphism
          (rationalize atlasVariety.scheme K + 0) hQ E) ↔ ¬ IsRegularLocalRing (atlasX.Os x) := by
  refine (non_klt_iff atlasVariety coneIso.inv atlas_normal atlas_over.1 hK hQ x).trans ?_
  rw [normal_non_klt_locus.1]
  exact not_congr (regular_transport coneIso.inv x)
end Atlas

/-- Standard OAI lc on the threefold of the original atlas; the strict
inequality already fails if one tests only smooth proper birational models. -/
theorem atlas_lc_not_klt : ∃ K : WeilDivisor atlasVariety.scheme,
    ∃ hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0),
    IsLogCanonical atlasVariety atlas_normal 3 atlasForm K 0 hQ ∧
    ¬ ∀ Y : BirationalModel atlasVariety, Smooth Y.variety.structural →
      ∃ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 atlasForm) KY ∧
        ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
          pullbackQCartier atlas_normal Y.morphism (rationalize atlasVariety.scheme K + 0) hQ E := by
  obtain ⟨K,hQ,hl⟩ := atlas_lc
  refine ⟨K,hQ,hl,fun ht ↦ ?_⟩
  obtain ⟨Y,E,hs,_,_,he⟩ := atlas_sharp hl.1 hQ
  obtain ⟨KY,hy,h⟩ := ht Y hs
  exact (ne_of_gt (h E)) (he KY hy)
