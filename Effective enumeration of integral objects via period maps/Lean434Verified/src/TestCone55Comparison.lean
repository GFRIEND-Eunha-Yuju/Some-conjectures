import TestCone55Divisors
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open ComplexFibre Divisorial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 5000

variable (X : ComplexVariety) (p : X.scheme ⟶ Sp D) [IsIso p]
    (hn : X.IsNormal) (e : p ≫ πX = X.structural)

lemma iso_birat : Scheme.BirationalOver p (𝟙 _) := p.birationalOver _ _ (Category.comp_id _)

include p in
lemma base_prime : Nonempty (PrimeDivisor X.scheme) := by
  have h : Order.coheight (inv p (Index.f Exceptional.η)) = (1 : ℕ) + (1 : ℕ∞) := by
    rw [coheight_eq_of_isOpenImmersion, Exceptional.centre_codimension]
    norm_num
  obtain ⟨x,_,hx⟩ := (Order.coheight_eq_coe_add_one_iff.mp h).2.1
  exact ⟨x,by simpa using hx⟩

include hn e in
lemma base_discr_ne : discr X p ≠ 0 :=
  (local_order X p (iso_birat X p) hn e (Classical.choice (base_prime X p))).1

include hn e in
lemma base_form_ne : topWedge X (coords X p) ≠ 0 :=
  (local_order X p (iso_birat X p) hn e (Classical.choice (base_prime X p))).2.1

variable {K : WeilDivisor X.scheme} (hK : IsDivisorOfForm X 3 (topWedge X (coords X p)) K)

include hn e hK in
lemma base_half : rationalize X.scheme K + 0 = (1/2 : ℚ) •
    rationalPrincipalDivisor X.scheme (Units.mk0 _ (base_discr_ne X p hn e)) := by
  ext E
  have hk := canonical_order X p (iso_birat X p) hn e hK E
  have hz := square_zero_on_open p (iso_birat X p) (normal_model hn) E.1 E.2 ⊤ (by trivial)
  rw [hz] at hk
  rw [add_zero,Finsupp.smul_apply,rationalPrincipalDivisor_apply]
  change (K E : ℚ) = 1/2 * (X.scheme.ord (discr X p) E.1 : ℚ)
  have he : X.scheme.ord (discr X p) E.1 = 2 * K E := by omega
  rw [he]; push_cast; ring

include hn e hK in
lemma base_qcartier : IsQCartier X.scheme (rationalize X.scheme K + 0) := by
  rw [base_half X p hn e hK]
  exact isQCartier_smul (isQCartier_principal _ _) _

variable (Y : BirationalModel X)

include hn e hK in
lemma pull_half (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (E : PrimeDivisor Y.variety.scheme) :
    pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E =
      (1/2 : ℚ) * Y.variety.scheme.ord (discr Y.variety (Y.morphism ≫ p)) E.1 := by
  let u := Units.mk0 _ (base_discr_ne X p hn e)
  have hp := isQCartier_principal X.scheme u
  revert hQ
  rw [base_half X p hn e hK]
  intro hQ
  rw [pullbackQCartier_smul hn _ hp, pullbackQCartier_principal, Finsupp.smul_apply,
    rationalPrincipalDivisor_apply, ← discr_pull X p Y]
  rfl

include hn e in
lemma model_divisor : ∃ KY : WeilDivisor Y.variety.scheme, IsDivisorOfForm Y.variety 3
    (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY := by
  have := Y.proper
  have he : (Y.morphism ≫ p) ≫ πX = Y.variety.structural := by rw [Category.assoc,e,Y.over_base]
  have hd : discr Y.variety (Y.morphism ≫ p) ≠ 0 := by
    rw [← discr_pull]
    exact (map_ne_zero _).mpr (base_discr_ne X p hn e)
  have hw := pull_top_ne (X := X) (Y := Y.variety) Y.fieldEquiv _ (base_form_ne X p hn e)
  rw [coords_pull] at hw
  obtain ⟨KY,hy,_⟩ := canonical_exists Y.variety (Y.morphism ≫ p)
    (birational_comp _ _ (model_birational Y)) Y.normal he hd hw
  rw [pull_top (X := X) (Y := Y.variety),coords_pull]
  exact ⟨KY,hy⟩

include e hK in
theorem discrepancy_eq (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    {KY : WeilDivisor Y.variety.scheme}
    (hy : IsDivisorOfForm Y.variety 3 (fieldPullback Y.fieldEquiv 3 (topWedge X (coords X p))) KY)
    (E : PrimeDivisor Y.variety.scheme) :
    letI := Y.proper
    (KY E : ℚ) - pullbackQCartier hn Y.morphism (rationalize X.scheme K + 0) hQ E =
      (normalSquareOrder (Y.morphism ≫ p) (birational_comp _ _ (model_birational Y))
        (normal_model Y.normal) E.1 E.2 : ℚ) / 2 := by
  have := Y.proper
  have he : (Y.morphism ≫ p) ≫ πX = Y.variety.structural := by rw [Category.assoc,e,Y.over_base]
  rw [pull_top (X := X) (Y := Y.variety),coords_pull] at hy
  have ho := canonical_order Y.variety _ (birational_comp _ p (model_birational Y)) Y.normal he hy E
  rw [pull_half X p hn e hK Y hQ E,ho]
  push_cast
  ring

include e hK in
theorem lc (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)) :
    IsLogCanonical X hn 3 (topWedge X (coords X p)) K 0 hQ := by
  refine ⟨hK,fun _ ↦ le_rfl,fun Y ↦ ?_⟩
  have := Y.proper
  obtain ⟨KY,hy⟩ := model_divisor X p hn e Y
  refine ⟨KY,hy,fun E ↦ ?_⟩
  rw [discrepancy_eq X p hn e hK Y hQ hy E]
  have h := (normal_log_canonical (Y.morphism ≫ p) (birational_comp _ _ (model_birational Y))
    (normal_model Y.normal) E.1 E.2).1
  unfold normalLogDiscrepancy at h
  linarith
