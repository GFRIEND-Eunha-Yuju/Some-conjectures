import TestVanish57Sections
import TestBranch57Wall

/-! The actual first wall gives a reduced, vertical difference of integral divisors
and a defect on *complete* section spaces. Only the difference is reduced;
no claim of principalization of the point ideal is made here. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set Q478.Discrepancy56
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry Positive.TheoremSix.Descent56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

/-- Choose a single rational parameter strictly to the left such that no
coefficient changes by more than one. No bound on denominators is needed. -/
lemma near_wall {S : Scheme.{0}} (A : RationalWeilDivisor S) (M : WeilDivisor S)
    (hm : ∀ E, 0 ≤ M E) {c : ℚ} (hc : 0 < c) :
    ∃ t : ℚ, 0 < t ∧ t < c ∧ ∀ E,
      rounded A M t E = rounded A M c E ∨
        (rounded A M t E = rounded A M c E + 1 ∧ 0 < M E) := by
  classical
  have hb : ∃ b : ℚ, 0 < b ∧ ∀ E, (M E : ℚ) ≤ b := by
    by_cases h : M.support.Nonempty
    · obtain ⟨F, _, hf⟩ := M.support.exists_max_image (fun E ↦ M E) h
      refine ⟨(M F : ℚ) + 1, by have h0 := hm F; positivity, ?_⟩
      intro E
      have hle : M E ≤ M F := by
        by_cases he : M E = 0
        · exact he ▸ hm F
        exact hf E (Finsupp.mem_support_iff.mpr he)
      exact le_trans (by exact_mod_cast hle : (M E : ℚ) ≤ M F) (le_add_of_nonneg_right zero_le_one)
    · refine ⟨1, zero_lt_one, fun E ↦ ?_⟩
      have hz : M E = 0 := by_contra fun hn ↦ h ⟨E, Finsupp.mem_support_iff.mpr hn⟩
      simp [hz]
  obtain ⟨b, hb, hub⟩ := hb
  let δ := min (c / 2) (1 / b)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδc : δ ≤ c / 2 := min_le_left _ _
  have hδb : δ * b ≤ 1 := (le_div_iff₀ hb).mp (min_le_right _ _)
  refine ⟨c - δ, by linarith, by linarith, fun E ↦ ?_⟩
  by_cases h : M E = 0
  · exact Or.inl (by simp [h])
  have hp := lt_of_le_of_ne (hm E) (Ne.symm h)
  have hl : rounded A M c E ≤ rounded A M (c - δ) E := by
    rw [rounded_apply, rounded_apply]
    apply Int.ceil_mono
    linarith [mul_pos hδ (show 0 < (M E : ℚ) by exact_mod_cast hp)]
  have hr : rounded A M (c - δ) E ≤ rounded A M c E + 1 := by
    rw [rounded_apply, rounded_apply, Int.ceil_le, Int.cast_add, Int.cast_one]
    linarith [Int.le_ceil (A E - c * (M E : ℚ)), mul_le_mul_of_nonneg_left (hub E) hδ.le]
  omega

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal) (Y : BirationalModel X)
    [Smooth Y.variety.structural] (x : X.scheme)

/-- A loss of Stein branches forces failure of degree multiplication on a
nonempty reduced divisor over the point. Both divisors still have their
original canonical and point-ideal formulas. -/
theorem ranks_of_loss (hx : IsClosed ({x} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x)
    (loss : JumpLoss hX Y x) :
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
      (KY M : WeilDivisor Y.variety.scheme) (c t : ℚ),
      IsDivisorOfForm X d ω K ∧
      IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
      (∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) ∧ 0 < t ∧ t < c ∧
      let A := discrepancy hX K hQ Y KY
      let D := rounded A M t
      let C := rounded A M c
      (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧
      (∀ E, 0 ≤ D E) ∧ (∃ E, C E = -1 ∧ D E = 0) ∧
      (∀ E : PrimeDivisor Y.variety.scheme, D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x)) ∧
      jumpRank Y.variety D C = 1 ∧
      ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z) (p : Z ⟶ Y.variety.scheme)
        (_ : IsFinite p) (_ : Etale p),
        letI := Y.proper
        let r := jumpRank (overBase (p ≫ Y.morphism)) (lift p D) (lift p C)
        r = Nat.card (branches (p ≫ Y.morphism) x) ∧ 0 < r ∧ r ∣ sheetDegree p ∧
          2 * r ≤ sheetDegree p ∧ r < sheetDegree p := by
  obtain ⟨d, dim, ω, K, hQ, KY, M, c, hK, hY, hm, hc, hl, ⟨E, hE⟩, hb, hbase, hr,
    Z, iz, nz, p, fp, ep, _, _, ht, J, hJ, _, hdim, hbad⟩ := loss
  have := Y.proper
  have := dominant p
  let A := discrepancy hX K hQ Y KY
  obtain ⟨M', hm'⟩ := point_orders Y.morphism Y.normal x hx hxg
  have he : M = M' := Finsupp.ext (fun F ↦ (hm F).unique (hm' F).1)
  subst M'
  obtain ⟨t, ht0, htc, hstep⟩ := near_wall A M (fun F ↦ (hm' F).2.1) hc
  let D := rounded A M t
  let C := rounded A M c
  have hd := rounded_at_prime hX Y hQ hK hY hm ht0.le
  have hcrit := rounded_at_prime hX Y hQ hK hY hm hc.le
  have hdiff (F : PrimeDivisor Y.variety.scheme) :
      D F = C F ∨ (D F = C F + 1 ∧ Y.morphism F.1 = x) := by
    exact (hstep F).imp id fun h ↦ ⟨h.1, (hm' F).2.2.mp h.2⟩
  have hneg : C E = -1 := by
    change rounded (discrepancy hX K hQ Y KY) M c E = -1
    rw [rounded_apply, hE]; norm_num
  have hbefore (s : Γ(X.scheme, ⊤)) : passes D (Y.morphism.appTop s) := by
    by_cases hs : s = 0
    · exact Or.inl (by rw [hs, map_zero])
    exact Or.inr fun F ↦ add_nonneg (ord_nonneg_of_section _ ⊤ _
      (pull_nonzero Y.morphism s hs) F.1 trivial) (hb t htc F)
  have hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z) :=
    fun z ↦ normal_of_smooth (p ≫ Y.variety.structural) z
  have h1 := ht t htc
  rw [rounded_etale Y.normal hZ p hX Y.morphism _ hQ KY M t] at h1
  simp only [rounded_etale Y.normal hZ p hX Y.morphism _ hQ KY M c] at hJ
  have hr0 := rank_base hX Y D C hd hcrit _ hbefore hbase
  have hr1 := rank_cover hX Y p hZ D C hd hcrit J h1 hJ
  refine ⟨d, dim, ω, K, hQ, KY, M, c, t, hK, hY, hm, ht0, htc, hl, hb t htc,
    ⟨E, hneg, ?_⟩, hdiff, hr0.trans hr, Z, iz, nz, p, fp, ep, hr1.trans hdim, ?_⟩
  · have hpos : 0 ≤ D E := hb t htc E
    have h := hdiff E
    change D E = 0
    omega
  · rw [hr1]
    exact hbad

#print axioms near_wall
#print axioms ranks_of_loss
end Q478.Vanish57
