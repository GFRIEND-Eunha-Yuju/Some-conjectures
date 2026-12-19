import TestDiscrepancy56Propagation

/-! The actual discrepancy and point-ideal pullbacks on the source of the cover.
No connectedness premise on the exceptional fibre. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

variable {X : ComplexVariety} [IsAffine X.scheme]

/-- Even one negative coefficient suffices to test *every* branch, by propagation. -/
theorem test_fibre (hX : X.IsNormal) (Y : BirationalModel X)
    {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
    (hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))
    (D : WeilDivisor Y.variety.scheme) (hmin : ∀ E, -1 ≤ D E) (hne : ∃ E, D E = -1)
    (hcen : ∀ E : PrimeDivisor Y.variety.scheme, D E = -1 → Y.morphism E.1 = x)
    (s : Γ(Z, ⊤)) :
    passes (lift p D) s ↔ s ∈ ⨅ b : branches (p ≫ Y.morphism) x, b.1.asIdeal := by
  have := Y.proper
  have := dominant p
  rw [Ideal.mem_iInf]
  by_cases hs : s = 0
  · exact iff_of_true (Or.inl hs) (fun b ↦ hs.symm ▸ b.1.asIdeal.zero_mem)
  rw [passes, or_iff_right hs]
  constructor
  · intro h b
    obtain ⟨E, he⟩ := hne
    obtain ⟨b, hb⟩ := b
    change s ∈ b.asIdeal
    rw [every_point_algebraic hX Y p x hx E.1 (hcen E he)] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    have ez : p z = E.1 := hz
    let F : PrimeDivisor Z := ⟨z, (p.coheight_of_flat_locallyQuasiFinite z).symm.trans
      (by rw [ez]; exact E.2)⟩
    have ho := h F
    rw [lift_apply, show down p F = E from Subtype.ext ez, he] at ho
    rw [toSpec_mem]
    intro hunit
    rw [(ord_eq_zero_iff_basicOpen hn _ hs F).mpr hunit] at ho
    omega
  · intro h F
    have ho := ord_nonneg_of_section Z ⊤ s hs F.1 trivial
    rw [lift_apply]
    have hb := hmin (down p F)
    by_cases he : D (down p F) = -1
    · have hm : Z.toSpecΓ F.1 ∈ branches (p ≫ Y.morphism) x := by
        rw [branches_eq]
        exact ⟨F.1, hcen _ he, rfl⟩
      have h' := (toSpec_mem s F.1).mp (h ⟨_, hm⟩)
      have hne' := (ord_eq_zero_iff_basicOpen hn _ hs F).not.mpr h'
      omega
    · omega

/-- One wall works for all integral finite étale covers simultaneously. The input is
exactly the strict zero-boundary inequality for canonical divisors of the given form.
The upstairs test uses the composite Q-Cartier pullback and the actual orders of the
point ideal, not a choice of branch weights or a fibre connectedness hypothesis. -/
theorem klt_evaluation (hX : X.IsNormal) (d : ℕ) (ω : RationalTopForms X d)
    (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (hklt : IsDivisorOfForm X d ω K ∧
      ∀ Y : BirationalModel X, Smooth Y.variety.structural →
        ∃ KY : WeilDivisor Y.variety.scheme,
          IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
          ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
            pullbackQCartier hX Y.morphism (rationalize X.scheme K + 0) hQ E)
    (Y : BirationalModel X) [Smooth Y.variety.structural]
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x)
    (hd : ∃ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 = x) :
    ∃ (KY M : WeilDivisor Y.variety.scheme) (c : ℚ),
      IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
      (∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧
        (0 < M E ↔ Y.morphism E.1 = x)) ∧ 0 < c ∧
      let A := discrepancy hX K hQ Y KY
      (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧ (∃ E, A E - c * (M E : ℚ) = -1) ∧
      (∀ t : ℚ, t < c → ∀ E, 0 ≤ rounded A M t E) ∧
      (∀ s : Γ(X.scheme, ⊤), passes (rounded A M c) (Y.morphism.appTop s) ↔
        s ∈ (X.scheme.toSpecΓ x).asIdeal) ∧
      ∀ {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
        (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p],
        letI := dominant p
        let B := rationalize Z (lift p KY) -
          pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ
        (∀ F, IsLeast (ordersAt (p ≫ Y.morphism) x F) (lift p M F)) ∧
        (∀ t : ℚ, t < c → ∀ s : Γ(Z, ⊤), passes (rounded B (lift p M) t) s) ∧
        (∀ s : Γ(Z, ⊤), passes (rounded B (lift p M) c) s ↔
          s ∈ ⨅ b : branches (p ≫ Y.morphism) x, b.1.asIdeal) := by
  have := Y.proper
  obtain ⟨KY, hKY, hk⟩ := hklt.2 Y inferInstance
  obtain ⟨M, hm⟩ := point_orders Y.morphism Y.normal x hx hxg
  let A := discrepancy hX K hQ Y KY
  have hA : ∀ E, -1 < A E := fun E ↦ hk E
  obtain ⟨F, hf⟩ := hd
  obtain ⟨c, hc, ⟨E, he⟩, hle, hb, hj⟩ := first_wall A M hA (fun E ↦ (hm E).2.1)
    ⟨F, (hm F).2.2.mpr hf⟩
  have hmin := fun F ↦ (hj F).1
  have hne : ∃ F, rounded A M c F = -1 := ⟨E, (hj E).2.1.mpr he⟩
  have hcen := fun F h ↦ (hm F).2.2.mp ((hj F).2.2 h)
  refine ⟨KY, M, c, hKY, hm, hc, hle, ⟨E, he⟩, hb,
    base_kernel Y.normal Y.morphism x _ hmin hne hcen, ?_⟩
  intro Z _ _ p _ _
  have hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z) :=
    fun z ↦ normal_of_smooth (p ≫ Y.variety.structural) z
  have := dominant p
  have eq := rounded_etale Y.normal hn p hX Y.morphism _ hQ KY M
  refine ⟨fun F ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rw [ordersAt_etale Y.normal hn p Y.morphism x F]
    exact (hm _).1
  · rw [eq t]
    exact before p _ (hb t ht)
  · rw [eq c]
    exact test_fibre hX Y hn p x hx _ hmin hne hcen

#check klt_evaluation
#print axioms test_fibre
#print axioms klt_evaluation
end Q478.Discrepancy56
