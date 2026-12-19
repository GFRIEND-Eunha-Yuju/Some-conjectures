import TestVanish57Boundary

/-! A common log wall for the *specified* all-model klt witness. The cover is
quantified last. Neither its choice nor its number of branches enters the wall. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {X : ComplexVariety} (hX : X.IsNormal)

/-- Exactly the body of `ZeroKlt`, before existentially binding the form. -/
def FixedKlt (d : ℕ) (ω : RationalTopForms X d) (K : WeilDivisor X.scheme)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)) : Prop :=
  IsDivisorOfForm X d ω K ∧
    ∀ Y : BirationalModel X, Smooth Y.variety.structural →
      ∃ KY : WeilDivisor Y.variety.scheme,
        IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
        ∀ E : PrimeDivisor Y.variety.scheme, (-1 : ℚ) < (KY E : ℚ) -
          pullbackQCartier hX Y.morphism (rationalize X.scheme K + 0) hQ E

variable [IsAffine X.scheme] (Y : BirationalModel X) (x : X.scheme)
    (hx : IsClosed ({x} : Set X.scheme)) (hxg : genericPoint X.scheme ≠ x)

/-- The same two rational parameters work for all integral finite étale covers.
The displayed rank is the quotient of complete section spaces, not just
an evaluation on sections pulled back from the base. -/
def UniformWall (d : ℕ) (ω : RationalTopForms X d) (K : WeilDivisor X.scheme)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)) : Prop :=
  ∃ (KY M : WeilDivisor Y.variety.scheme) (c t : ℚ),
    IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
    (∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧
      (0 < M E ↔ Y.morphism E.1 = x)) ∧ 0 < t ∧ t < c ∧
    let A := discrepancy hX K hQ Y KY
    let D := rounded A M t
    let C := rounded A M c
    (∃ (n : ℕ) (V : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC V ∧
      (∀ k, IsIrreducible ((V k).support : Set Y.variety.scheme)) ∧
      ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (V k).support) → A E = 0 ∧ M E = 0) ∧
    (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧
    (∀ u : ℚ, u < c → ∀ E, 0 ≤ rounded A M u E) ∧
    (∃ E, A E - c * (M E : ℚ) = -1 ∧ C E = -1 ∧ D E = 0) ∧
    (∀ E : PrimeDivisor Y.variety.scheme, D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x)) ∧
    jumpRank Y.variety D C = 1 ∧
    ∀ {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z] (p : Z ⟶ Y.variety.scheme)
      [IsFinite p] [Etale p],
      letI := Y.proper
      jumpRank (overBase (p ≫ Y.morphism)) (lift p D) (lift p C) =
        Nat.card (branches (p ≫ Y.morphism) x)

include hxg in
theorem fixed_wall [Smooth Y.variety.structural] (log : LogPoint Y x hx)
    (d : ℕ) (ω : RationalTopForms X d) (K : WeilDivisor X.scheme)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (hk : FixedKlt hX d ω K hQ) : UniformWall hX Y x d ω K hQ := by
  obtain ⟨KY,M,c,hY,hm,hc,hl,⟨E,hE⟩,hb,hbase,cov⟩ :=
    klt_evaluation hX d ω K hQ hk Y x hx hxg (log_prime Y x hx log)
  have := Y.proper
  let A := discrepancy hX K hQ Y KY
  obtain ⟨t,ht0,htc,hstep⟩ := near_wall A M (fun F ↦ (hm F).2.1) hc
  let D := rounded A M t
  let C := rounded A M c
  have ho := fun F ↦ (hm F).1
  have hd := rounded_at_prime hX Y hQ hk.1 hY ho ht0.le
  have hcrit := rounded_at_prime hX Y hQ hk.1 hY ho hc.le
  have hdiff (F : PrimeDivisor Y.variety.scheme) :
      D F = C F ∨ (D F = C F + 1 ∧ Y.morphism F.1 = x) :=
    (hstep F).imp id fun h ↦ ⟨h.1, (hm F).2.2.mp h.2⟩
  have hneg : C E = -1 := by
    change rounded (discrepancy hX K hQ Y KY) M c E = -1
    rw [rounded_apply, hE]; norm_num
  have hbefore (s : Γ(X.scheme, ⊤)) : passes D (Y.morphism.appTop s) := by
    by_cases hs : s = 0
    · exact Or.inl (by rw [hs, map_zero])
    exact Or.inr fun F ↦ add_nonneg (ord_nonneg_of_section _ ⊤ _
      (pull_nonzero Y.morphism s hs) F.1 trivial) (hb t htc F)
  refine ⟨KY,M,c,t,hY,hm,ht0,htc,log_support Y x hx log hX hxg hQ hk.1 hY ho,
    hl,hb,⟨E,hE,hneg,?_⟩,hdiff,?_,?_⟩
  · have hpos : 0 ≤ D E := hb t htc E
    have h := hdiff E
    change D E = 0
    omega
  · exact (rank_base hX Y D C hd hcrit _ hbefore hbase).trans (base_dimension x hx)
  intro Z _ _ p _ _
  have := dominant p
  have hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z) :=
    fun z ↦ normal_of_smooth (p ≫ Y.variety.structural) z
  obtain ⟨_,ht,hJ⟩ := cov p
  have h1 := ht t htc
  rw [rounded_etale Y.normal hZ p hX Y.morphism _ hQ KY M t] at h1
  simp only [rounded_etale Y.normal hZ p hX Y.morphism _ hQ KY M c] at hJ
  exact (rank_cover hX Y p hZ D C hd hcrit _ h1 (fun s ↦ (hJ s).symm)).trans
    (branch_dimension (p ≫ Y.morphism) x hx)

#print axioms FixedKlt
#print axioms UniformWall
#print axioms fixed_wall
end Q478.Vanish57
