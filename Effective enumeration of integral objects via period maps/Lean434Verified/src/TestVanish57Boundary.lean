import TestVanish57Principal

/-! One strict normal crossings boundary for both the exceptional locus and
all primes of the schematic point ideal. Components not over the point are
allowed: the discrepancy may be fractional there. -/
noncomputable section
namespace Q478.Vanish57
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.TheoremSeven.Cone55
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

variable {X : ComplexVariety} (Y : BirationalModel X) (x : X.scheme)
    (hx : IsClosed ({x} : Set X.scheme))

/-- The schematic Cartier condition is separate from support control. -/
def LogPoint : Prop :=
  ((pointIdeal x hx).comap Y.morphism).IsCartier ∧
  ∃ (n : ℕ) (V : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC V ∧
    (∀ k, IsIrreducible ((V k).support : Set Y.variety.scheme)) ∧
    ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (V k).support) →
      Order.coheight (Y.morphism E.1) = 1 ∧ Y.morphism E.1 ≠ x

/-- Start on an arbitrary smooth projective modification of an affine variety.
Resolving only the complement of the point fibre would not control other
exceptional primes. Instead shrink a common isomorphism open first. -/
theorem log_refinement [IsAffine X.scheme] [IsProjective Y.morphism]
    [Smooth Y.variety.structural] (hxg : genericPoint X.scheme ≠ x) :
    ∃ (W : BirationalModel X) (q : W.variety.scheme ⟶ Y.variety.scheme),
      IsProjective q ∧ Surjective q ∧ Birat q ∧ W.morphism = q ≫ Y.morphism ∧
      IsProjective W.morphism ∧ Smooth W.variety.structural ∧ LogPoint W x hx := by
  have := Y.proper
  have := IsProjective.isQuasiProjective Y.morphism
  have : IsQuasiProjective X.structural := IsQuasiProjective.of_affine _
  have : IsQuasiProjective Y.variety.structural := by
    rw [← Y.over_base]; exact IsQuasiProjective.comp _ _
  have b := birat_of_over Y.morphism (model_birational Y)
  obtain ⟨U, a, oa, da, ofa, dfa⟩ := b
  let V : X.scheme.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  let T := (a ≫ Y.morphism) ⁻¹ᵁ V
  have dv : Dense (V : Set X.scheme) := V.isOpen.dense ⟨genericPoint X.scheme, hxg⟩
  have dt : IsDominant T.ι := by
    constructor
    rw [DenseRange, T.range_ι]
    exact dv.preimage (a ≫ Y.morphism).isOpenMap
  let i := T.ι ≫ a
  have hi : IsOpenImmersion (i ≫ Y.morphism) := by
    unfold i; rw [Category.assoc]; infer_instance
  have di : IsDominant (i ≫ Y.morphism) := by
    unfold i; rw [Category.assoc]; infer_instance
  have away : x ∉ range (i ≫ Y.morphism) := by
    rintro ⟨u, hu⟩
    exact u.property hu
  let I := (pointIdeal x hx).comap Y.morphism
  have unit : I.comap i = ⊤ := by
    unfold I; rw [← Scheme.IdealSheafData.comap_comp]; exact away_point x hx _ away
  obtain ⟨Z, q, j, pq, bq, sq, oj, dj, eq, hc, n, D, snc, ir, off⟩ :=
    principal Y.variety.structural i i.denseRange inferInstance I unit
  have := IsProjective.isProper q
  let f := q ≫ Y.morphism
  have pf : IsProjective f := IsProjective.comp _ _
  have := IsProjective.isProper f
  have : IsDominant j := ⟨dj⟩
  have ef : j ≫ f = i ≫ Y.morphism := by rw [show f = q ≫ Y.morphism from rfl, ← Category.assoc, eq]
  have : IsOpenImmersion (j ≫ f) := by rw [ef]; exact hi
  have : IsDominant (j ≫ f) := by rw [ef]; exact di
  have : Nonempty T.toScheme := (j ≫ f).denseRange.nonempty
  have := isIntegral_of_isOpenImmersion (j ≫ f)
  have := irreducibleSpace_of_isDominant j
  have ef' : f ≫ X.structural = q ≫ Y.variety.structural := by
    rw [show f = q ≫ Y.morphism from rfl, Category.assoc, Y.over_base]
  rw [← ef'] at snc
  have := snc.smooth
  have := (f ≫ X.structural).isIntegral_of_smooth
  have bo : Scheme.BirationalOver f (𝟙 X.scheme) :=
    (j.birationalOver f _ rfl).symm.trans ((j ≫ f).birationalOver _ _ (Category.comp_id _))
  let W := makeModel (X := X) (Y := overBase f) (normal_of_smooth (f ≫ X.structural)) f bo rfl
  refine ⟨W, q, pq, sq, bq, rfl, pf, snc.smooth, ?_, n, D, snc, ir, ?_⟩
  · change ((pointIdeal x hx).comap (q ≫ Y.morphism)).IsCartier
    rw [Scheme.IdealSheafData.comap_comp]; exact hc
  · intro E hE
    obtain ⟨u, hu⟩ := (off E.1).mpr hE
    change Order.coheight (f E.1) = 1 ∧ f E.1 ≠ x
    rw [← hu, ← Scheme.Hom.comp_apply]
    refine ⟨(coheight_eq_of_isOpenImmersion _).trans ((coheight_eq_of_isOpenImmersion j).symm.trans ?_), ?_⟩
    · rw [hu]; exact E.2
    · rw [ef]; exact fun h ↦ away ⟨u, h⟩

/-- Obtain the required prime without any assertion of reducedness of the fibre. -/
theorem log_prime (h : LogPoint Y x hx) : ∃ E : PrimeDivisor Y.variety.scheme, Y.morphism E.1 = x := by
  have := Y.proper
  have := surjective_of_isDominant_of_isClosed_range Y.morphism Y.morphism.isClosedMap.isClosed_range
  obtain ⟨z, hz⟩ := Y.morphism.surjective x
  obtain ⟨y, _, hy⟩ := Scheme.IdealSheafData.exists_maximal_ge ((over_point x hx Y.morphism z).mpr hz)
  exact ⟨⟨y, h.1.coheight hy⟩, (over_point x hx Y.morphism y).mp hy.1⟩

/-- The very same boundary controls the *whole* rational discrepancy and
point weights, hence both fractional parts, not just the reduced difference. -/
theorem log_support [IsAffine X.scheme] (h : LogPoint Y x hx) (hX : X.IsNormal)
    (hxg : genericPoint X.scheme ≠ x) {d : ℕ} {ω : RationalTopForms X d}
    {K : WeilDivisor X.scheme} (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    {KY M : WeilDivisor Y.variety.scheme} (hK : IsDivisorOfForm X d ω K)
    (hY : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) :
    ∃ (n : ℕ) (V : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC V ∧
      (∀ k, IsIrreducible ((V k).support : Set Y.variety.scheme)) ∧
      ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (V k).support) →
        discrepancy hX K hQ Y KY E = 0 ∧ M E = 0 := by
  obtain ⟨_, n, V, snc, ir, off⟩ := h
  obtain ⟨N, hn⟩ := point_orders Y.morphism Y.normal x hx hxg
  refine ⟨n, V, snc, ir, fun E he ↦ ?_⟩
  obtain ⟨hp, ha⟩ := off E he
  refine ⟨discrepancy_at_prime hX Y hQ hK hY E hp, ?_⟩
  rw [(hm E).unique (hn E).1]
  exact le_antisymm (le_of_not_gt (mt (hn E).2.2.mp ha)) (hn E).2.1

#print axioms log_refinement
#print axioms log_prime
#print axioms log_support
end Q478.Vanish57
