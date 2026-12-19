import TestDiscrepancy56Degree

/-! The obstruction is a strict defect in the dimension of a specific discrepancy
quotient, not an assumed comparison map, descent datum or ramification condition. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set Polynomial
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

lemma values_bound {ι : Type} [Fintype ι] (P : ℂ[X]) (hp : P.Monic) (a : ι → ℂ)
    (ha : Function.Injective a) (hr : ∀ i, P.eval (a i) = 0) : Fintype.card ι ≤ P.natDegree := by
  classical
  have hdiv : (∏ i, (X - C (a i))) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · exact fun i _ j _ hij ↦ pairwise_coprime_X_sub_C ha hij
    · exact fun i _ ↦ dvd_iff_isRoot.mpr (hr i)
  simpa using natDegree_le_of_dvd hdiv hp.ne_zero

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) [Smooth Y.variety.structural]
    {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z] (p : Z ⟶ Y.variety.scheme)
    [IsFinite p] [Etale p] (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))

include hX hx in
/-- No flatness of the Stein part is assumed. If the upper bound on the number of
closed points is attained then the actual finite map is unramified at each of them. -/
theorem stein_bound :
    let g := p ≫ Y.morphism
    letI := g.appTop.hom.toAlgebra
    IsFinite (Spec.map g.appTop) ∧ Nat.card (branches g x) ≤ sheetDegree p ∧
      (sheetDegree p ≤ Nat.card (branches g x) →
        ∀ b : branches g x, Algebra.IsUnramifiedAt Γ(X.scheme, ⊤) b.1.asIdeal) := by
  classical
  have := Y.proper
  let g := p ≫ Y.morphism
  let := g.appTop.hom.toAlgebra
  have hf : (branches g x).Finite := by rw [branches_eq]; exact finite_values g x hx
  let := hf.fintype
  obtain ⟨hfi, hm⟩ := stein_finite_equations hX Y p
  obtain ⟨e, v, he, hk, t, ht⟩ := evaluations g x hx
  refine ⟨(IsFinite.SpecMap_iff _).mpr hfi, ?_, ?_⟩
  · obtain ⟨P, hP, hn, hz⟩ := hm t
    rw [Nat.card_eq_fintype_card]
    refine le_trans (values_bound _ (hP.map e) _ ht ?_) ((hP.natDegree_map e).le.trans hn)
    intro i
    rw [Polynomial.eval_map, ← he i, ← Polynomial.hom_eval₂]
    change v i (aeval t P) = 0
    rw [hz, map_zero]
  · intro h b
    rw [Nat.card_eq_fintype_card] at h
    apply unramified_of_many_values e v he t ht _ b _ (hk b)
    intro u
    obtain ⟨P, hp, hl, he⟩ := hm u
    exact ⟨P, hp, hl.trans h, he⟩

omit [Smooth Y.variety.structural] in
include hx in
lemma base_dimension :
    letI := (scalars X).toAlgebra
    Module.finrank ℂ (Γ(X.scheme, ⊤) ⧸ (X.scheme.toSpecΓ x).asIdeal) = 1 := by
  let := (scalars X).toAlgebra
  let m := (X.scheme.toSpecΓ x).asIdeal
  have : m.IsMaximal := closed_maximal x hx
  let a : ℂ ≃ₐ[ℂ] (Γ(X.scheme, ⊤) ⧸ m) :=
    { RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral _
        (residue_base _ scalars_ft m)) with commutes' := fun _ ↦ rfl }
  exact a.toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self ℂ)

/-- The ideals below are determined by the actual order tests via the displayed
biconditionals. Their dimensions do not refer to any chosen finite detector. -/
theorem klt_stein (hX : X.IsNormal) (d : ℕ) (ω : RationalTopForms X d)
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
      (∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) ∧ 0 < c ∧
      let A := discrepancy hX K hQ Y KY
      (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧ (∃ E, A E - c * (M E : ℚ) = -1) ∧
      (∀ t : ℚ, t < c → ∀ E, 0 ≤ rounded A M t E) ∧
      (∀ s : Γ(X.scheme, ⊤), passes (rounded A M c) (Y.morphism.appTop s) ↔
        s ∈ (X.scheme.toSpecΓ x).asIdeal) ∧
      (letI := (scalars X).toAlgebra
       Module.finrank ℂ (Γ(X.scheme, ⊤) ⧸ (X.scheme.toSpecΓ x).asIdeal) = 1) ∧
      ∀ {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
        (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p],
        letI := dominant p
        let g := p ≫ Y.morphism
        letI := g.appTop.hom.toAlgebra
        letI := (g.appTop.hom.comp (scalars X)).toAlgebra
        let B := rationalize Z (lift p KY) -
          pullbackQCartier hX g (rationalize X.scheme K + 0) hQ
        IsFinite (Spec.map g.appTop) ∧
        (∀ F, IsLeast (ordersAt g x F) (lift p M F)) ∧
        (∀ t : ℚ, t < c → ∀ s : Γ(Z, ⊤), passes (rounded B (lift p M) t) s) ∧
        ∃ J : Ideal Γ(Z, ⊤), (∀ s, s ∈ J ↔ passes (rounded B (lift p M) c) s) ∧
          J = (⨅ b : branches g x, b.1.asIdeal) ∧
          Module.finrank ℂ (Γ(Z, ⊤) ⧸ J) = Nat.card (branches g x) ∧
          Module.finrank ℂ (Γ(Z, ⊤) ⧸ J) ≤ sheetDegree p ∧
          (sheetDegree p ≤ Module.finrank ℂ (Γ(Z, ⊤) ⧸ J) →
            ∀ b : branches g x, Algebra.IsUnramifiedAt Γ(X.scheme, ⊤) b.1.asIdeal) := by
  have := Y.proper
  obtain ⟨KY, M, c, hky, hm, hc, hl, he, hb, hbase, hcov⟩ :=
    klt_evaluation hX d ω K hQ hklt Y x hx hxg hd
  refine ⟨KY, M, c, hky, fun E ↦ (hm E).1, hc, hl, he, hb, hbase, base_dimension x hx, ?_⟩
  intro Z _ _ p _ _
  obtain ⟨ho, ht, hj⟩ := hcov p
  obtain ⟨hfin, hbd, hu⟩ := stein_bound hX Y p x hx
  have hdim := branch_dimension (p ≫ Y.morphism) x hx
  exact ⟨hfin, ho, ht, _, fun s ↦ (hj s).symm, rfl, hdim, hdim.le.trans hbd,
    fun hh ↦ hu (hh.trans hdim.le)⟩

#print axioms stein_bound
#print axioms base_dimension
#print axioms klt_stein
#check klt_stein
end Q478.Discrepancy56
