import TestDiscrepancy56Stein
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-! From the zero-boundary discrepancy inequalities to the actual Stein evaluation ideal. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

section Lift
variable {Z Y X : Scheme.{0}}

def down (p : Z ⟶ Y) [IsFinite p] [Etale p] (F : PrimeDivisor Z) : PrimeDivisor Y :=
  ⟨p F.1, (p.coheight_of_flat_locallyQuasiFinite F.1).trans F.2⟩

/-- Coefficient pullback of a Weil divisor through an étale map (index one). -/
def lift (p : Z ⟶ Y) [IsFinite p] [Etale p] (D : WeilDivisor Y) : WeilDivisor Z := by
  classical
  refine Finsupp.ofSupportFinite (fun F ↦ D (down p F)) ?_
  have hf := p.finite_preimage (D.support.finite_toSet.image Subtype.val)
  apply (hf.preimage (Subtype.val_injective (p := fun z : Z ↦ Order.coheight z = 1)).injOn).subset
  exact fun F h ↦ ⟨down p F, Finsupp.mem_support_iff.mpr h, rfl⟩

@[simp] lemma lift_apply (p : Z ⟶ Y) [IsFinite p] [Etale p] (D : WeilDivisor Y)
    (F : PrimeDivisor Z) : lift p D F = D (down p F) := rfl

lemma toSpec_mem (s : Γ(Z, ⊤)) (z : Z) : s ∈ (Z.toSpecΓ z).asIdeal ↔ z ∉ Z.basicOpen s := by
  rw [← Z.toSpecΓ_preimage_basicOpen]
  exact (not_not (a := s ∈ (Z.toSpecΓ z).asIdeal)).symm

/-- Intersecting sections of `O(D)` with regular functions sees just the *negative*
part. No assertion that the entire rounding jump is reduced. -/
theorem lift_kernel [IsAffine X] [IsIntegral Z] [IsNoetherian Z]
    (hn : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z))
    (f : Y ⟶ X) [IsProper f] (p : Z ⟶ Y) [IsFinite p] [Etale p]
    (x : X) (hx : IsClosed ({x} : Set X)) (hc : _root_.IsPreconnected (f ⁻¹' {x}))
    (D : WeilDivisor Y) (hmin : ∀ E, -1 ≤ D E) (hne : ∃ E, D E = -1)
    (hcen : ∀ E : PrimeDivisor Y, D E = -1 → f E.1 = x) (s : Γ(Z, ⊤)) :
    passes (lift p D) s ↔ s ∈ ⨅ b : branches (p ≫ f) x, b.1.asIdeal := by
  rw [Ideal.mem_iInf]
  by_cases hs : s = 0
  · exact iff_of_true (Or.inl hs) (fun b ↦ hs.symm ▸ b.1.asIdeal.zero_mem)
  rw [passes, or_iff_right hs]
  constructor
  · intro h b
    obtain ⟨E, he⟩ := hne
    obtain ⟨b, hb⟩ := b
    change s ∈ b.asIdeal
    rw [every_point f p x hx hc E.1 (hcen E he)] at hb
    obtain ⟨z, hz, hz'⟩ := hb
    have ez : p z = E.1 := hz
    let F : PrimeDivisor Z := ⟨z, (p.coheight_of_flat_locallyQuasiFinite z).symm.trans
      (by rw [ez]; exact E.2)⟩
    have ho := h F
    rw [lift_apply, show down p F = E from Subtype.ext ez, he] at ho
    rw [← hz', toSpec_mem]
    intro hunit
    rw [(ord_eq_zero_iff_basicOpen hn _ hs F).mpr hunit] at ho
    omega
  · intro h F
    have ho := ord_nonneg_of_section Z ⊤ s hs F.1 trivial
    rw [lift_apply]
    have hb := hmin (down p F)
    by_cases he : D (down p F) = -1
    · have hm : Z.toSpecΓ F.1 ∈ branches (p ≫ f) x := by
        rw [branches_eq]
        exact ⟨F.1, hcen _ he, rfl⟩
      have h' := (toSpec_mem s F.1).mp (h ⟨_, hm⟩)
      have hne' := (ord_eq_zero_iff_basicOpen hn _ hs F).not.mpr h'
      omega
    · omega

lemma before [IsIntegral Z] [IsNoetherian Z] (p : Z ⟶ Y) [IsFinite p] [Etale p]
    (D : WeilDivisor Y) (he : ∀ E, 0 ≤ D E) (s : Γ(Z, ⊤)) : passes (lift p D) s := by
  by_cases h : s = 0
  · exact Or.inl h
  exact Or.inr fun F ↦ add_nonneg (ord_nonneg_of_section Z ⊤ s h F.1 trivial) (he (down p F))

lemma base_kernel [IsIntegral Y] [IsNoetherian Y] [IsIntegral X]
    (hn : ∀ z : Y, IsIntegrallyClosed (Y.presheaf.stalk z)) (f : Y ⟶ X) [IsDominant f]
    (x : X) (D : WeilDivisor Y) (hmin : ∀ E, -1 ≤ D E) (hne : ∃ E, D E = -1)
    (hcen : ∀ E : PrimeDivisor Y, D E = -1 → f E.1 = x) (s : Γ(X, ⊤)) :
    passes D (f.appTop s) ↔ s ∈ (X.toSpecΓ x).asIdeal := by
  by_cases hs : s = 0
  · rw [hs, map_zero]
    exact iff_of_true (Or.inl rfl) (Ideal.zero_mem _)
  have hu := pull_nonzero f s hs
  rw [passes, or_iff_right hu, toSpec_mem]
  have hv (E : PrimeDivisor Y) (he : D E = -1) :
      Y.ord (Y.germToFunctionField ⊤ (f.appTop s)) E.1 = 0 ↔ x ∈ X.basicOpen s := by
    rw [ord_eq_zero_iff_basicOpen hn _ hu, ← Scheme.preimage_basicOpen_top, ← hcen E he]
    rfl
  constructor
  · intro h hx
    obtain ⟨E, he⟩ := hne
    have ho := h E
    rw [(hv E he).mpr hx, he] at ho
    omega
  · intro h E
    have ho := ord_nonneg_of_section Y ⊤ _ hu E.1 trivial
    have := hmin E
    by_cases he : D E = -1
    · have := (hv E he).not.mpr h
      omega
    · omega
end Lift

variable {X : ComplexVariety} [IsAffine X.scheme]

/-- Keep the actual `pullbackQCartier`, so the subsequent vanishing calculation has the
same form, index and model as the input. -/
def discrepancy (hX : X.IsNormal) (K : WeilDivisor X.scheme)
    (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (Y : BirationalModel X) (KY : WeilDivisor Y.variety.scheme) :
    RationalWeilDivisor Y.variety.scheme :=
  rationalize Y.variety.scheme KY -
    pullbackQCartier hX Y.morphism (rationalize X.scheme K + 0) hQ

/-- A single wall, *independent of the cover*. Below it all regular sections pass; at it
one gets exactly the maximal ideal downstairs and the intersection of the actual Stein
maximal ideals upstairs. This does not assume a local vanishing or descent statement. -/
theorem klt_jump (hX : X.IsNormal) (d : ℕ) (ω : RationalTopForms X d)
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
        (∀ t : ℚ, t < c → ∀ s : Γ(Z, ⊤), passes (lift p (rounded A M t)) s) ∧
        (_root_.IsPreconnected (Y.morphism ⁻¹' {x}) → ∀ s : Γ(Z, ⊤),
          passes (lift p (rounded A M c)) s ↔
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
  exact ⟨fun t ht ↦ before p _ (hb t ht), fun conn ↦
    lift_kernel hn Y.morphism p x hx conn _ hmin hne hcen⟩

#check klt_jump
#print axioms klt_jump
#print axioms passes_iff
end Q478.Discrepancy56
