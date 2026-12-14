import Q474.Counter.IndexWeight

/-! Uniform reduction for an arbitrary set of equations over an affine
coordinate ring. A radical relation uses only finitely many coefficients. -/

open OAI.NumberTheory.Transcendence.Arith Filter
open scoped NumberField Classical

namespace Q474.Counter
variable {K R ι : Type} [Field K] [NumberField K] [CommRing R]

theorem radical_of_fields (S : Set R) (f : R)
    (h : ∀ (F : Type) [Field F] (e : R →+* F), (∀ p ∈ S, e p = 0) → e f = 0) :
    f ∈ (Ideal.span S).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  intro I hI
  letI : I.IsPrime := hI.2
  let e := (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)
  have he (x : R) : e x = 0 ↔ x ∈ I := by
    change algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) (Ideal.Quotient.mk I x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
  exact (he f).mp (h _ e fun a ha => (he _).mpr (hI.1 (Ideal.subset_span ha)))

theorem cofinite_reduction (S : Set R) (f : R) (hf : f ∈ (Ideal.span S).radical)
    (test : FinPlace K → (R →+* K) → Prop)
    (hb : ∀ a, ∀ᶠ v in cofinite, ∀ e, test v e → v.valuation K (e a) ≤ 1) :
    ∀ᶠ v in cofinite, ∀ e, test v e →
      (∀ a ∈ S, v.valuation K (e a) < 1) → v.valuation K (e f) < 1 := by
  have ht (x : R) (hx : x ∈ Submodule.span R S) :
      ∀ᶠ v in cofinite, ∀ e, test v e →
        (∀ a ∈ S, v.valuation K (e a) < 1) → v.valuation K (e x) < 1 := by
    induction hx using Submodule.span_induction with
    | mem a ha => exact Eventually.of_forall fun _ _ _ h => h a ha
    | zero => exact Eventually.of_forall fun _ _ _ _ => by simp
    | add a b _ _ ha hb' =>
      filter_upwards [ha,hb'] with v hva hvb e he h
      rw [map_add]
      exact (v.valuation K).map_add_lt (hva e he h) (hvb e he h)
    | smul a b _ ih =>
      filter_upwards [hb a,ih] with v hva hvb e he h
      rw [smul_eq_mul, map_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hva e he)) (hvb e he h)
  obtain ⟨d,hd⟩ := Ideal.mem_radical_iff.mp hf
  filter_upwards [ht _ hd] with v hv e he h
  have hpow := hv e he h
  rw [map_pow, map_pow] at hpow
  exact lt_of_not_ge fun hg => hpow.not_ge (one_le_pow₀ hg)

theorem polynomial_bounded (test : FinPlace K → (R →+* K) → Prop)
    (hb : ∀ a, ∀ᶠ v in cofinite, ∀ e, test v e → v.valuation K (e a) ≤ 1)
    (p : MvPolynomial ι R) :
    ∀ᶠ v in cofinite, ∀ e, test v e → ∀ w : ι → K, (∀ i, v.valuation K (w i) ≤ 1) →
      v.valuation K (p.eval₂ e w) ≤ 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [hb a] with v hv e he w _
    rw [MvPolynomial.eval₂_C]
    exact hv e he
  | add p q hp hq =>
    filter_upwards [hp,hq] with v hvp hvq e he w hw
    rw [MvPolynomial.eval₂_add]
    exact (v.valuation K).map_add_le (hvp e he w hw) (hvq e he w hw)
  | mul_X p i hp =>
    filter_upwards [hp] with v hv e he w hw
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    exact (mul_le_of_le_one_right zero_le (hw i)).trans (hv e he w hw)

theorem polynomial_reduction (S : Set (MvPolynomial ι R)) (f : MvPolynomial ι R)
    (hf : f ∈ (Ideal.span S).radical)
    (test : FinPlace K → (R →+* K) → Prop)
    (hb : ∀ a, ∀ᶠ v in cofinite, ∀ e, test v e → v.valuation K (e a) ≤ 1) :
    ∀ᶠ v in cofinite, ∀ e, test v e → ∀ w : ι → K, (∀ i, v.valuation K (w i) ≤ 1) →
      (∀ a ∈ S, v.valuation K (a.eval₂ e w) < 1) → v.valuation K (f.eval₂ e w) < 1 := by
  let good := fun (v : FinPlace K) (b : MvPolynomial ι R →+* K) =>
    ∃ (e : R →+* K) (w : ι → K), test v e ∧ (∀ i, v.valuation K (w i) ≤ 1) ∧
      b = MvPolynomial.eval₂Hom e w
  have hgood (a : MvPolynomial ι R) :
      ∀ᶠ v in cofinite, ∀ b, good v b → v.valuation K (b a) ≤ 1 := by
    filter_upwards [polynomial_bounded test hb a] with v hv b h
    obtain ⟨e,w,he,hw,rfl⟩ := h
    exact hv e he w hw
  filter_upwards [cofinite_reduction S f hf good hgood] with v hv e he w hw
  exact hv _ ⟨e,w,he,hw,rfl⟩

end Q474.Counter
