import Mathlib

/-! A set-theoretic implication on all field-valued points produces
an ideal membership identity. This version also permits auxiliary
variables for affine charts and inverses of unit coordinates. -/

namespace Q474.Counter

theorem power_identity_of_fields {R ι : Type} [CommRing R] [Fintype ι]
    (p : ι → R) (f : R)
    (h : ∀ (F : Type) [Field F] (e : R →+* F), (∀ i, e (p i) = 0) → e f = 0) :
    ∃ (d : ℕ) (a : ι → R), ∑ i, a i * p i = f ^ d := by
  have hr : f ∈ (Ideal.span (Set.range p)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro I hI
    letI : I.IsPrime := hI.2
    let e := (algebraMap (R ⧸ I) (FractionRing (R ⧸ I))).comp (Ideal.Quotient.mk I)
    have he (x : R) : e x = 0 ↔ x ∈ I := by
      change algebraMap (R ⧸ I) (FractionRing (R ⧸ I)) (Ideal.Quotient.mk I x) = 0 ↔ _
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]
    exact (he f).mp (h _ e fun i => (he _).mpr
      (hI.1 (Ideal.subset_span (Set.mem_range_self i))))
  obtain ⟨d, hd⟩ := Ideal.mem_radical_iff.mp hr
  exact ⟨d, Ideal.mem_span_range_iff_exists_fun.mp hd⟩

theorem poly_identity_of_fields {k σ ι : Type} [Field k] [Fintype ι]
    (p : ι → MvPolynomial σ k) (f : MvPolynomial σ k)
    (h : ∀ (F : Type) [Field F] (r : k →+* F) (u : σ → F),
      (∀ i, (p i).eval₂ r u = 0) → f.eval₂ r u = 0) :
    ∃ (d : ℕ) (a : ι → MvPolynomial σ k), ∑ i, a i * p i = f ^ d := by
  apply power_identity_of_fields
  intro F _ e
  let r := e.comp MvPolynomial.C
  let u := fun i : σ => e (MvPolynomial.X i)
  have he : e = MvPolynomial.eval₂Hom r u := by
    apply MvPolynomial.ringHom_ext
    · intro b
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rfl
    · intro i
      simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      rfl
  rw [he]
  exact h F r u

end Q474.Counter
