import OAI.NumberTheory.Transcendence.Eff.MvRelations
import OAI.NumberTheory.Transcendence.Eff.Search
import Q474.Arithmetic.PresentedDvd

/-! Recover a representative of a quotient by search over polynomials.
The map to the presented ring occurs only in the specification. -/

namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem presented_witness_iff {P R : Type*} [CommRing P] [CommRing R]
    (φ : P →+* R) (s : List P) (hk : RingHom.ker φ = Ideal.span {x | x ∈ s})
    (G F H : P) :
    F - G * H ∈ Ideal.span {x | x ∈ s} ↔ φ F = φ G * φ H := by
  rw [← hk, RingHom.mem_ker, map_sub, map_mul, sub_eq_zero]

/-- The positive branch requires no representation or enumeration of R. -/
theorem effective_presented_witness :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [ERep ι] [ERep K]
      (R : Type*) [CommRing R] (φ : MvPolynomial ι K →+* R) (_ : Function.Surjective φ),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate (MvPolynomial ι K) ⟶ₑ
      INPUT (s : List (MvPolynomial ι K)) (G F : MvPolynomial ι K),
      ALL (_ : RingHom.ker φ = Ideal.span {x | x ∈ s}) (_ : φ G ∣ φ F),
      FIND H : MvPolynomial ι K, F - G * H ∈ Ideal.span {x | x ∈ s}) := by
  eff_intro' ι K R φ hs s G F hk hd
  eff_search
  · obtain ⟨y, hy⟩ := hd
    obtain ⟨H, hH⟩ := hs y
    exact ⟨H, (presented_witness_iff φ s hk G F H).mpr (by rw [hH, hy])⟩
  · eff
  · eff_intro H
    eff_apply can_semi_of_decide
    eff_apply Relations.mem_mvPoly <;> eff

/-- Enumerating the variables and coefficients suffices. The output evaluates
to a quotient in the presented ring. -/
theorem effective_presented_quotient :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [ERep ι] [ERep K]
      (R : Type*) [CommRing R] (φ : MvPolynomial ι K →+* R) (_ : Function.Surjective φ),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate ι ⟶ₑ enumerate K ⟶ₑ
      INPUT (s : List (MvPolynomial ι K)) (G F : MvPolynomial ι K),
      ALL (_ : RingHom.ker φ = Ideal.span {x | x ∈ s}) (_ : φ G ∣ φ F),
      FIND H : MvPolynomial ι K, φ F = φ G * φ H) := by
  eff_intro' ι K R φ hs s G F hk hd
  eff_search
  · obtain ⟨y, hy⟩ := hd
    obtain ⟨H, hH⟩ := hs y
    exact ⟨H, by rw [hH, hy]⟩
  · eff_change enumerate (AddMonoidAlgebra K (ι →₀ ℕ))
    eff
  · eff_intro H
    rw [← presented_witness_iff φ s hk G F H]
    eff_apply can_semi_of_decide
    eff_apply Relations.mem_mvPoly <;> eff

end
end Q474.Arithmetic
