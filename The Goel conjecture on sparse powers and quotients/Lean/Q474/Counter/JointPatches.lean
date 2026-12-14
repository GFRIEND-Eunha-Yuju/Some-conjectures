import Q474.Counter.EffectivePatches

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open Q474.Decision
open scoped Classical NumberField

namespace Q474.Counter

theorem patchBound_dvd {K : Type} [Field K] {n m B P : ℕ}
    {ps : Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K)}
    {qs : List (MvPolynomial (Fin m) K)} {f : MvPolynomial (Fin n) K}
    (h : PatchBound B ps qs f) (hd : B ∣ P) (hp : 0 < P) : PatchBound P ps qs f := by
  exact ⟨hp,fun j => ⟨hp,fun L _ _ e v hv => (h.2 j).2 L e v (guard_of_dvd v hd hv)⟩⟩

set_option maxHeartbeats 2000000 in
theorem effective_jointPatches :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (n m k H : ℕ)
        (ps : Fin m → List (MvPolynomial (Fin n ⊕ Fin m) K))
        (qs : List (MvPolynomial (Fin m) K)) (f : MvPolynomial (Fin n) K)
        (us : Fin k → List (MvPolynomial (Fin n ⊕ Fin k) K))
        (vs : List (MvPolynomial (Fin k) K)) (g : MvPolynomial (Fin n) K),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : 0 < H)
        (_ : ∀ j, ChartZeros j (ps j) qs f) (_ : ∀ j, ChartZeros j (us j) vs g),
      FIND P : ℕ, H ∣ P ∧ PatchBound P ps qs f ∧ PatchBound P us vs g) := by
  eff_intro' K a rel n m k H ps qs f us vs g hgen ha hr hH hp hu
  eff_obtain B hB := effective_patchBound K a rel n m ps qs f hgen ha hr hp
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain C hC := effective_patchBound K a rel n k us vs g hgen ha hr hu
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use H * (B * C)
  · eff
  have hpos := Nat.mul_pos hH (Nat.mul_pos hB.1 hC.1)
  exact ⟨dvd_mul_right _ _, patchBound_dvd hB (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hpos,
    patchBound_dvd hC (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) hpos⟩

end Q474.Counter
