import ZeroJoinChart
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Polynomial.Basic

open AlgebraicGeometry Bridge434.Cech NumberField MvPolynomial

namespace Positive

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem start_exists_ring {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    (T : ZeroJoin.Chart D U A B d w k)
    (R : Type) [CommRing R] [IsNoetherianRing R] [Algebra R U] :
    ∃ (m : ℕ) (Q : Algebra.Presentation R U (Fin k) (Fin m)), Q.val = T.l := by
  have hs : Function.Surjective (aeval (R := R) T.l) := by
    have h : Subring.closure (Set.range T.l) ≤ (aeval (R := R) T.l).toRingHom.range := by
      apply Subring.closure_le.mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨X i, by simp⟩
    rw [T.generate] at h
    intro u
    exact h (show u ∈ (⊤ : Subring U) from trivial)
  let P : Algebra.Generators R U (Fin k) := Algebra.Generators.ofSurjective T.l hs
  obtain ⟨m, r, hr⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp P.ker.fg_of_isNoetherianRing
  exact ⟨m, ⟨P, r, hr⟩, rfl⟩

theorem start_exists {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    (T : ZeroJoin.Chart D U A B d w k)
    (K : IntermediateField ℚ ℂ) [NumberField K] [Algebra (𝓞 K) U] :
    ∃ (m : ℕ) (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m)), Q.val = T.l := by
  exact start_exists_ring T (𝓞 K)

#print axioms start_exists
end Positive

