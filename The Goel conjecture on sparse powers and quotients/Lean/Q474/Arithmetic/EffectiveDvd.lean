import OAI.NumberTheory.Transcendence.Eff.MvRelations
import Q474.Arithmetic.PresentedDvd

/-! The relation list and representatives are inputs to the algorithm. -/
namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_presented_dvd :
    Can (ALL (ι : Type*) (K : Type*) [Field K] [ERep ι] [ERep K]
      (R : Type*) [CommRing R] (φ : MvPolynomial ι K →+* R) (_ : Function.Surjective φ),
      decEqE ι ⟶ₑ fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (s : List (MvPolynomial ι K)) (G F : MvPolynomial ι K),
      ALL (_ : RingHom.ker φ = Ideal.span {x | x ∈ s}), getE (φ G ∣ φ F)) := by
  eff_intro' ι K R φ hs s G F hk
  rw [presented_dvd_list φ hs s hk]
  eff_apply Relations.mem_mvPoly <;> eff

end
end Q474.Arithmetic
