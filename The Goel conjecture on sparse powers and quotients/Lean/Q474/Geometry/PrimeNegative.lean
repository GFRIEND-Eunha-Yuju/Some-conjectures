import Q474.Geometry.PrimeCertificate

namespace Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
open scoped OAI.NumberTheory.Transcendence.Effective.Relations

noncomputable section

theorem semi_not_mv_ideal_prime :
    Can (ALL (ι K : Type) [Field K] [ERep ι] [ERep K],
      finData ι ⟶ₑ enumField K ⟶ₑ INPUT I : Ideal (MvPolynomial ι K), semi (¬ I.IsPrime)) := by
  eff_intro' ι K I
  eff_have : enumerate (MvPolynomial ι K)
  · eff_change enumerate (AddMonoidAlgebra K (ι →₀ ℕ))
    eff
  simp only [Ideal.not_isPrime_iff, exists_prop]
  eff_apply can_semi_or
  · eff_apply can_semi_of_decide
    eff_apply effective_mv_ideal_eq <;> eff
  eff_intro _
  eff_apply can_semi_exists
  · eff
  eff_intro x
  eff_apply can_semi_and
  · eff_apply can_semi_of_decide
    eff [Relations.mem_mvPoly]
  eff_intro _
  eff_apply can_semi_exists
  · eff
  eff_intro y
  eff_apply can_semi_of_decide
  eff [Relations.mem_mvPoly]

end
end Q474.Geometry

