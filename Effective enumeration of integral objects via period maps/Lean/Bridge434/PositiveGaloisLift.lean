import IntAffineFixed
import PositiveGaloisCore

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Effective NumberField Q478.External MvPolynomial

namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2200
set_option backward.isDefEq.respectTransparency false

theorem fixed_poly_lift (K : IntermediateField ℚ ℂ) [NumberField K] {k : ℕ}
    (p : MvPolynomial (Fin k) qbar)
    (h : ∀ σ : GK K, MvPolynomial.map σ.val.toRingHom p = p) :
    ∃ q : MvPolynomial (Fin k) K, MvPolynomial.map (inclQbar K).toRingHom q = p := by
  classical
  have hm (m : Fin k →₀ ℕ) : ((p.coeff m : qbar) : ℂ) ∈ K := by
    rw [← forall_GK_apply_eq_iff]
    intro σ hσ
    have e := congrArg (fun q : MvPolynomial (Fin k) qbar => q.coeff m) (h ⟨σ, hσ⟩)
    exact (MvPolynomial.coeff_map σ.toRingHom p m).symm.trans e
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (⟨((p.coeff m : qbar) : ℂ), hm m⟩ : K), ?_⟩
  rw [map_sum]
  refine Eq.trans ?_ p.as_sum.symm
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.map_monomial] <;> rfl

#print axioms fixed_poly_lift
end Positive
