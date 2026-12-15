import PositiveGaloisCore

open OAI.NumberTheory.Transcendence MvPolynomial
namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem conjugates_finite (K : IntermediateField ℚ ℂ) [NumberField K] {k : ℕ}
    (p : MvPolynomial (Fin k) qbar) :
    (Set.range fun σ : GK K => MvPolynomial.map σ.val.toRingHom p).Finite := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine (((minpoly ℚ c).aroots qbar).toFinset.finite_toSet.image
      (C : qbar → MvPolynomial (Fin k) qbar)).subset ?_
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ.val c, ?_, by dsimp only; rw [MvPolynomial.map_C] <;> rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), ?_⟩
    have e : (Polynomial.aeval (σ.val c) : Polynomial ℚ →ₐ[ℚ] qbar) =
        σ.val.toAlgHom.comp (Polynomial.aeval c) := by
      ext
      simp
    rw [e, AlgHom.comp_apply, minpoly.aeval, map_zero]
  | add p q hp hq =>
    refine (((hp.prod hq).image fun z => z.1 + z.2)).subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨(MvPolynomial.map σ.val.toRingHom p, MvPolynomial.map σ.val.toRingHom q),
      ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩⟩, (map_add (MvPolynomial.map σ.val.toRingHom) p q).symm⟩
  | mul_X p i hp =>
    refine (hp.image fun q => q * X i).subset ?_
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, by dsimp only; rw [map_mul, MvPolynomial.map_X]⟩

#print axioms conjugates_finite
end Positive
