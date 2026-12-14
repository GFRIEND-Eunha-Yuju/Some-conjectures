import Q474.Geometry.PrimeTestGraph
import Q474.Geometry.PrimeTestPrimitive
import Mathlib.RingTheory.NoetherNormalization

namespace Q474.Geometry
open MvPolynomial
noncomputable section

theorem prime_test_complete {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (I : Ideal (MvPolynomial ι K)) (hI : I.IsPrime) :
    ∃ (n : ℕ) (J : Ideal (MvPolynomial (Option (Option (Fin n))) K))
      (q p : MvPolynomial (Option (Fin n)) K)
      (g : MvPolynomial ι K →ₐ[K] MvPolynomial (Option (Option (Fin n))) K),
      rename some q * X none - 1 ∈ J ∧ Prime p ∧
      J.comap (rename some : MvPolynomial (Option (Fin n)) K →ₐ[K] _) = Ideal.span {p} ∧
      J.comap g = I := by
  classical
  let A := MvPolynomial ι K ⧸ I
  let E := FractionRing A
  let f := (IsScalarTower.toAlgHom K A E).comp (Ideal.Quotient.mkₐ K I)
  have hf : RingHom.ker f = I := by
    ext b
    change algebraMap A E (Ideal.Quotient.mk I b) = 0 ↔ b ∈ I
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨n, j, hj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  let R := MvPolynomial (Fin n) K
  letI : Algebra R A := j.toRingHom.toAlgebra
  have hKRA : IsScalarTower K R A := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  have hRAE : IsScalarTower R A E := inferInstance
  have hKRE : IsScalarTower K R E := IsScalarTower.to₁₂₄ K R A E
  have inj : Function.Injective (algebraMap R E) := (IsFractionRing.injective A E).comp hj
  haveI : Module.IsTorsionFree R E := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  haveI : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr inj
  letI := FractionRing.liftAlgebra R E
  have hx (i : ι) : IsIntegral R (f (X i)) := by
    have h : IsIntegral R (Ideal.Quotient.mk I (X i)) := hint _
    exact h.map (IsScalarTower.toAlgHom R A E)
  obtain ⟨z, hz, q, a, hq, ha⟩ :=
    prime_test_primitive R (FractionRing R) (fun i => f (X i)) hx
  refine ⟨n, ?_⟩
  rw [← hf]
  exact prime_test_minpoly f z hz q a hq ha

end
end Q474.Geometry


