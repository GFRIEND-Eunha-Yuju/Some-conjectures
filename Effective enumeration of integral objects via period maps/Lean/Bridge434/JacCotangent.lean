import Mathlib.Algebra.MvPolynomial.PDeriv
import OAI.NumberTheory.Transcendence.Geo.Smooth.Tangent
import OAI.NumberTheory.EffectiveVojta.Patch.CoordinateRing

namespace Bridge434.Jac

open scoped DualNumber KaehlerDifferential TensorProduct

variable {R A k ι : Type*} [CommRing R] [CommRing A] [CommRing k]
  [Algebra R A] [Algebra A k]
  (v : (algebraMap R A).Tangent (algebraMap A k))

theorem tangent_apply_D (a : A) :
    v a = (RingHom.Tangent.cotangentEquiv R A k).symm v
      (KaehlerDifferential.D R A a) := by
  rw [← RingHom.Tangent.cotangentEquiv_apply, LinearEquiv.apply_symm_apply]

theorem tangent_apply_fiber_D (a : A) :
    v a = (RingHom.Tangent.dualEquiv R A k).symm v
      (1 ⊗ₜ[A] KaehlerDifferential.D R A a) := by
  rw [← RingHom.Tangent.dualEquiv_apply, LinearEquiv.apply_symm_apply]

variable [Fintype ι]

theorem cotangent_relation (z : ι → A) (c : ι → A)
    (h : ∑ i, c i • KaehlerDifferential.D R A (z i) = 0) :
    ∑ i, algebraMap A k (c i) * v (z i) = 0 := by
  have hp := congrArg ((RingHom.Tangent.cotangentEquiv R A k).symm v) h
  simp only [map_sum, map_smul, map_zero, Algebra.smul_def] at hp
  simpa only [tangent_apply_D v] using hp

theorem fiber_relation (z : ι → A) (c : ι → k)
    (h : ∑ i, c i • ((1 : k) ⊗ₜ[A] KaehlerDifferential.D R A (z i)) = 0) :
    ∑ i, c i * v (z i) = 0 := by
  have hp := congrArg ((RingHom.Tangent.dualEquiv R A k).symm v) h
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hp
  simpa only [tangent_apply_fiber_D v] using hp

end Bridge434.Jac
