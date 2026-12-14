import Mathlib
import Q476.GeomChartField

/-! Passing from equality of polynomial relations to a faithful evaluation
of the whole algebra of coordinate functions. -/

namespace Q476.GeomGenericLift

open MvPolynomial GeomChartField

variable {L T F σ : Type*} [Field L] [Field F] [Algebra L F]

theorem descend {R S : Type*} [CommRing R] [CommRing S] [Algebra L R] [Algebra L S]
    (q : R →ₐ[L] S) (π : R →ₐ[L] F) (surj : Function.Surjective q)
    (relations : ∀ p, π p = 0 ↔ q p = 0) :
    ∃ η : S →ₐ[L] F, Function.Injective η ∧ ∀ p, η (q p) = π p := by
  have hk : RingHom.ker q.toRingHom ≤ RingHom.ker π.toRingHom :=
    fun p hp => (relations p).mpr hp
  let η := q.liftOfSurjective surj π hk
  have he (p : R) : η (q p) = π p := AlgHom.liftOfSurjective_apply q surj π hk p
  refine ⟨η, ?_, he⟩
  intro a b hab
  obtain ⟨p, rfl⟩ := surj a
  obtain ⟨r, rfl⟩ := surj b
  rw [he, he] at hab
  have h : π (p - r) = 0 := by rw [map_sub, hab, sub_self]
  have h' := (relations _).mp h
  rw [map_sub] at h'
  exact sub_eq_zero.mp h'

theorem aeval_surjective (x : σ → T → L) :
    Function.Surjective (aeval (coord x) : MvPolynomial σ L →ₐ[L] B x) := by
  intro v
  obtain ⟨p, hp⟩ := (GeomCoordinateDomain.mem_adjoin_iff x v.val).mp v.property
  exact ⟨p, Subtype.ext (funext fun z => (aeval_coord_apply x p z).trans (hp z))⟩

theorem aeval_eq_zero_iff (x : σ → T → L) (p : MvPolynomial σ L) :
    aeval (coord x) p = 0 ↔ ∀ z, eval (fun i => x i z) p = 0 := by
  constructor
  · intro h z
    exact (aeval_coord_apply x p z).symm.trans (congrArg (fun v : B x => v.val z) h)
  · intro h
    exact Subtype.ext (funext fun z => (aeval_coord_apply x p z).trans (h z))

theorem exists_embedding (x : σ → T → L) (y : σ → F)
    (generic : ∀ p : MvPolynomial σ L,
      aeval y p = 0 ↔ ∀ z, eval (fun i => x i z) p = 0) :
    ∃ η : B x →ₐ[L] F, Function.Injective η ∧ ∀ i, η (coord x i) = y i := by
  obtain ⟨η, hi, he⟩ := descend (aeval (coord x)) (aeval y) (aeval_surjective x)
    (fun p => (generic p).trans (aeval_eq_zero_iff x p).symm)
  exact ⟨η, hi, fun i => by simpa only [aeval_X] using he (X i)⟩

end Q476.GeomGenericLift
