import Mathlib

namespace Q478.External

/-- A place below a horizontal unramified cover is unramified. The
intermediate extension need not itself be given by an étale model. -/
theorem unramified_below_cover {R S T : Type*}
    [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
    [Algebra R T] [IsScalarTower R S T] [Module.Flat S T]
    [Algebra.EssFiniteType R T] (q : Ideal S) (r : Ideal T)
    [q.IsPrime] [r.IsPrime] [r.LiesOver q] [Algebra.IsUnramifiedAt R r] :
    q.ramificationIdx R = 1 := by
  have h : q.ramificationIdx R ∣ r.ramificationIdx R :=
    Ideal.ramificationIdx_below_dvd (R := R) q r
  rw [Ideal.ramificationIdx_eq_one r R] at h
  exact Nat.eq_one_of_dvd_one h

#print axioms unramified_below_cover
end Q478.External
