import Q474.Geometry.GraphSpecialization
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Clearing the common denominator in a graph certificate requires only
one extra indeterminate. The numerator test takes place in the original
ring of the stratum. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open Polynomial

namespace Q474.Geometry

variable {X Y : Scheme.{0}} {K F R : Type} [Field K] [Field F] [Algebra K F]
    [CommRing R] [Algebra K R] {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {α : K} {E : List Poly}

noncomputable def clearInverse (d : R) (p : R[X]) : R :=
  ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * d ^ (p.natDegree - k)

theorem clearInverse_value (z : R →ₐ[K] F) (d : R) (hd : z d ≠ 0) (p : R[X]) :
    z (clearInverse d p) = aevalTower z (z d)⁻¹ p * z d ^ p.natDegree := by
  change z (clearInverse d p) = eval₂ z.toRingHom (z d)⁻¹ p * z d ^ p.natDegree
  rw [clearInverse, map_sum, eval₂_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [map_mul, map_pow, pow_sub₀ _ hd (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
    mul_assoc, inv_pow, mul_comm (z d ^ p.natDegree)]
  rfl

theorem clearInverse_zero (z : R →ₐ[K] F) (d : R) (hd : z d ≠ 0) (p : R[X]) :
    clearInverse d p ∈ RingHom.ker z ↔ aevalTower z (z d)⁻¹ p = 0 := by
  rw [RingHom.mem_ker, clearInverse_value z d hd, mul_eq_zero,
    or_iff_left (pow_ne_zero _ hd)]

theorem graph_lift_on_open (hf : f ≫ π = ρ) (h : GraphEqs P Q f α E)
    (cut : Poly) (I : Ideal R) (d : R) (u : Fin P.n → R[X]) (v : Fin Q.n → R[X])
    (inverse : R[X])
    (he : ∀ p ∈ E, clearInverse d
      (MvPolynomial.aeval (Fin.append u v) (p.val α (P.n + Q.n))) ∈ I)
    (hi : clearInverse d (MvPolynomial.aeval v (cut.val α Q.n) * inverse - 1) ∈ I)
    (z : R →ₐ[K] F) (hz : I ≤ RingHom.ker z) (hd : z d ≠ 0)
    (x : X.pt F) (hx : π.pt x = Sp.pt (algebraMap K F)) (hP : x.support ∈ P.U)
    (hcoord : P.coord x = List.ofFn (fun j => aevalTower z (z d)⁻¹ (u j))) :
    ∃ y : Y.pt F, f.pt y = x ∧ y.support ∈ Q.outside α cut := by
  refine graph_specialization hf h cut (RingHom.ker (aevalTower z (z d)⁻¹)) u v inverse
    ?_ ?_ _ le_rfl x hx hP hcoord
  · intro p hp
    exact RingHom.mem_ker.mpr ((clearInverse_zero z d hd _).mp (hz (he p hp)))
  · exact RingHom.mem_ker.mpr ((clearInverse_zero z d hd _).mp (hz hi))

end Q474.Geometry
