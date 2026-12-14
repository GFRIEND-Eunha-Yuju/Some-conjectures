import Q474.Geometry.GraphDenominator
import Q474.Geometry.EffectiveRadical
import OAI.NumberTheory.Transcendence.Eff.External

/-! Uniform evaluation of the finite graph and inverse tests. -/

namespace Q474.Geometry

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Effective
open Polynomial
noncomputable section

theorem effective_clearInverse :
    Can (ALL (R : Type) [CommRing R] [ERep R],
      ringOps R ⟶ₑ decEqE R ⟶ₑ INPUT (d : R) (q : R[X]), getE (clearInverse d q)) := by
  eff_intro' R d q
  unfold clearInverse
  eff

theorem effective_graph_polynomial :
    Can (ALL (K : Type) [Field K] [ERep K],
      fieldOps K ⟶ₑ INPUT (a : K) (n : ℕ) (p : Poly), getE (p.val a n)) := by
  eff_intro' K a n p
  unfold Poly.val Coeff.eval
  eff

theorem effective_append :
    Can (ALL (R : Type*) [ERep R], INPUT (m n : ℕ) (u : Fin m → R) (v : Fin n → R),
      getE (Fin.append u v)) := by
  eff_intro' R m n u v i
  have he : Fin.append u v i =
      (List.ofFn u ++ List.ofFn v)[i.val]'(by simp [i.isLt]) := by
    simp [← List.ofFn_fin_append]
  rw [he]
  eff

def graphTests {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {m n : ℕ} (a : K) (E : List Poly) (cut : Poly)
    (I : Ideal R) (d : R) (u : Fin m → R) (v : Fin n → R[X]) (inverse : R[X]) : Prop :=
  d ∉ I ∧
    (∀ p ∈ E, clearInverse d
      (MvPolynomial.aeval (Fin.append (fun i => C (u i)) v) (p.val a (m + n))) ∈ I) ∧
    clearInverse d (MvPolynomial.aeval v (cut.val a n) * inverse - 1) ∈ I

theorem effective_graph_tests :
    Can (ALL (K R : Type) [Field K] [CommRing R] [Algebra K R] [ERep K] [ERep R]
      (I : Ideal R), fieldOps K ⟶ₑ ringOps R ⟶ₑ decEqE R ⟶ₑ getE (algebraMap K R) ⟶ₑ
      (INPUT r : R, getE (r ∈ I)) ⟶ₑ
      INPUT (m n : ℕ) (a : K) (E : List Poly) (cut : Poly) (d : R)
        (u : Fin m → R) (v : Fin n → R[X]) (inverse : R[X]),
        getE (graphTests a E cut I d u v inverse)) := by
  eff_intro' K R I m n a E cut d u v inverse
  eff_have : getE (algebraMap K R[X])
  · eff_intro c
    rw [Polynomial.algebraMap_apply]
    eff
  unfold graphTests
  eff [effective_clearInverse, effective_graph_polynomial, effective_append]

end
end Q474.Geometry
