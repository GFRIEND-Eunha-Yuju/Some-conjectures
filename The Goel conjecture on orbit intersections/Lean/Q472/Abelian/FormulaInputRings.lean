import Mathlib

namespace Q472.Abelian.FormulaInput

structure Rings (K R S : Type*) [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] (d : ℕ) where
  incl : R →+* S
  X : Fin d → R
  z : S
  base : (Fin d → K) → R →ₐ[K] K
  aux : (Fin (d+1) → K) → S →ₐ[K] K
  restrict : ∀ v r, aux v (incl r) = base (Fin.tail v) r
  aux_z : ∀ v, aux v z = v 0
  base_X : ∀ v i, base v (X i) = v i

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {d : ℕ}

def Rings.Geometric (A : Rings K R S d) : Prop :=
  ∃ (e : S ≃ₐ[K] MvPolynomial (Fin (d+1)) K)
    (f : R ≃ₐ[K] MvPolynomial (Fin d) K),
    (∀ (v : Fin (d+1) → AlgebraicClosure K) r,
      MvPolynomial.aeval v (e (A.incl r)) = MvPolynomial.aeval (Fin.tail v) (f r)) ∧
    (∀ (v : Fin (d+1) → AlgebraicClosure K), MvPolynomial.aeval v (e A.z) = v 0) ∧
    ∀ (w : Fin d → AlgebraicClosure K) i, MvPolynomial.aeval w (f (A.X i)) = w i

end Q472.Abelian.FormulaInput
