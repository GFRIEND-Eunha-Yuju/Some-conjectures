import Q476.ConeIdeal
import Q476.GeomGenericCone

/-! Applying the generic-point test directly to a closed projective locus.
For an irreducible component the required prime instance is given by
`Q476.Algo.cone_prime`. -/

namespace Q476.GeomGenericCone

open Algo MvPolynomial
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type*} [Field L] {d : ℕ} (S : Set (NormalPoint L d))

theorem cone_equations (closed : IsClosed S) (z : NormalPoint L d) :
    z ∈ S ↔ z.val ∈ zeroLocus L (coneIdeal S) := by
  constructor
  · exact fun hz _ hp => cone_vanish hp z hz
  · intro hz
    by_contra hout
    obtain ⟨p, n, hp, hne, van⟩ := homogeneous_neighbourhood closed.isOpen_compl z hout
    exact hne (hz p (cone_mem hp (fun y hy => van y (fun h => h hy))))

theorem closed_source [DecidableEq L] [IsAlgClosed L] [(coneIdeal S).IsPrime]
    (closed : IsClosed S) (j₀ : Fin d)
    (least : IsLeast {i : Fin d | ∃ z ∈ S, z.val i ≠ 0} j₀) :
    ∀ p : MvPolynomial (Fin d) L, aeval (f (coneIdeal S) j₀) p = 0 ↔
      ∀ z ∈ S, z.val j₀ = 1 → eval z.val p = 0 :=
  source_on (coneIdeal S) S (HomogeneousIdeal.isHomogeneous _)
    (cone_equations S closed) j₀ least

end Q476.GeomGenericCone
