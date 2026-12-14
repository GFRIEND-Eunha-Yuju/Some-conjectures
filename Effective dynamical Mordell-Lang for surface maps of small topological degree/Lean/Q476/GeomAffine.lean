import Q476.AlgoZariski

/-! Normality is the local hypothesis used in the residue-degree estimate.
It is stated directly for the coordinate rings of nonempty standard charts. -/

namespace Q476.GeomAffine

open Algo MvPolynomial

variable {L : Type*} [Field L] {d : ℕ}

def affine (S : Set (NormalPoint L d)) (j : Fin d) : Set (Fin d → L) :=
  {u | ∃ x ∈ S, x.val j ≠ 0 ∧ ∀ i, u i = x.val i / x.val j}

noncomputable def ideal (S : Set (NormalPoint L d)) (j : Fin d) :
    Ideal (MvPolynomial (Fin d) L) :=
  vanishingIdeal L (affine S j)

abbrev Ring (S : Set (NormalPoint L d)) (j : Fin d) :=
  MvPolynomial (Fin d) L ⧸ ideal S j

def Normal (S : Set (NormalPoint L d)) : Prop :=
  ∀ j : Fin d, (∃ x ∈ S, x.val j ≠ 0) → IsIntegrallyClosed (Ring S j)

end Q476.GeomAffine
