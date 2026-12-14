import Q476.ClosureFind
import Q476.ClosureMinimal
import Q476.ClosureSection

namespace Q476.Algo
open MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [IsAlgClosed K] {d : ℕ}

/-- On a homogeneous cone only positive degrees are tested. This convention
also treats the empty projective locus, whose affine cone may be the vertex. -/
theorem positive_vanishing (F : DNF (Fin d) K)
    (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)
    (I : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (locus : ∀ z : NormalPoint K d, DNF.Holds F z.val ↔ z.val ∈ zeroLocus K I)
    (n : ℕ) (p : MvPolynomial (Fin d) K) (hn : 0 < n) (hp : p.IsHomogeneous n) :
    p ∈ I.radical ↔ ∀ x : Fin d → K, DNF.Holds F x → eval x p = 0 := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I, mem_vanishingIdeal_iff]
  constructor
  · intro h x hx
    exact h x ((locus ⟨x,normal x hx⟩).mp hx)
  · intro h v hv
    change eval v p = 0
    by_cases hz : v = 0
    · have he : v = (0 : K) • v := by rw [zero_smul]; exact hz
      calc
        _ = eval ((0 : K) • v) p := congrArg (fun x => eval x p) he
        _ = 0 := by rw [hp.eval_smul, zero_pow hn.ne', zero_mul]
    obtain ⟨z,hcone,t,rfl⟩ := cone_normalize I hi v hv hz
    rw [hp.eval_smul,h _ ((locus z).mpr hcone), mul_zero]

end Q476.Algo

namespace Q476.Algo.Instance
open MvPolynomial
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}
  (a : Instance K d) (p : Proposal K d) (ha : a.GeometricInput) (hp : a.accept p = true)

include ha hp in
theorem reduction_halts : ∃ r, reductionCheck (a.exceptionalOver p) r = true := by
  obtain ⟨closed,dim,I,f,_,_,_,hi,locus⟩ := a.section_data p ha hp
  let J := I ⊔ Ideal.span {f}
  refine findReduction_terminates _ (positive_vanishing _ (a.exceptional_normal p) J hi locus) ?_
  refine exists_reduction J.radical (radical_homogeneous J hi) _ closed dim ?_
  intro z
  exact (locus z).trans (radical_cover J z.val).symm

def curveBound : ℕ := monomialCount d (findReduction (a.exceptionalOver p)
  (a.reduction_halts p ha hp))

end Q476.Algo.Instance
