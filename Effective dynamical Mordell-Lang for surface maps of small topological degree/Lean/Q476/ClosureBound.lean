import Q476.ClosureIrreducible
import Q476.ClosureSlope
import Q476.ClosureLinear
import Q476.ClosureMinimal
import Q476.ClosureDecompose
import Q476.GeomSumBound
import Q476.ClosureSearch
import Q476.AlgoPencil

/-! The two-form reduction bounds the sum of the degrees of every component. -/
namespace Q476.Algo

open MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [DecidableEq K] [Encodable K] {d : ℕ}

def PrimeCurve (G : DNF (Fin d) K) : Prop :=
  ∃ J : Ideal (MvPolynomial (Fin d) K), J.IsPrime ∧
    J.IsHomogeneous (homogeneousSubmodule (Fin d) K) ∧
    Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) = 2 ∧
    ∀ x : NormalPoint K d, DNF.Holds G x.val ↔ x.val ∈ zeroLocus K J

set_option maxHeartbeats 750000 in
theorem curve_bound_of_reduction (F : DNF (Fin d) K)
    (dim : topologicalKrullDim {x : NormalPoint K d | DNF.Holds F x.val} ≤ 1)
    (I : Ideal (MvPolynomial (Fin d) K))
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (locus : ∀ z : NormalPoint K d, DNF.Holds F z.val ↔ z.val ∈ zeroLocus K I)
    (pure : ∀ J ∈ I.minimalPrimes, Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) = 2)
    (r : ℕ) (red : ReductionStep I.radical r)
    (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0) :
    HasCurveBound F (monomialCount d r) ∧
      ∀ i, PrimeCurve (decomposed F normal (monomialCount d r) i) := by
  classical
  letI : Fintype I.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).fintype
  let n := Fintype.card I.minimalPrimes
  let e : Fin n ≃ I.minimalPrimes := (Fintype.equivFin _).symm
  let J := fun i : Fin n => (e i).val
  have hJ (i : Fin n) : J i ∈ I.minimalPrimes := (e i).property
  letI : ∀ i, (J i).IsPrime := fun i => (hJ i).1.1
  have hom (i : Fin n) := minimal_homogeneous I (J i) hi (hJ i)
  have tr (i : Fin n) := pure (J i) (hJ i)
  have inj : Function.Injective J := fun _ _ h => e.injective (Subtype.ext h)
  have sep := minimal_separator I J hi hJ inj
  let part := fun i => {x : NormalPoint K d | x.val ∈ zeroLocus K (J i)}
  have facts (i : Fin n) : IsClosed (part i) ∧ IsPreirreducible (part i) ∧ (part i).Infinite :=
    cone_irreducible (J i) (hom i) (tr i)
  have inhabited (i : Fin n) : ∃ x : NormalPoint K d, x.val ∈ zeroLocus K (J i) :=
    (facts i).2.2.nonempty
  have cover (x : NormalPoint K d) : DNF.Holds F x.val ↔ ∃ i, x ∈ part i := by
    rw [locus, minimal_cover]
    constructor
    · rintro ⟨P,hP,hx⟩
      obtain ⟨i,hi⟩ := e.surjective ⟨P,hP⟩
      refine ⟨i,?_⟩
      change x.val ∈ zeroLocus K (e i).val
      rw [hi]
      exact hx
    · rintro ⟨i,hi⟩
      exact ⟨J i,hJ i,hi⟩
  have small (i : Fin n) : topologicalKrullDim (part i) ≤ 1 := by
    have sub : part i ⊆ {x : NormalPoint K d | DNF.Holds F x.val} :=
      fun x hx => (cover x).mpr ⟨i,hx⟩
    exact (Topology.IsEmbedding.inclusion sub).isInducing.topologicalKrullDim_le.trans dim
  choose D b hb using fun i => piece_eventually_linear (J i) (hom i) (tr i)
  obtain ⟨L,M,_,_,step⟩ := red
  have upper := linear_upper I.radical L M r step
  have contain (i : Fin n) : I.radical ≤ J i := by
    rw [← I.sInf_minimalPrimes]
    exact sInf_le (hJ i)
  have total := GeomSumBound.total_degree_le I.radical J contain sep D b hb
    (monomialCount d r) (monomialCount d r : ℝ) upper
  have irr (i : Fin n) : IsPreirreducible (part i) := (facts i).2.1
  have irred (i : Fin n) : ∃ x ∈ part i, ∀ j, j ≠ i → x ∉ part j :=
    minimal_irredundant J hom inhabited i (sep i)
  have separate (i : Fin n) (y : NormalPoint K d) (hy : y ∉ part i) :
      ∃ p : MvPolynomial (Fin d) K, ∃ m ≤ D i, p.IsHomogeneous m ∧ eval y.val p ≠ 0 ∧
        ∀ x ∈ part i, eval x.val p = 0 := by
    letI : IrreducibleSpace (part i) :=
      Subtype.irreducibleSpace ⟨(facts i).2.2.nonempty,(facts i).2.1⟩
    letI : NoetherianSpace (part i) := NoetherianSpace.set (part i)
    obtain ⟨p,hp,hn,hv⟩ := normal_separator_exact (part i) (facts i).1
      (curve_proper_finite (part i) (small i)) (facts i).2.2 (J i) (hom i) (tr i)
      (fun _ => Iff.rfl) (D i) (b i) (hb i) y hy
    exact ⟨p,D i,le_rfl,hp,hn,hv⟩
  refine ⟨⟨n,part,D,cover,irr,irred,separate,total,small⟩, ?_⟩
  intro i
  obtain ⟨c,hc⟩ := (decompose_correct F normal (monomialCount d r)
    part cover irr irred D separate total).1 _ (List.get_mem _ i)
  exact ⟨J c,(hJ c).1.1,hom c,tr c,hc⟩

end Q476.Algo
