import Q476.AlgoCurves
import Q476.ClosureIrreducible
import Q476.ClosureMinimal
import Q476.ClosurePure
import Q476.SurfaceDimension

/-!
# Q476. An irredundant curve cover of a proper closed subset

A homogeneous equation through the prescribed subset cuts a proper
section on the surface. Enumerating the minimal primes of this cut
gives the covering curves, including for a zero-dimensional input.
-/

namespace Q476.GeomSectionCover

open Algo MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type*} [Field L] {d : ℕ}

def part {n : ℕ} (J : Fin n → Ideal (MvPolynomial (Fin d) L)) (i : Fin n) :
    Set (NormalPoint L d) :=
  {x | x.val ∈ zeroLocus L (J i)}

/-- Compare an ambient piece of the section with the closed trace on S. -/
private theorem piece_dimension (S : Set (NormalPoint L d)) [IrreducibleSpace S]
    (dim : topologicalKrullDim S ≤ 2) (f : MvPolynomial (Fin d) L)
    {m : ℕ} (hf : f.IsHomogeneous m) (p : NormalPoint L d) (hp : p ∈ S)
    (hn : eval p.val f ≠ 0) (C : Set (NormalPoint L d))
    (inside : ∀ x ∈ C, x ∈ S ∧ eval x.val f = 0) : topologicalKrullDim C ≤ 1 := by
  let T := {x : S | eval x.val.val f = 0}
  have closed : IsClosed T :=
    (isClosed_homogeneous_zero hf).preimage continuous_subtype_val
  have proper : T ≠ Set.univ := by
    intro h
    exact hn (show (⟨p, hp⟩ : S) ∈ T by rw [h]; exact Set.mem_univ _)
  let e : C → T := fun x =>
    ⟨⟨x.val, (inside x.val x.property).1⟩, (inside x.val x.property).2⟩
  have ind : Topology.IsInducing e := by
    have it : Topology.IsInducing (Subtype.val : T → S) := .subtypeVal
    have is : Topology.IsInducing (Subtype.val : S → NormalPoint L d) := .subtypeVal
    apply (is.comp it).of_comp_iff.mp
    exact Topology.IsInducing.subtypeVal
  exact ind.topologicalKrullDim_le.trans (proper_dimension dim T closed proper)

set_option maxHeartbeats 600000 in
theorem section_cover [IsAlgClosed L] [CharZero L]
    (S : Set (NormalPoint L d)) [IrreducibleSpace S] (hs : IsClosed S)
    (dim : topologicalKrullDim S ≤ 2)
    (cone : ∃ I : Ideal (MvPolynomial (Fin d) L), I.IsPrime ∧
      I.IsHomogeneous (homogeneousSubmodule (Fin d) L) ∧
      Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ I) = 3 ∧
      ∀ x : NormalPoint L d, x ∈ S ↔ x.val ∈ zeroLocus L I)
    (W : Set (NormalPoint L d)) (hw : IsClosed W) (proper : W ⊂ S) :
    ∃ (n : ℕ) (J : Fin n → Ideal (MvPolynomial (Fin d) L)),
      (∀ i, (J i).IsPrime) ∧
      (∀ i, (J i).IsHomogeneous (homogeneousSubmodule (Fin d) L)) ∧
      (∀ i, Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ J i) = 2) ∧
      (∀ i, part J i ⊆ S) ∧ (∀ i, IsClosed (part J i)) ∧
      (∀ i, IsIrreducible (part J i)) ∧ (∀ i, (part J i).Infinite) ∧
      (∀ i, topologicalKrullDim (part J i) ≤ 1) ∧
      (∀ i, ∀ U : Set (NormalPoint L d), U ⊆ part J i → IsClosed U →
        U ≠ part J i → U.Finite) ∧
      (W ⊆ ⋃ i, part J i) ∧ (∀ i, ∃ x ∈ part J i, ∀ j, j ≠ i → x ∉ part J j) := by
  classical
  obtain ⟨p, hp, hpW⟩ := Set.exists_of_ssubset proper
  obtain ⟨f, m, hf, hn, vanish⟩ :=
    homogeneous_neighbourhood (hs.inter hw).isOpen_compl p (fun h => hpW h.2)
  obtain ⟨I, prime, homogeneous, trdeg, locus⟩ := cone
  letI : I.IsPrime := prime
  have outside : f ∉ I := fun h => hn ((locus p).mp hp f h)
  let cut := I ⊔ Ideal.span {f}
  have hcut : cut.IsHomogeneous (homogeneousSubmodule (Fin d) L) := by
    refine homogeneous.sup ?_
    apply Ideal.homogeneous_span
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact ⟨m, hf⟩
  have describe (x : NormalPoint L d) :
      x.val ∈ zeroLocus L cut ↔ x ∈ S ∧ eval x.val f = 0 := by
    rw [locus x]
    change I ⊔ Ideal.span {f} ≤ RingHom.ker (eval x.val) ↔
      I ≤ RingHom.ker (eval x.val) ∧ _
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
  letI : Fintype cut.minimalPrimes :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ cut).fintype
  let n := Fintype.card cut.minimalPrimes
  let e : Fin n ≃ cut.minimalPrimes := (Fintype.equivFin _).symm
  let J := fun i : Fin n => (e i).val
  have hJ (i : Fin n) : J i ∈ cut.minimalPrimes := (e i).property
  letI : ∀ i, (J i).IsPrime := fun i => (hJ i).1.1
  have hom (i : Fin n) := minimal_homogeneous cut (J i) hcut (hJ i)
  have tr (i : Fin n) : Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ J i) = 2 :=
    Algo.Closure.trdeg_minimal_hypersurface trdeg outside (hJ i)
  have facts (i : Fin n) :
      IsClosed (part J i) ∧ IsPreirreducible (part J i) ∧ (part J i).Infinite :=
    cone_irreducible (J i) (hom i) (tr i)
  have irr (i : Fin n) : IsIrreducible (part J i) :=
    ⟨(facts i).2.2.nonempty, (facts i).2.1⟩
  have inside (i : Fin n) (x : NormalPoint L d) (hx : x ∈ part J i) :
      x ∈ S ∧ eval x.val f = 0 :=
    (describe x).mp ((minimal_cover cut x).mpr ⟨J i, hJ i, hx⟩)
  have small (i : Fin n) := piece_dimension S dim f hf p hp hn (part J i) (inside i)
  refine ⟨n, J, fun i => (hJ i).1.1, hom, tr, fun i x hx => (inside i x hx).1,
    fun i => (facts i).1, irr, fun i => (facts i).2.2, small, ?_, ?_, ?_⟩
  · intro i
    letI : IrreducibleSpace (part J i) := Subtype.irreducibleSpace (irr i)
    letI : NoetherianSpace (part J i) := NoetherianSpace.set (part J i)
    exact curve_proper_finite (part J i) (small i)
  · intro x hx
    have hv : eval x.val f = 0 := vanish x (fun h => h ⟨proper.1 hx, hx⟩)
    obtain ⟨P, hP, hzero⟩ :=
      (minimal_cover cut x).mp ((describe x).mpr ⟨proper.1 hx, hv⟩)
    obtain ⟨i, hi⟩ := e.surjective ⟨P, hP⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change x.val ∈ zeroLocus L (e i).val
    rw [hi]
    exact hzero
  · intro i
    have inj : Function.Injective J := fun _ _ h => e.injective (Subtype.ext h)
    have inhabited (j : Fin n) : ∃ x : NormalPoint L d, x.val ∈ zeroLocus L (J j) :=
      (irr j).1
    exact minimal_irredundant J hom inhabited i (minimal_separator cut J hcut hJ inj i)

end Q476.GeomSectionCover
