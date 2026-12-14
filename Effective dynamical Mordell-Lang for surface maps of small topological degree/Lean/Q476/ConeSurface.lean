import Q476.ConeDrop
import Q476.ConeIdeal
import Q476.ConeNonempty

namespace Q476.Algo
open MvPolynomial TopologicalSpace Order Algebra
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type*} [Field L] {d : ℕ}

private theorem rank_bound (S : Set (NormalPoint L d)) (I : Ideal (MvPolynomial (Fin d) L))
    (hg : I.IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (hd : Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ I) = 3)
    (eq : ∀ x : NormalPoint L d, x ∈ S ↔ x.val ∈ zeroLocus L I)
    (Z : Set (NormalPoint L d)) (sub : Z ⊆ S) :
    Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ coneIdeal Z) ≤ 3 := by
  have le : I ≤ vanishingIdeal L (Subtype.val '' Z) := by
    intro f hf
    rintro _ ⟨x,hx,rfl⟩
    exact (eq x).mp (sub hx) _ hf
  have hc : I ≤ coneIdeal Z := hg.toIdeal_homogeneousCore_eq_self.symm.trans_le
    (Ideal.homogeneousCore_mono _ le)
  rw [← hd]
  exact trdeg_le_of_surjective (Ideal.Quotient.factorₐ L hc) (Ideal.Quotient.factor_surjective hc)

private theorem positive_rank {Z : Set (NormalPoint L d)} (h : IsIrreducible Z) :
    0 < Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ coneIdeal Z) := by
  have prime : (RingHom.ker (eval (0 : Fin d → L))).IsPrime := RingHom.ker_isPrime _
  exact lt_of_le_of_lt bot_le (cone_drop _ _ (cone_prime h) prime (cone_vertex h.nonempty))

theorem cone_surface [IsAlgClosed L] (S : Set (NormalPoint L d))
    (I : Ideal (MvPolynomial (Fin d) L)) (hp : I.IsPrime)
    (hg : I.IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (hd : Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ I) = 3)
    (eq : ∀ x : NormalPoint L d, x ∈ S ↔ x.val ∈ zeroLocus L I) :
    IsClosed S ∧ IrreducibleSpace S ∧ topologicalKrullDim S ≤ 2 := by
  letI := hp
  have setEq : S = {x : NormalPoint L d | x.val ∈ zeroLocus L I} := Set.ext eq
  have closed : IsClosed S := setEq.symm ▸ cone_closed I hg
  refine ⟨closed, ?_, ?_⟩
  · rw [setEq]
    exact Subtype.irreducibleSpace ⟨cone_nonempty I hp hg hd, cone_preirreducible I hg⟩
  rw [topologicalKrullDim, krullDim]
  refine iSup_le fun c => ?_
  suffices c.length ≤ 2 by exact_mod_cast this
  by_contra! hlen
  let f := IrreducibleCloseds.map (Subtype.val : S → NormalPoint L d) continuous_subtype_val
  have hf : StrictMono f := IrreducibleCloseds.map_strictMono_of_isInducing .subtypeVal
  let z := fun i : Fin (c.length + 1) => f (c i)
  let r := fun i => Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ coneIdeal (z i))
  have grow : StrictMono r := by
    intro i j hij
    have strict : z i < z j := hf (c.strictMono hij)
    have less : (z i : Set (NormalPoint L d)) ⊂ (z j : Set (NormalPoint L d)) := strict
    exact cone_drop _ _ (cone_prime (z j).isIrreducible) (cone_prime (z i).isIrreducible)
      (cone_strict (z i).isClosed less)
  have low (n : ℕ) (hn : n < c.length + 1) : (n : Cardinal) < r ⟨n, hn⟩ := by
    induction n with
    | zero =>
      rw [Nat.cast_zero]
      exact positive_rank (z ⟨0,hn⟩).isIrreducible
    | succ n ih =>
      rw [Nat.cast_succ]
      exact lt_of_le_of_lt (Cardinal.natCast_add_one_le_iff.mpr (ih (by omega)))
        (grow (by simp))
  let i : Fin (c.length+1) := ⟨3,by omega⟩
  have upper : r i ≤ 3 := by
    apply rank_bound S I hg hd eq
    apply closure_minimal _ closed
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  exact (not_lt_of_ge upper) (by simpa [i] using low 3 (by omega))

end Q476.Algo

