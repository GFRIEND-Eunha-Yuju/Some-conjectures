import Q476.GeomReturnLocus
import Q476.NormalNoetherian

namespace Q476.GeomCoverAssembly

open Algo GeomInverse
open scoped Q476.Algo.Zariski

universe u
variable {L : Type u} [Field L] {n d Δ b : ℕ}

def active (S : Set (NormalPoint L d × NormalPoint L d))
    (C : Set (NormalPoint L d)) : Prop :=
  (C ∩ Prod.fst '' S).Infinite

def covers (S : Set (NormalPoint L d × NormalPoint L d))
    (C : Set (NormalPoint L d)) (G : Component.{u,u,u} d Δ b L) : Prop :=
  ∀ x y, (x,y) ∈ S → x ∈ C → ∃ z, G.x z = x.val ∧ G.y z = y.val

theorem separate (S : Set (NormalPoint L d × NormalPoint L d))
    (part : Fin n → Set (NormalPoint L d))
    (closed : ∀ i, IsClosed (part i))
    (proper : ∀ i, ∀ D : Set (NormalPoint L d), D ⊆ part i → IsClosed D →
      D ≠ part i → D.Finite)
    (minimal : ∀ i, ∃ x ∈ part i, ∀ j, j ≠ i → x ∉ part j)
    (cover : ∀ x y, (x,y) ∈ S → ∃ i, x ∈ part i)
    (i : Fin n) (hi : active S (part i)) (G : Component.{u,u,u} d Δ b L)
    (hg : covers S (part i) G) : GeomMasked.Separated G S := by
  classical
  let other := ⋃ j : {j : Fin n // j ≠ i}, part j.val
  have hc : IsClosed other := isClosed_iUnion_of_finite (fun j => closed j.val)
  obtain ⟨x,hx,hout⟩ := minimal i
  have small := proper i (part i ∩ other) Set.inter_subset_left ((closed i).inter hc) (by
    intro he
    have h : x ∈ part i ∩ other := he.symm ▸ hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h.2
    exact hout _ j.property hj)
  have exists_good : ∃ a ∈ part i ∩ Prod.fst '' S, a ∉ other := by
    by_contra! h
    exact hi (small.subset (fun a ha => ⟨ha.1,h a ha⟩))
  obtain ⟨a,⟨ha,⟨⟨p,q⟩,hpq,hp⟩⟩,hne⟩ := exists_good
  change p = a at hp
  subst a
  obtain ⟨z,hz,_⟩ := hg p q hpq ha
  obtain ⟨F,m,hF,hn,hv⟩ := homogeneous_neighbourhood hc.isOpen_compl p hne
  refine ⟨z,F,m,hF,by rw [hz]; exact hn,?_⟩
  intro r s hrs hnz
  obtain ⟨j,hj⟩ := cover r s hrs
  by_cases hji : j = i
  · exact hg r s hrs (hji ▸ hj)
  exact (hnz (hv r fun h => h (Set.mem_iUnion.mpr ⟨⟨j,hji⟩,hj⟩))).elim

theorem assemble (S : Set (NormalPoint L d × NormalPoint L d))
    (value : NormalPoint L d → NormalPoint L d)
    (graph : ∀ x y, (x,y) ∈ S → value x = y)
    (part : Fin n → Set (NormalPoint L d))
    (closed : ∀ i, IsClosed (part i))
    (proper : ∀ i, ∀ D : Set (NormalPoint L d), D ⊆ part i → IsClosed D →
      D ≠ part i → D.Finite)
    (minimal : ∀ i, ∃ x ∈ part i, ∀ j, j ≠ i → x ∉ part j)
    (cover : ∀ x y, (x,y) ∈ S → ∃ i, x ∈ part i)
    (build : ∀ i, active S (part i) → ∃ G : Component.{u,u,u} d Δ b L,
      covers S (part i) G) :
    ∃ (t : ℕ) (C : Fin t → Component.{u,u,u} d Δ b L)
        (isolated : Set (NormalPoint L d × NormalPoint L d)),
      isolated.Finite ∧
      (∀ x y, (x,y) ∈ S → (x,y) ∉ isolated →
        ∃ i z, (C i).x z = x.val ∧ (C i).y z = y.val) ∧
      ∀ i, GeomMasked.Separated (C i) S := by
  classical
  let A := {i : Fin n // active S (part i)}
  let B := {i : Fin n // ¬ active S (part i)}
  let bad := ⋃ i : B, part i.val ∩ Prod.fst '' S
  have finite : bad.Finite := Set.finite_iUnion fun i => not_not.mp i.property
  let e := Fintype.equivFin A
  choose G hG using fun i : A => build i.val i.property
  refine ⟨Fintype.card A, fun i => G (e.symm i), _,
    finite.image (fun x => (x, value x)), ?_, ?_⟩
  · intro x y hxy hout
    obtain ⟨i,hi⟩ := cover x y hxy
    have ha : active S (part i) := by
      intro hf
      have hbad : x ∈ bad :=
        Set.mem_iUnion.mpr ⟨⟨i,fun h => h hf⟩, hi, (x,y),hxy,rfl⟩
      exact hout ⟨x,hbad,Prod.ext rfl (graph x y hxy)⟩
    let j : A := ⟨i,ha⟩
    refine ⟨e j, hG (e.symm (e j)) x y hxy ?_⟩
    rw [e.symm_apply_apply]
    exact hi
  · intro i
    exact separate S part closed proper minimal cover (e.symm i).val (e.symm i).property
      _ (hG (e.symm i))

end Q476.GeomCoverAssembly
