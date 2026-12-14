import Q476.AlgoLoci
import Q476.CurveRelation
import Q476.NormalNoetherian
import Batteries.Tactic.OpenPrivate

/-! A target pulled back to a periodic curve has either every legal point
or finitely many legal points. The intermediate iterates must all exist. -/

namespace Q476.Algo

open TopologicalSpace
open scoped Q476.Algo.Zariski
open private finite_missed_preimage from Q476.AlgoDominance
attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type*} [Field L] [DecidableEq L] {d : ℕ}

structure ReturnGeometry (C H : DNF (Fin d) L)
    (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (S : Set (NormalPoint L d)) : Prop where
  hj : 0 < j
  hr : r < j
  closed : IsClosed {p : NormalPoint L d | DNF.Holds C p.val}
  irreducible : IrreducibleSpace {p : NormalPoint L d // DNF.Holds C p.val}
  dim : topologicalKrullDim {p : NormalPoint L d // DNF.Holds C p.val} ≤ 1
  target_closed : IsClosed {p : NormalPoint L d | DNF.Holds H p.val}
  inside : ∀ p : NormalPoint L d, DNF.Holds C p.val → p ∈ S
  homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ i, (chart i).toMv.IsHomogeneous n
  agree : ∀ chart ∈ charts, ∀ p ∈ S, ∀ h : chartValue chart p.val ≠ 0,
    projectiveStep charts p = some (decode ⟨chartValue chart p.val, h⟩)
  stable : ∀ p ∈ S, ∀ q, projectiveStep charts p = some q → q ∈ S
  into : ∀ x y : NormalPoint L d, DNF.Holds C x.val →
    partialIterate (projectiveStep charts) j x = some y → DNF.Holds C y.val
  distinct : ∃ x y z w : NormalPoint L d, DNF.Holds C x.val ∧ DNF.Holds C z.val ∧
    partialIterate (projectiveStep charts) j x = some y ∧
    partialIterate (projectiveStep charts) j z = some w ∧ y ≠ w
  cone : ∃ J : Ideal (MvPolynomial (Fin d) L), J.IsPrime ∧
    J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin d) L) ∧
    Algebra.trdeg L (MvPolynomial (Fin d) L ⧸ J) = 2 ∧
    ∀ x : NormalPoint L d, DNF.Holds C x.val ↔ x.val ∈ MvPolynomial.zeroLocus L J

namespace ReturnGeometry

variable {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {S : Set (NormalPoint L d)} (g : ReturnGeometry C H charts j r S)

include g

theorem continuous : ContinuousOn (definedValue charts) (S ∩ atlasDomain charts) := by
  refine continuousOn_atlasDomain S charts g.homogeneous _ ?_
  intro chart hc p hp hn
  exact ((projectiveStep_graph charts p _).mp (g.agree chart hc p hp hn)).2

theorem maps : Set.MapsTo (definedValue charts) (S ∩ atlasDomain charts) S := by
  intro p hp
  exact g.stable p hp.1 _ ((projectiveStep_graph charts p _).mpr ⟨hp.2, rfl⟩)

theorem graph (n : ℕ) (p : NormalPoint L d) (hp : DNF.Holds C p.val)
    (q : NormalPoint L d) :
    partialIterate (projectiveStep charts) n p = some q ↔
      p ∈ iteratedDomain S (atlasDomain charts) (definedValue charts) n ∧
      (definedValue charts)^[n] p = q :=
  iteratedDomain_graph _ _ _ _ (fun x _ y => projectiveStep_graph charts x y)
    g.maps n p (g.inside p hp) q

variable [CharZero L] [Encodable L] [IsAlgClosed L]

theorem finite_target (notWhole : CurveRelation.whole charts r C H ≠ true) :
    {p : NormalPoint L d | DNF.Holds C p.val ∧ ∃ q,
      partialIterate (projectiveStep charts) r p = some q ∧ DNF.Holds H q.val}.Finite := by
  letI := g.irreducible
  letI : NoetherianSpace (NormalPoint L d) := Zariski.normalNoetherian
  letI := NoetherianSpace.set {p : NormalPoint L d | DNF.Holds C p.val}
  have miss : ∃ p q : NormalPoint L d, DNF.Holds C p.val ∧
      partialIterate (projectiveStep charts) r p = some q ∧ ¬ DNF.Holds H q.val := by
    by_contra no
    apply notWhole
    apply (CurveRelation.whole_iff charts r C H).mpr
    intro p q hp run
    exact Classical.byContradiction fun h => no ⟨p, q, hp, run, h⟩
  obtain ⟨p, q, hp, run, outside⟩ := miss
  obtain ⟨domain, value⟩ := (g.graph r p hp q).mp run
  have finite := finite_missed_preimage g.closed
    (curve_proper_finite _ g.dim)
    (iteratedDomain_continuous _ _ _ g.continuous r)
    _ g.target_closed p ⟨hp, domain⟩ (by rw [value]; exact outside)
  apply finite.subset
  rintro x ⟨hx, y, hxy, hy⟩
  obtain ⟨dx, rfl⟩ := (g.graph r x hx y).mp hxy
  exact ⟨⟨hx, dx⟩, hy⟩

end ReturnGeometry
end Q476.Algo
