import Q476.AlgoReturnGeometry

namespace Q476.Algo.ReturnGeometry

open TopologicalSpace
open scoped Q476.Algo.Zariski
open private finite_missed_preimage from Q476.AlgoDominance

variable {L : Type*} [Field L] [DecidableEq L] {d : ℕ}
  {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {S : Set (NormalPoint L d)} (g : ReturnGeometry C H charts j r S)

include g

theorem return_preimage (p : NormalPoint L d) :
    {x : NormalPoint L d | DNF.Holds C x.val ∧
      partialIterate (projectiveStep charts) j x = some p}.Finite := by
  letI := g.irreducible
  letI := NoetherianSpace.set {x : NormalPoint L d | DNF.Holds C x.val}
  have miss : ∃ x y : NormalPoint L d, DNF.Holds C x.val ∧
      partialIterate (projectiveStep charts) j x = some y ∧ y ≠ p := by
    obtain ⟨x,y,z,w,hx,hz,xy,zw,ne⟩ := g.distinct
    by_cases eq : y = p
    · exact ⟨z,w,hz,zw,fun e => ne (eq.trans e.symm)⟩
    exact ⟨x,y,hx,xy,eq⟩
  obtain ⟨x,y,hx,xy,ne⟩ := miss
  obtain ⟨domain, value⟩ := (g.graph j x hx y).mp xy
  have finite := finite_missed_preimage g.closed (curve_proper_finite _ g.dim)
    (iteratedDomain_continuous _ _ _ g.continuous j) {p} isClosed_singleton
    x ⟨hx, domain⟩ (by rw [value]; exact ne)
  apply finite.subset
  rintro z ⟨hz, hzp⟩
  obtain ⟨dz, value⟩ := (g.graph j z hz p).mp hzp
  exact ⟨⟨hz,dz⟩, value⟩

theorem undefined_finite :
    {x : NormalPoint L d | DNF.Holds C x.val ∧
      partialIterate (projectiveStep charts) j x = none}.Finite := by
  letI := g.irreducible
  letI := NoetherianSpace.set {x : NormalPoint L d | DNF.Holds C x.val}
  obtain ⟨V, openV, eq⟩ := iteratedDomain_open S (atlasDomain charts) (definedValue charts)
    ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩ g.maps g.continuous j
  have proper : {x : NormalPoint L d | DNF.Holds C x.val} ∩ Vᶜ ≠
      {x : NormalPoint L d | DNF.Holds C x.val} := by
    intro he
    obtain ⟨x, y, _, _, hx, _, run, _, _⟩ := g.distinct
    have domain := ((g.graph j x hx y).mp run).1
    rw [← eq] at domain
    have bad : x ∈ {z : NormalPoint L d | DNF.Holds C z.val} ∩ Vᶜ := by
      rw [he]
      exact hx
    exact bad.2 domain.2
  apply (curve_proper_finite _ g.dim _ Set.inter_subset_left
    (g.closed.inter openV.isClosed_compl) proper).subset
  rintro x ⟨hx, undefined⟩
  refine ⟨hx, fun hv => ?_⟩
  have domain : x ∈ S ∩ V := ⟨g.inside x hx, hv⟩
  rw [eq] at domain
  have run := (g.graph j x hx _).mpr ⟨domain, rfl⟩
  rw [undefined] at run
  contradiction

end Q476.Algo.ReturnGeometry
