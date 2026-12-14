import Q476.AlgoBranches
import Q476.AlgoContinuity
import Q476.AlgoCurves
import Q476.AlgoIteratedDomain

/-! Build the iterated domains and the geometric periodicity criterion on
normalized projective points. Chart agreement is required on the surface. -/

namespace Q476.Algo

open scoped Q476.Algo.Zariski
open TopologicalSpace

variable {K L : Type*} [Field K] [Field L] {d s : ℕ}

def definedValue [DecidableEq L] (charts : List (Fin d → PolyExpr (Fin d) L))
    (p : NormalPoint L d) : NormalPoint L d :=
  (projectiveStep charts p).getD p

theorem projectiveStep_graph [DecidableEq L] (charts : List (Fin d → PolyExpr (Fin d) L))
    (p q : NormalPoint L d) :
    projectiveStep charts p = some q ↔ p ∈ atlasDomain charts ∧ definedValue charts p = q := by
  have iffNone : projectiveStep charts p = none ↔ p ∉ atlasDomain charts := by
    simp [projectiveStep, atlasStep, firstChart_eq_none_iff, atlasDomain]
  unfold definedValue
  cases h : projectiveStep charts p with
  | none => simp [(iffNone.mp h)]
  | some y =>
    have mem : p ∈ atlasDomain charts := by
      by_contra hn
      have contra := h.symm.trans (iffNone.mpr hn)
      cases contra
    simp [mem]

/-- The algebraic curve hypotheses suffice for all iterated return tests. -/
structure ProjectiveLoci [DecidableEq L] (charts : List (Fin d → PolyExpr (Fin d) L))
    (components : Fin s → DNF (Fin d) L) where
  surface : Set (NormalPoint L d)
  homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n
  agree : ∀ chart ∈ charts, ∀ p ∈ surface, ∀ h : chartValue chart p.val ≠ 0,
    projectiveStep charts p = some (decode ⟨chartValue chart p.val, h⟩)
  stable : ∀ p ∈ surface, ∀ q, projectiveStep charts p = some q → q ∈ surface
  inside : ∀ c, ∀ p : NormalPoint L d, DNF.Holds (components c) p.val → p ∈ surface
  closed : ∀ c, IsClosed {p : NormalPoint L d | DNF.Holds (components c) p.val}
  irreducible : ∀ c, IrreducibleSpace {p : NormalPoint L d // DNF.Holds (components c) p.val}
  noetherian : ∀ c, NoetherianSpace {p : NormalPoint L d // DNF.Holds (components c) p.val}
  dim : ∀ c, topologicalKrullDim {p : NormalPoint L d // DNF.Holds (components c) p.val} ≤ 1

variable [DecidableEq L]

theorem ProjectiveLoci.continuous {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin s → DNF (Fin d) L} (g : ProjectiveLoci charts components) :
    ContinuousOn (definedValue charts) (g.surface ∩ atlasDomain charts) := by
  refine continuousOn_atlasDomain g.surface charts g.homogeneous _ ?_
  intro chart hc p hp hn
  exact ((projectiveStep_graph charts p _).mp (g.agree chart hc p hp hn)).2

theorem ProjectiveLoci.maps {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin s → DNF (Fin d) L} (g : ProjectiveLoci charts components) :
    Set.MapsTo (definedValue charts) (g.surface ∩ atlasDomain charts) g.surface := by
  intro p hp
  exact g.stable p hp.1 _ ((projectiveStep_graph charts p _).mpr ⟨hp.2, rfl⟩)

def buildComponentLoci (φ : K →+* L) (charts : List (Fin d → PolyExpr (Fin d) K))
    (k : ℕ) (components : Fin s → DNF (Fin d) L)
    (g : ProjectiveLoci (charts.map (mapChart φ)) components) :
    ComponentLoci φ charts k components where
  surface := g.surface
  inside := g.inside
  closed := g.closed
  proper := by
    intro c
    letI := g.irreducible c
    letI := g.noetherian c
    exact curve_proper_finite {p : NormalPoint L d | DNF.Holds (components c) p.val} (g.dim c)
  size := by
    intro c
    letI := g.irreducible c
    exact curve_subsingleton_or_infinite {p : NormalPoint L d | DNF.Holds (components c) p.val}
  domain := fun j => iteratedDomain g.surface (atlasDomain (charts.map (mapChart φ)))
    (definedValue (charts.map (mapChart φ))) (k*j)
  iterate := fun j => (definedValue (charts.map (mapChart φ)))^[k*j]
  openDomain := fun j _ =>
    iteratedDomain_open _ _ _ ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩
      g.maps g.continuous (k*j)
  continuous := fun j _ => iteratedDomain_continuous _ _ _ g.continuous (k*j)
  graph := fun j _ => iteratedDomain_graph _ _ _ _
    (fun p _ q => projectiveStep_graph (charts.map (mapChart φ)) p q) g.maps (k*j)

end Q476.Algo
