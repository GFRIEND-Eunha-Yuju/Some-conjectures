import Q476.CurveRealization
import Q476.CurveRestrict

/-! An extension-field lift need only project back on its own forward orbit.
The orbit subtype carries a proof of reachability. Its first index can be
computed without a decision procedure for membership in the orbit. -/

namespace Q476.CurveReachable

open Q476.CurveRealization Q476.CurveModels

universe u v w s

variable {Y : Type v} (f : Y → Y) (Q : Y)

abbrev Orbit := {z : Y // ∃ n : ℕ, f^[n] Q = z}

def start : Orbit f Q := ⟨Q, 0, rfl⟩

def step (z : Orbit f Q) : Orbit f Q :=
  ⟨f z.val, by
    obtain ⟨n, h⟩ := z.property
    exact ⟨n + 1, by rw [Function.iterate_succ_apply', h]⟩⟩

def index [DecidableEq Y] (z : Orbit f Q) : ℕ := Nat.find z.property

theorem index_spec [DecidableEq Y] (z : Orbit f Q) :
    f^[index f Q z] Q = z.val := Nat.find_spec z.property

variable {X : Type u} {E : Type s} {x : ℕ → X} {hit : X → Bool}
  {y : ℕ → E} {test : E → Bool} {i j : ℕ}

def project (p : Presentation.{s,v,w} y test i j) (r : ℕ) (z : Orbit p.u p.Q)
    (x : ℕ → X) : X :=
  let _ := p.equality
  x (i + j * index p.u p.Q z + r)

theorem project_spec (p : Presentation.{s,v,w} y test i j)
    (e : X ↪ E) (orbit : ∀ n, e (x n) = y n)
    (r : ℕ) (hr : r ≤ j) (z : Orbit p.u p.Q) :
    e (project p r z x) = p.π r z.val := by
  let _ := p.equality
  unfold project
  rw [orbit, p.projection.project p.orbit p.start _ hr, index_spec]

theorem projection (p : Presentation.{s,v,w} y test i j)
    (e : X ↪ E) (orbit : ∀ n, e (x n) = y n)
    (g : X → Option X) (legal : ∀ n, g (x n) = some (x (n + 1))) :
    CurveLift.ProjectionData g (step p.u p.Q) (fun r z => project p r z x) j := by
  refine ⟨p.projection.positive, ?_, ?_⟩
  · intro z
    apply e.injective
    rw [project_spec p e orbit j le_rfl, project_spec p e orbit 0 (Nat.zero_le j)]
    exact p.projection.returns z.val
  · intro r hr z a ha
    let _ := p.equality
    exact Option.some.inj (ha.symm.trans (legal (i + j * index p.u p.Q z + r)))

theorem start_spec (p : Presentation.{s,v,w} y test i j)
    (e : X ↪ E) (orbit : ∀ n, e (x n) = y n) :
    project p 0 (start p.u p.Q) x = x i := by
  apply e.injective
  rw [project_spec p e orbit 0 (Nat.zero_le j), orbit]
  exact p.start

def restrictModel (p : Presentation.{s,v,w} y test i j)
    (e : X ↪ E) (orbit : ∀ n, e (x n) = y n)
    (target : ∀ a, test (e a) = hit a) (r : ℕ) (hr : r < j)
    (finite : Set.Finite {z | hit (project p r z x) = true}) :
    Model (step p.u p.Q) (start p.u p.Q) (fun z => hit (project p r z x)) := by
  let _ := p.integral
  let _ := p.noetherian
  have agree (z : Orbit p.u p.Q) :
      hit (project p r z x) = test (p.π r z.val) := by
    rw [← target, project_spec p e orbit r hr.le]
  match p.genericTest r with
  | .isTrue hall =>
    have all : (Set.univ : Set (Orbit p.u p.Q)).Finite := by
      apply finite.subset
      intro z _
      change hit (project p r z x) = true
      rw [agree, p.compatible r hr]
      exact CurveNormalization.all_of_generic (p.maps r) p.closed hall _
    have small : Finite (Orbit p.u p.Q) := Set.finite_univ_iff.mp all
    exact .finite Set.univ Set.finite_univ (Set.mem_univ _) (fun _ _ => Set.mem_univ _)
  | .isFalse hall =>
    have source : Set.Finite {z | test (p.π r z) = true} := by
      have pre := CurveNormalization.finite_of_not_generic p.dim (p.maps r) p.closed hall
      exact (pre.preimage_embedding p.points).subset fun z h => (p.compatible r hr z).mp h
    let incl : Orbit p.u p.Q ↪ p.Y := ⟨Subtype.val, Subtype.val_injective⟩
    exact CurveRestrict.model incl (start p.u p.Q) (fun _ => rfl) agree
      (p.classify r hr source)

def presentation (p : Presentation.{s,v,w} y test i j)
    (e : X ↪ E) (orbit : ∀ n, e (x n) = y n)
    (target : ∀ a, test (e a) = hit a)
    (g : X → Option X) (legal : ∀ n, g (x n) = some (x (n + 1))) :
    Presentation.{u,v,w} x hit i j where
  Y := Orbit p.u p.Q
  equality := by let _ := p.equality; infer_instance
  g := g
  u := step p.u p.Q
  π := fun r z => project p r z x
  Q := start p.u p.Q
  projection := projection p e orbit g legal
  orbit := legal
  start := start_spec p e orbit
  C := p.C
  S := p.S
  integral := p.integral
  noetherian := p.noetherian
  dim := p.dim
  points := (⟨Subtype.val, Subtype.val_injective⟩ : Orbit p.u p.Q ↪ p.Y).trans p.points
  maps := p.maps
  V := p.V
  closed := p.closed
  compatible := by
    intro r hr z
    change hit (project p r z x) = true ↔ _
    rw [← target, project_spec p e orbit r hr.le]
    exact p.compatible r hr z.val
  genericTest := p.genericTest
  classify := restrictModel p e orbit target

end Q476.CurveReachable
