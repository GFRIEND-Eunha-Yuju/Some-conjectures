import Q472.Presentation.Jobs
import Q472.Presentation.Fibres

/-!
Compile two affine actions to a finite list of integer matrix instances.
The correctness statement holds pointwise in the original times.
-/

namespace Q472.Presentation

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

section Coordinates

variable {s : ℕ} (f : (Fin s → ℤ) →+ G) (P : Projection f)
variable (φ ψ : G →+ G)
variable (hφ : ∀ c, ∃ d, f d = φ (f c)) (hψ : ∀ c, ∃ d, f d = ψ (f c))
variable (p q t u : G) (hp : ∃ c, f c = p) (hq : ∃ c, f c = q)
variable (ht : ∃ c, f c = t) (hu : ∃ c, f c = u)

def coordinateJobs : List (Job (s+1)) :=
  Jobs.enumerate f P (Reduction.orbit f P φ hφ p t hp ht) (Reduction.orbit f P ψ hψ q u hq hu)

theorem coordinateJobs_spec (n m : ℕ) :
    (fun x => φ x + t)^[n] p = (fun x => ψ x + u)^[m] q ↔
    ∃ c ∈ coordinateJobs f P φ ψ hφ hψ p q t u hp hq ht hu, ∃ k l : ℕ,
      c.problem.Hit k l ∧ n = c.leftTime k ∧ m = c.rightTime l := by
  have h := Jobs.hit_times f P (Reduction.orbit f P φ hφ p t hp ht)
    (Reduction.orbit f P ψ hψ q u hq hu) n m
  refine Iff.trans ?_ h
  change _ ↔ f (Actions.trajectory f φ hφ p t hp ht n) =
    f (Actions.trajectory f ψ hψ q u hq hu m)
  rw [Actions.trajectory_spec, Actions.trajectory_spec]

end Coordinates

variable [IsNoetherian ℤ G] (φ ψ : G →+ G) (tests : FibreTests G) (p q t u : G)

def compileGroup :
    List (Job ((Common.chosenList φ ψ [p, q, t, u]).length + 1)) :=
  let seed := [p, q, t, u]
  let ev := Lists.evaluate (Common.chosenList φ ψ seed)
  coordinateJobs ev (Projection.compute ev tests PrimeExistence.of_noetherian) φ ψ
    (fun c => (Common.stable φ ψ seed c).1) (fun c => (Common.stable φ ψ seed c).2)
    p q t u (Common.seed_coords φ ψ seed (x := p) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := q) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := t) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := u) (by simp [seed]))

theorem compileGroup_spec (n m : ℕ) :
    (fun x => φ x + t)^[n] p = (fun x => ψ x + u)^[m] q ↔
    ∃ c ∈ compileGroup φ ψ tests p q t u, ∃ k l : ℕ,
      c.problem.Hit k l ∧ n = c.leftTime k ∧ m = c.rightTime l := by
  let seed := [p, q, t, u]
  let ev := Lists.evaluate (Common.chosenList φ ψ seed)
  exact coordinateJobs_spec ev (Projection.compute ev tests PrimeExistence.of_noetherian) φ ψ
    (fun c => (Common.stable φ ψ seed c).1) (fun c => (Common.stable φ ψ seed c).2)
    p q t u (Common.seed_coords φ ψ seed (x := p) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := q) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := t) (by simp [seed]))
    (Common.seed_coords φ ψ seed (x := u) (by simp [seed])) n m

theorem compileGroup_hit :
    (∃ n m : ℕ, (fun x => φ x + t)^[n] p = (fun x => ψ x + u)^[m] q) ↔
    ∃ c ∈ compileGroup φ ψ tests p q t u, ∃ k l : ℕ, c.problem.Hit k l := by
  constructor
  · rintro ⟨n, m, h⟩
    obtain ⟨c, hc, k, l, he, _, _⟩ := (compileGroup_spec φ ψ tests p q t u n m).mp h
    exact ⟨c, hc, k, l, he⟩
  · rintro ⟨c, hc, k, l, he⟩
    exact ⟨c.leftTime k, c.rightTime l, (compileGroup_spec φ ψ tests p q t u _ _).mpr
      ⟨c, hc, k, l, he, rfl, rfl⟩⟩

end Q472.Presentation
