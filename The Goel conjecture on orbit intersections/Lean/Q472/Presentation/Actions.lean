import Q472.Presentation.Common
import Q472.Presentation.Presentation

/-!
Lift both additive maps to integer matrices on a common list of generators.
The matrix columns are found by a terminating integer search. Equal points
can have different coordinates. The final test takes the difference modulo
the computed relation lattice.
-/

namespace Q472.Presentation.Actions

open Lists Common

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {s : ℕ}

def vector (s n : ℕ) : Fin s → ℤ :=
  (Encodable.decode (α := Fin s → ℤ) n).getD 0

variable (f : (Fin s → ℤ) →+ G)

theorem witness (x : G) (hx : ∃ c, f c = x) : ∃ n, f (vector s n) = x := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨Encodable.encode c, by simp [vector, Encodable.encodek, hc]⟩

def coords (x : G) (hx : ∃ c, f c = x) : Fin s → ℤ :=
  vector s (Nat.find (witness f x hx))

theorem coords_spec (x : G) (hx : ∃ c, f c = x) : f (coords f x hx) = x :=
  Nat.find_spec (witness f x hx)

def lift (φ : G →+ G) (hs : ∀ c, ∃ d, f d = φ (f c)) :
    (Fin s → ℤ) →+ (Fin s → ℤ) :=
  Columns.columns (fun i => coords f _ (hs (Pi.single i (1 : ℤ))))

theorem lift_spec (φ : G →+ G) (hs : ∀ c, ∃ d, f d = φ (f c)) (x : Fin s → ℤ) :
    f (lift f φ hs x) = φ (f x) := by
  change f (∑ i, x i • coords f _ (hs (Pi.single i (1 : ℤ)))) = φ (f x)
  have expand : (∑ i, x i • (Pi.single i (1 : ℤ) : Fin s → ℤ)) = x := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [zsmul_eq_mul]
    · intro i _ hij
      simp [Pi.single_apply, hij, Ne.symm hij]
    · simp
  calc
    _ = φ (f (∑ i, x i • (Pi.single i (1 : ℤ) : Fin s → ℤ))) := by
      simp only [map_sum, map_zsmul, coords_spec]
    _ = φ (f x) := by rw [expand]

def trajectory (φ : G →+ G) (hs : ∀ c, ∃ d, f d = φ (f c))
    (p t : G) (hp : ∃ c, f c = p) (ht : ∃ c, f c = t) (n : ℕ) : Fin s → ℤ :=
  (fun x => lift f φ hs x + coords f t ht)^[n] (coords f p hp)

theorem trajectory_spec (φ : G →+ G) (hs : ∀ c, ∃ d, f d = φ (f c))
    (p t : G) (hp : ∃ c, f c = p) (ht : ∃ c, f c = t) (n : ℕ) :
    f (trajectory f φ hs p t hp ht n) = (fun x => φ x + t)^[n] p := by
  unfold trajectory
  induction n with
  | zero => exact coords_spec f p hp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (map_add f _ _).trans (by rw [lift_spec, ih, coords_spec])

variable [IsNoetherian ℤ G]

/-- The two affine orbits and their full relation module are computed on
the same finite list. The initial points and translations may coincide. -/
theorem meeting_iff (φ ψ : G →+ G) (seed : List G) (tests : FibreTests G)
    {p q t u : G} (hp : p ∈ seed) (hq : q ∈ seed) (ht : t ∈ seed) (hu : u ∈ seed)
    (n m : ℕ) :
    (fun x => φ x + t)^[n] p = (fun x => ψ x + u)^[m] q ↔
    let ev := evaluate (chosenList φ ψ seed)
    trajectory ev φ (fun c => (stable φ ψ seed c).1) p t
        (seed_coords φ ψ seed hp) (seed_coords φ ψ seed ht) n -
      trajectory ev ψ (fun c => (stable φ ψ seed c).2) q u
        (seed_coords φ ψ seed hq) (seed_coords φ ψ seed hu) m ∈
      Submodule.span ℤ (↑(kernelGenerators ev tests PrimeExistence.of_noetherian) :
        Set (Fin (chosenList φ ψ seed).length → ℤ)) := by
  dsimp only
  rw [← kernelGenerators_spec, map_sub, trajectory_spec, trajectory_spec, sub_eq_zero]

end Q472.Presentation.Actions
