import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

namespace Q478.Cover

variable {n R K : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing K]

/-- Reduction of the entire matrix group over the chosen coefficient ring. -/
def reduceGL (f : R →+* K) : (Matrix n n R)ˣ →* (Matrix n n K)ˣ :=
  Units.map (f.mapMatrix.toMonoidHom)

theorem finiteGL [Finite K] : Finite (Matrix n n K)ˣ :=
  Finite.of_injective (fun A : (Matrix n n K)ˣ => (A : Matrix n n K))
    (fun _ _ h => Units.ext h)

/-- The chosen entry has already been inverted in the coefficient ring. -/
theorem reduceGL_ne_one [Nontrivial K] (f : R →+* K) (A : (Matrix n n R)ˣ)
    (h : ∃ i j, IsUnit (((A : Matrix n n R) - 1) i j)) :
    reduceGL f A ≠ 1 := by
  obtain ⟨i, j, hij⟩ := h
  intro he
  have hm : f.mapMatrix (A : Matrix n n R) = 1 :=
    congrArg (fun B : (Matrix n n K)ˣ => (B : Matrix n n K)) he
  apply (hij.map f).ne_zero
  change f.mapMatrix ((A : Matrix n n R) - 1) i j = 0
  rw [map_sub, map_one, hm, sub_self] <;> rfl

theorem reduceGL_avoids {G : Type*} [Group G] [Nontrivial K]
    (f : R →+* K) (ρ : G →* (Matrix n n R)ˣ) (S : Set G)
    (h : ∀ g ∈ S, ∃ i j, IsUnit (((ρ g : Matrix n n R) - 1) i j)) :
    ∀ g ∈ S, ((reduceGL f).comp ρ) g ≠ 1 :=
  fun g hg => reduceGL_ne_one f (ρ g) (h g hg)

end Q478.Cover
