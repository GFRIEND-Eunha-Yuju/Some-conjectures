import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Q478.Cover

variable {C G : Type*} [Group G]

/-- Multiply in chart order, without commuting the local monodromies. -/
def boundaryWord {n m : ℕ} (T : Fin n → G) (a : Fin n → Fin m) : G :=
  (List.ofFn fun i => T i ^ (a i).val).prod

variable [Fintype C] (k : C → ℕ) (m : ℕ) (T : (c : C) → Fin (k c) → G)

/-- All nonidentity products across charts, allowing variable boundary ranks. -/
noncomputable def boundaryProducts : Finset G := by
  classical
  exact (Finset.univ.image (fun p : Σ c : C, Fin (k c) → Fin m =>
    boundaryWord (T p.1) p.2)).filter (fun g => g ≠ 1)

theorem mem_boundaryProducts (g : G) :
    g ∈ boundaryProducts k m T ↔
      g ≠ 1 ∧ ∃ c, ∃ a : Fin (k c) → Fin m, boundaryWord (T c) a = g := by
  classical
  unfold boundaryProducts
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨c, a⟩, _, h⟩, hg⟩
    exact ⟨hg, c, a, h⟩
  · rintro ⟨hg, c, a, h⟩
    exact ⟨⟨⟨c, a⟩, Finset.mem_univ _, h⟩, hg⟩

theorem boundaryProducts_ne_one {g : G} (hg : g ∈ boundaryProducts k m T) :
    g ≠ 1 :=
  ((mem_boundaryProducts k m T g).mp hg).1

end Q478.Cover
