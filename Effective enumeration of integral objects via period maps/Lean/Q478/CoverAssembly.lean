import Q478.CoverFinite
import Q478.CoverBoundary
import Q478.CoverAction
import Q478.CoverReduction

/-! The finite group part of the choice of cover in §4.3.
The coefficient ring, the representation over it and its finite residue
field are inputs to the reduction version. -/

namespace Q478.Cover

universe u

variable {C P : Type*} {G : Type u} [Fintype C] [Group P] [Group G]
  (k : C → ℕ) (m : ℕ) (T : (c : C) → Fin (k c) → G)

/-- A single finite quotient works at all charts and on all sheets. -/
theorem choose_boundary_cover (ρ : P →* G) (h : ResiduallyFiniteByMaps G) :
    ∃ q : FiniteImage G,
      (∀ c (a : Fin (k c) → Fin m), boundaryWord (T c) a ≠ 1 →
        ∀ g : G, q.map (g * boundaryWord (T c) a * g⁻¹) ≠ 1) ∧
      (∀ x : q.carrier, {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker) := by
  obtain ⟨q, hq⟩ := simultaneous_quotient h _ (boundaryProducts k m T).finite_toSet
  refine ⟨q, ?_, fun x => restricted_stabilizer q.map ρ x⟩
  intro c a ha g
  exact hq _ ((mem_boundaryProducts k m T _).mpr ⟨ha, c, a, rfl⟩) ha g

/-- Reduction after inverting one entry for each forbidden word.
The action has no fixed point for any change of the path to the chart. -/
theorem reduction_cover {n R : Type*} {K : Type u} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing K] [Nontrivial K] [Finite K]
    (f : R →+* K) (M : G →* (Matrix n n R)ˣ)
    (inverted : ∀ w ∈ boundaryProducts k m T,
      ∃ i j, IsUnit (((M w : Matrix n n R) - 1) i j)) (ρ : P →* G) :
    (∀ w ∈ boundaryProducts k m T, ∀ g : G, ∀ x : (Matrix n n K)ˣ,
      (reduceGL f).comp M (g * w * g⁻¹) * x ≠ x) ∧
    (∀ x : (Matrix n n K)ˣ,
      {p : P | (reduceGL f).comp M (ρ p) * x = x} =
        ↑(((reduceGL f).comp M).comp ρ).ker) := by
  refine ⟨?_, fun x => restricted_stabilizer ((reduceGL f).comp M) ρ x⟩
  intro w hw g x hx
  have he : ((reduceGL f).comp M) (g * w * g⁻¹) = 1 :=
    mul_right_cancel (hx.trans (one_mul x).symm)
  rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at he
  exact reduceGL_ne_one f (M w) (inverted w hw)
    (mul_left_cancel (he.trans (mul_one _).symm))

/-- Passing from the matrix group to the image makes the map surjective. -/
theorem choose_reduction_quotient {n : Type u} {R : Type*} {K : Type u}
    [Fintype n] [DecidableEq n] [CommRing R] [CommRing K] [Nontrivial K] [Finite K]
    (f : R →+* K) (M : G →* (Matrix n n R)ˣ)
    (inverted : ∀ w ∈ boundaryProducts k m T,
      ∃ i j, IsUnit (((M w : Matrix n n R) - 1) i j)) (ρ : P →* G) :
    ∃ q : FiniteImage G,
      (∀ w ∈ boundaryProducts k m T, ∀ g : G, ∀ x : q.carrier,
        q.map (g * w * g⁻¹) * x ≠ x) ∧
      (∀ x : q.carrier, {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker) := by
  letI : Finite (Matrix n n K)ˣ := finiteGL (n := n) (K := K)
  obtain ⟨q, hq⟩ := finiteImage_of_separates ((reduceGL f).comp M)
    (↑(boundaryProducts k m T) : Set G)
    (fun w hw _ => reduceGL_ne_one f (M w) (inverted w hw))
  refine ⟨q, ?_, fun x => restricted_stabilizer q.map ρ x⟩
  intro w hw g x hx
  exact hq w hw (boundaryProducts_ne_one k m T hw) g
    (mul_right_cancel (hx.trans (one_mul x).symm))

end Q478.Cover
