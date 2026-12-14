import Mathlib

/-!
The split representation in Lemma 3. A row or column records a simple
component, a copy of its standard module, and a coordinate in that copy.
The component and coordinate types need not be finite.
-/

namespace Q473.Rank

variable {B : Type*} {I : B → Type*} {K : Type*} [Field K]

/-- The direct sum over components of the same matrix on each of its copies. -/
noncomputable def repeatedBlocks (C : B → Type*) (A : ∀ b, I b → I b → K) :
    (Σ b, C b × I b) → (Σ b, C b × I b) → K := by
  classical
  exact fun x y =>
    if h : x.1 = y.1 then
      if cast (congrArg C h) x.2.1 = y.2.1 then
        A y.1 (cast (congrArg I h) x.2.2) y.2.2
      else 0
    else 0

variable {C : B → Type*} {A : ∀ b, I b → I b → K}

/-- Two distinct copies give a minor equal to the square of a chosen entry. -/
theorem repeatedBlocks_minor (b : B) (u v : C b) (huv : u ≠ v) (i j : I b) :
    repeatedBlocks C A ⟨b, u, i⟩ ⟨b, u, j⟩ * repeatedBlocks C A ⟨b, v, i⟩ ⟨b, v, j⟩ -
    repeatedBlocks C A ⟨b, u, i⟩ ⟨b, v, j⟩ * repeatedBlocks C A ⟨b, v, i⟩ ⟨b, u, j⟩ =
      A b i j ^ 2 := by
  simp [repeatedBlocks, huv, huv.symm, pow_two]

/-- A nonzero entry must come from a component with at least one copy. -/
theorem repeatedBlocks_support (hne : repeatedBlocks C A ≠ 0) :
    ∃ b, Nonempty (C b) ∧ ∃ i j, A b i j ≠ 0 := by
  classical
  by_contra h
  apply hne
  funext x y
  have hz : ∀ i j, A y.1 i j = 0 := by
    intro i j
    by_contra hij
    exact h ⟨y.1, ⟨y.2.1⟩, i, j, hij⟩
  change repeatedBlocks C A x y = 0
  unfold repeatedBlocks
  split
  · split
    · exact hz _ _
    · rfl
  · rfl

/-- This is the nonzero minor obstruction, in entrywise form. -/
theorem repeatedBlocks_exists_minor [∀ b, Nontrivial (C b)]
    (hne : repeatedBlocks C A ≠ 0) :
    ∃ x y z w,
      repeatedBlocks C A x z * repeatedBlocks C A y w ≠
      repeatedBlocks C A x w * repeatedBlocks C A y z := by
  obtain ⟨b, _, i, j, hij⟩ := repeatedBlocks_support hne
  obtain ⟨u, v, huv⟩ := exists_pair_ne (C b)
  refine ⟨⟨b, u, i⟩, ⟨b, v, i⟩, ⟨b, u, j⟩, ⟨b, v, j⟩, ?_⟩
  apply sub_ne_zero.mp
  rw [repeatedBlocks_minor (A := A) b u v huv i j]
  exact pow_ne_zero 2 hij

/-- Vanishing of all minors forces a nonzero block of multiplicity one.
Empty copy types and zero components are allowed. -/
theorem repeatedBlocks_single_copy (hne : repeatedBlocks C A ≠ 0)
    (hmin : ∀ x y z w,
      repeatedBlocks C A x z * repeatedBlocks C A y w =
      repeatedBlocks C A x w * repeatedBlocks C A y z) :
    ∃ b, Nonempty (C b) ∧ Subsingleton (C b) ∧ ∃ i j, A b i j ≠ 0 := by
  obtain ⟨b, hc, i, j, hij⟩ := repeatedBlocks_support hne
  refine ⟨b, hc, ⟨?_⟩, i, j, hij⟩
  intro u v
  by_contra huv
  apply pow_ne_zero 2 hij
  rw [← repeatedBlocks_minor (A := A) b u v huv i j]
  exact sub_eq_zero.mpr (hmin _ _ _ _)

/-- In the split regular representation the copy count is the product of
the module dimension and the degree of the division algebra over its center. -/
theorem repeatedBlocks_product_one (t s : B → ℕ)
    (hne : repeatedBlocks (fun b => Fin (t b * s b)) A ≠ 0)
    (hmin : ∀ x y z w,
      repeatedBlocks (fun b => Fin (t b * s b)) A x z *
        repeatedBlocks (fun b => Fin (t b * s b)) A y w =
      repeatedBlocks (fun b => Fin (t b * s b)) A x w *
        repeatedBlocks (fun b => Fin (t b * s b)) A y z) :
    ∃ b, t b = 1 ∧ s b = 1 ∧ ∃ i j, A b i j ≠ 0 := by
  obtain ⟨b, ⟨u⟩, hsingle, hij⟩ := repeatedBlocks_single_copy hne hmin
  have hpos : 0 < t b * s b := Nat.zero_lt_of_lt u.isLt
  have heq : t b * s b = 1 := by
    by_contra h
    have hlarge : 1 < t b * s b := by omega
    have h01 : (0 : ℕ) = 1 :=
      congrArg Fin.val (@Subsingleton.elim _ hsingle ⟨0, hpos⟩ ⟨1, hlarge⟩)
    exact Nat.zero_ne_one h01
  exact ⟨b, Nat.eq_one_of_mul_eq_one_right heq, Nat.eq_one_of_mul_eq_one_left heq, hij⟩

end Q473.Rank
