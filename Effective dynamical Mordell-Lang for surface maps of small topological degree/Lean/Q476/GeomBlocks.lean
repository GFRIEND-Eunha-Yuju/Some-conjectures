import Mathlib
import Q476.GeomStars
import Q476.GeomCells

/-!
# Q476. Multidegrees in cells of standard monomials

Truncation fixes a lower bound in each block. Above these bounds the
remaining exponents form three independent weak compositions. A block
with no free coordinate forces equality at its lower bound.
-/

namespace Q476.GeomBlocks

open GeomCells GeomStars
open scoped Classical

variable {σ : Type*} {M : ℕ}

abbrev FreeBlock (block : σ → Fin 3) (c : σ → Fin (M + 1)) (j : Fin 3) :=
  {i : Free c // block i.val = j}

variable [Fintype σ]

def degree (block : σ → Fin 3) (x : σ → ℕ) (j : Fin 3) : ℕ :=
  ∑ i : {i : σ // block i = j}, x i.val

abbrev Fiber (block : σ → Fin 3) (c : σ → Fin (M + 1)) (n : Fin 3 → ℕ) :=
  {x : Free c → ℕ // ∀ j, degree block (expand c x) j = n j}

theorem sum_card_freeBlock (block : σ → Fin 3) (c : σ → Fin (M + 1)) :
    (∑ j, Fintype.card (FreeBlock block c j)) = Fintype.card (Free c) := by
  let e : (Σ j, FreeBlock block c j) ≃ Free c :=
    { toFun := fun z => z.2.val
      invFun := fun i => ⟨block i.val, i, rfl⟩
      left_inv := by
        rintro ⟨j, i, h⟩
        subst j
        rfl
      right_inv := fun _ => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_sigma] at he
  exact he

section Cell

variable (block : σ → Fin 3) (c : σ → Fin (M + 1)) (n : Fin 3 → ℕ)

theorem degree_expand (x : Free c → ℕ) (j : Fin 3) :
    degree block (expand c x) j =
      degree block (base c) j + ∑ i : FreeBlock block c j, x i.val :=
  sum_expand block c x j

theorem fiber_empty_of_lt (j : Fin 3) (hn : n j < degree block (base c) j) :
    IsEmpty (Fiber block c n) := by
  refine ⟨fun x => ?_⟩
  have hx := x.property j
  rw [degree_expand] at hx
  exact hn.not_ge ((Nat.le_add_right _ _).trans_eq hx)

theorem fiber_empty_of_no_free (j : Fin 3)
    (hfree : Fintype.card (FreeBlock block c j) = 0)
    (hn : degree block (base c) j < n j) :
    IsEmpty (Fiber block c n) := by
  letI : IsEmpty (FreeBlock block c j) := Fintype.card_eq_zero_iff.mp hfree
  refine ⟨fun x => ?_⟩
  have hx := x.property j
  have hzero : (∑ i : FreeBlock block c j, x.val i.val) = 0 :=
    Finset.sum_eq_zero fun i _ => isEmptyElim i
  rw [degree_expand, hzero, add_zero] at hx
  exact hn.ne hx

abbrev BlockFiber (j : Fin 3) :=
  {y : FreeBlock block c j → ℕ // ∑ i, y i = n j - degree block (base c) j}

private def glue (y : ∀ j, BlockFiber block c n j) (i : Free c) : ℕ :=
  (y (block i.val)).val ⟨i, rfl⟩

private theorem glue_restrict (y : ∀ j, BlockFiber block c n j) (j : Fin 3) :
    (fun i : FreeBlock block c j => glue block c n y i.val) = (y j).val := by
  funext i
  rcases i with ⟨i, hi⟩
  subst j
  rfl

/-- The subtraction in each target is exact by the lower bounds. -/
def fiberEquiv (hn : ∀ j, degree block (base c) j ≤ n j) :
    Fiber block c n ≃ (∀ j, BlockFiber block c n j) where
  toFun x j := ⟨fun i => x.val i.val, by
    have hx := x.property j
    rw [degree_expand] at hx
    exact Nat.add_left_cancel (hx.trans (Nat.add_sub_of_le (hn j)).symm)⟩
  invFun y := ⟨glue block c n y, by
    intro j
    rw [degree_expand]
    have hy := (y j).property
    rw [← glue_restrict block c n y j] at hy
    rw [hy, Nat.add_sub_of_le (hn j)]⟩
  left_inv _ := rfl
  right_inv y := by
    funext j
    exact Subtype.ext (glue_restrict block c n y j)

theorem fiber_finite : Finite (Fiber block c n) := by
  by_cases hn : ∀ j, degree block (base c) j ≤ n j
  · letI : ∀ j, Finite (BlockFiber block c n j) :=
      fun j => stars_finite (FreeBlock block c j) (n j - degree block (base c) j)
    exact Finite.of_injective _ (fiberEquiv block c n hn).injective
  · push Not at hn
    obtain ⟨j, hj⟩ := hn
    letI := fiber_empty_of_lt block c n j hj
    infer_instance

theorem fiber_card_prod (hn : ∀ j, degree block (base c) j ≤ n j) :
    Nat.card (Fiber block c n) = ∏ j, Nat.card (BlockFiber block c n j) :=
  (Nat.card_congr (fiberEquiv block c n hn)).trans Nat.card_pi

theorem fiber_card (hn : ∀ j, degree block (base c) j ≤ n j)
    (hfree : ∀ j, 0 < Fintype.card (FreeBlock block c j)) :
    Nat.card (Fiber block c n) =
      ∏ j, Nat.choose (n j - degree block (base c) j + Fintype.card (FreeBlock block c j) - 1)
        (Fintype.card (FreeBlock block c j) - 1) := by
  rw [fiber_card_prod block c n hn]
  exact Finset.prod_congr rfl fun j _ =>
    stars_card (FreeBlock block c j) (n j - degree block (base c) j) (hfree j)

end Cell

/-- Restrict the disjoint partition by truncation to one multidegree. -/
noncomputable def standardFiberEquiv (block : σ → Fin 3) (A : Finset (σ → ℕ)) (M : ℕ)
    (h : ∀ a ∈ A, ∀ i, a i ≤ M) (n : Fin 3 → ℕ) :
    {x : σ → ℕ // Standard A x ∧ ∀ j, degree block x j = n j} ≃
      (Σ c : Cell A M, Fiber block c.val n) := by
  let separate : {x : σ → ℕ // Standard A x ∧ ∀ j, degree block x j = n j} ≃
      {x : {x : σ → ℕ // Standard A x} // ∀ j, degree block x.val j = n j} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let restrictCells :
      {z : (Σ c : Cell A M, Free c.val → ℕ) //
        ∀ j, degree block (expand z.1.val z.2) j = n j} ≃
      {x : {x : σ → ℕ // Standard A x} // ∀ j, degree block x.val j = n j} :=
    (standardEquiv A M h).symm.subtypeEquiv (fun _ => Iff.rfl)
  let distribute :
      {z : (Σ c : Cell A M, Free c.val → ℕ) //
        ∀ j, degree block (expand z.1.val z.2) j = n j} ≃
      (Σ c : Cell A M, Fiber block c.val n) :=
    { toFun := fun z => ⟨z.val.1, z.val.2, z.property⟩
      invFun := fun z => ⟨⟨z.1, z.2.val⟩, z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (separate.trans restrictCells.symm).trans distribute

theorem standard_card (block : σ → Fin 3) (A : Finset (σ → ℕ)) (M : ℕ)
    (h : ∀ a ∈ A, ∀ i, a i ≤ M) (n : Fin 3 → ℕ) :
    Nat.card {x : σ → ℕ // Standard A x ∧ ∀ j, degree block x j = n j} =
      ∑ c : Cell A M, Nat.card (Fiber block c.val n) := by
  letI : ∀ c : Cell A M, Finite (Fiber block c.val n) :=
    fun c => fiber_finite block c.val n
  exact (Nat.card_congr (standardFiberEquiv block A M h n)).trans Nat.card_sigma

end Q476.GeomBlocks

