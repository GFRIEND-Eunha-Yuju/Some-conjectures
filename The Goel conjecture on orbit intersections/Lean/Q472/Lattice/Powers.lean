import Q472.Lattice.Character
import Q472.Lattice.Fibres
import Q472.Lattice.NumberField
import Q472.Presentation.Lists

/-!
Simultaneous equations aᵢ^x = cᵢ bᵢ^y over a number field.
All bases and constants use one finite presentation. The input list of
indices may have repetitions. One infinite-order left base suffices.
-/

namespace Q472.Lattice.Powers

open Q472.Presentation.Lists

section Columns

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def positions (l : List G) (v : G) : Finset (Fin l.length) :=
  Finset.univ.filter fun i => l.get i = v

private theorem nonempty (l : List G) (v : G) (hv : v ∈ l) : (positions l v).Nonempty := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private def column (l : List G) (v : G) : Fin l.length → ℤ :=
  if hv : v ∈ l then Pi.single ((positions l v).min' (nonempty l v hv)) (1 : ℤ)
  else 0

private theorem eval_column (l : List G) (v : G) (hv : v ∈ l) :
    evaluate l (column l v) = v := by
  rw [column, dite_eq_left hv, evaluate_single]
  exact (Finset.mem_filter.mp (Finset.min'_mem (positions l v) (nonempty l v hv))).2

end Columns

variable {I K : Type*} [Field K] [DecidableEq K]

private def bases (indices : List I) (a b c : I → Kˣ) : List (Additive Kˣ) :=
  indices.flatMap fun i => [Additive.ofMul (a i), Additive.ofMul (b i), Additive.ofMul (c i)]

private def row (l : List (Additive Kˣ)) (a b c : Kˣ) : Row l.length :=
  ⟨column l (Additive.ofMul a), -column l (Additive.ofMul b), column l (Additive.ofMul c)⟩

private def rows (indices : List I) (a b c : I → Kˣ) :
    List (Row (bases indices a b c).length) :=
  indices.map fun i => row (bases indices a b c) (a i) (b i) (c i)

private theorem row_iff (indices : List I) (a b c : I → Kˣ) (i : I)
    (hi : i ∈ indices) (x y : ℤ) :
    evaluate (bases indices a b c)
      ((row (bases indices a b c) (a i) (b i) (c i)).eval x y) = 0 ↔
    a i ^ x = c i * b i ^ y := by
  have ha : Additive.ofMul (a i) ∈ bases indices a b c :=
    List.mem_flatMap.mpr ⟨i, hi, by simp⟩
  have hb : Additive.ofMul (b i) ∈ bases indices a b c :=
    List.mem_flatMap.mpr ⟨i, hi, by simp⟩
  have hc : Additive.ofMul (c i) ∈ bases indices a b c :=
    List.mem_flatMap.mpr ⟨i, hi, by simp⟩
  unfold Row.eval
  simp only [row, map_sub, map_add, map_zsmul, map_neg, eval_column _ _ ha,
    eval_column _ _ hb, eval_column _ _ hc]
  have hn : y • (-Additive.ofMul (b i)) = -(y • Additive.ofMul (b i)) :=
    inv_zpow (b i) y
  rw [hn, ← sub_eq_add_neg, sub_eq_zero, sub_eq_iff_eq_add]
  rfl

private theorem infinite_row (indices : List I) (a b c : I → Kˣ)
    (hall : ∀ i, i ∈ indices) (h : ∃ i, ∀ n : ℕ, 0 < n → a i ^ n ≠ 1) :
    ∃ w ∈ rows indices a b c, ∀ n : ℕ, 0 < n →
      n • evaluate (bases indices a b c) w.a ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  have ha : Additive.ofMul (a i) ∈ bases indices a b c :=
    List.mem_flatMap.mpr ⟨i, hall i, by simp⟩
  refine ⟨row (bases indices a b c) (a i) (b i) (c i),
    List.mem_map.mpr ⟨i, hall i, rfl⟩, ?_⟩
  intro n hn
  simp only [row, eval_column _ _ ha]
  exact hi n hn

variable [_root_.NumberField K]
variable (roots : ℕ → Kˣ → List Kˣ)
    (covers : ∀ n : ℕ, 2 ≤ n → ∀ x y : Kˣ, y ^ n = x → y ∈ roots n x)

def systems (indices : List I) (a b c : I → Kˣ) : List (List Constraint) :=
  Character.systems
    (free (evaluate (bases indices a b c)) (Fibres.tests roots covers)
      (NumberField.boundedDivision K)) (rows indices a b c)

theorem systems_nontrivial (indices : List I) (a b c : I → Kˣ)
    (hall : ∀ i, i ∈ indices) (h : ∃ i, ∀ n : ℕ, 0 < n → a i ^ n ≠ 1) :
    ∀ cs ∈ systems roots covers indices a b c,
      ∃ w ∈ cs, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0) := by
  unfold systems
  exact Character.systems_nontrivial _ _ (infinite_row indices a b c hall h)

theorem systems_iff (indices : List I) (a b c : I → Kˣ)
    (hall : ∀ i, i ∈ indices) (h : ∃ i, ∀ n : ℕ, 0 < n → a i ^ n ≠ 1) (x y : ℤ) :
    (∃ cs ∈ systems roots covers indices a b c, ∀ w ∈ cs, w.Holds x y) ↔
      ∀ i, a i ^ x = c i * b i ^ y := by
  unfold systems
  rw [Character.systems_iff _ _ (infinite_row indices a b c hall h)]
  constructor
  · intro hs i
    exact (row_iff indices a b c i (hall i) x y).mp
      (hs _ (List.mem_map.mpr ⟨i, hall i, rfl⟩))
  · intro hs w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact (row_iff indices a b c i hi x y).mpr (hs i)

end Q472.Lattice.Powers
