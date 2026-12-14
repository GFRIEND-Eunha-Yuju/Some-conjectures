import Mathlib

/-!
The arithmetic estimates use a finite list of field elements. Explicit
index lists suffice to construct it, including when either side is empty.
Repeated entries need no equality test.
-/

namespace Q472.Arithmetic.Inputs

variable {K I J : Type*} [Field K]

def values (us : List I) (vs : List J) (d : ℕ) (a : I → Kˣ) (b : J → Kˣ)
    (p q : I → J → ℕ → K) (r : I ⊕ J → ℕ → K) : List K :=
  us.map (fun i => (a i : K)) ++
  vs.map (fun j => (b j : K)) ++
  us.flatMap (fun i => us.map (fun k => ((a i / a k : Kˣ) : K))) ++
  vs.flatMap (fun j => vs.map (fun k => ((b j / b k : Kˣ) : K))) ++
  us.flatMap (fun i => vs.flatMap (fun j => (List.range (d + 1)).map (p i j))) ++
  us.flatMap (fun i => vs.flatMap (fun j => (List.range (d + 1)).map (q i j))) ++
  (us.map (Sum.inl : I → I ⊕ J) ++ vs.map (Sum.inr : J → I ⊕ J)).flatMap
    (fun z => (List.range (d + 1)).map (r z))

structure Covers (xs : List K) (d : ℕ) (a : I → Kˣ) (b : J → Kˣ)
    (p q : I → J → ℕ → K) (r : I ⊕ J → ℕ → K) : Prop where
  left : ∀ i, (a i : K) ∈ xs
  right : ∀ j, (b j : K) ∈ xs
  leftRatio : ∀ i k, ((a i / a k : Kˣ) : K) ∈ xs
  rightRatio : ∀ j k, ((b j / b k : Kˣ) : K) ∈ xs
  first : ∀ i j k, k ≤ d → p i j k ∈ xs
  second : ∀ i j k, k ≤ d → q i j k ∈ xs
  encoded : ∀ z k, k ≤ d → r z k ∈ xs

theorem covers (us : List I) (vs : List J) (d : ℕ) (a : I → Kˣ) (b : J → Kˣ)
    (p q : I → J → ℕ → K) (r : I ⊕ J → ℕ → K)
    (hu : ∀ i, i ∈ us) (hv : ∀ j, j ∈ vs) :
    Covers (values us vs d a b p q r) d a b p q r := by
  have hcoeff (f : ℕ → K) (k : ℕ) (hk : k ≤ d) :
      f k ∈ (List.range (d + 1)).map f :=
    List.mem_map.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
  have hpair (f : I → J → ℕ → K) (i : I) (j : J) (k : ℕ) (hk : k ≤ d) :
      f i j k ∈ us.flatMap (fun u =>
        vs.flatMap (fun v => (List.range (d + 1)).map (f u v))) :=
    List.mem_flatMap.mpr ⟨i, hu i,
      List.mem_flatMap.mpr ⟨j, hv j, hcoeff (f i j) k hk⟩⟩
  constructor <;> simp only [values, List.mem_append, or_assoc]
  · intro i
    exact Or.inl (List.mem_map.mpr ⟨i, hu i, rfl⟩)
  · intro j
    exact Or.inr (Or.inl (List.mem_map.mpr ⟨j, hv j, rfl⟩))
  · intro i k
    refine Or.inr (Or.inr (Or.inl ?_))
    exact List.mem_flatMap.mpr ⟨i, hu i, List.mem_map.mpr ⟨k, hu k, rfl⟩⟩
  · intro j k
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    exact List.mem_flatMap.mpr ⟨j, hv j, List.mem_map.mpr ⟨k, hv k, rfl⟩⟩
  · intro i j k hk
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair p i j k hk)))))
  · intro i j k hk
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hpair q i j k hk))))))
  · intro z k hk
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))
    refine List.mem_flatMap.mpr ⟨z, ?_, hcoeff (r z) k hk⟩
    cases z with
    | inl i => exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, hu i, rfl⟩))
    | inr j => exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨j, hv j, rfl⟩))

end Q472.Arithmetic.Inputs
