import Mathlib

namespace Q478.Arith

open MvPolynomial

abbrev PolyCode (A : Type) := List (List ℕ × A)
abbrev ClauseCode (A : Type) := ℕ × List (PolyCode A) × List (PolyCode A) × List (PolyCode A)

variable {A : Type} {K : Type*} [CommSemiring K] {n : ℕ}

def codeEval (dec : A → K) (xs : List K) (p : PolyCode A) : K :=
  (p.map fun z => dec z.2 * (z.1.map (fun i => xs[i]?.getD 0)).prod).sum

def clauseEval (dec : A → K) (xs : List K) (c : ClauseCode A) : Set (List K) :=
  {zs | ∃ ys : List K, ys.length = c.1 ∧
    (∀ p ∈ c.2.1, codeEval dec (xs ++ ys) p = 0) ∧
    (∀ p ∈ c.2.2.1, codeEval dec (xs ++ ys) p ≠ 0) ∧
    zs = c.2.2.2.map (codeEval dec (xs ++ ys))}

def recipeEval (dec : A → K) (r : List (ClauseCode A)) (xs : List K) : Set (List K) :=
  {zs | ∃ c ∈ r, zs ∈ clauseEval dec xs c}

def unconditional (ps : List (PolyCode A)) : List (ClauseCode A) :=
  [(0, [], [], ps)]

theorem recipeEval_unconditional (dec : A → K) (ps : List (PolyCode A)) (xs : List K) :
    recipeEval dec (unconditional ps) xs = {ps.map (codeEval dec xs)} := by
  ext zs
  simp [recipeEval, unconditional, clauseEval]

theorem codeEval_mul_var (dec : A → K) (xs : List K) (p : PolyCode A) (i : ℕ) :
    codeEval dec xs (p.map fun z => (z.1 ++ [i], z.2)) =
      codeEval dec xs p * xs[i]?.getD 0 := by
  induction p with
  | nil => simp [codeEval]
  | cons z zs ih =>
    simp only [List.map_cons, codeEval, List.sum_cons, List.map_append, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, add_mul, mul_assoc] at ih ⊢
    rw [ih]

theorem exists_polynomial_code (dec : A → K) (hd : Function.Surjective dec)
    (p : MvPolynomial (Fin n) K) :
    ∃ code : PolyCode A, ∀ x : Fin n → K, codeEval dec (List.ofFn x) code = eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b, rfl⟩ := hd a
    exact ⟨[([], b)], fun x => by simp [codeEval]⟩
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    refine ⟨u ++ v, fun x => ?_⟩
    rw [map_add, ← hu x, ← hv x]
    simp [codeEval]
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    refine ⟨u.map (fun z => (z.1 ++ [i.val], z.2)), fun x => ?_⟩
    have hi : i.val < (List.ofFn x).length := by simpa using i.isLt
    rw [codeEval_mul_var, hu, map_mul, eval_X, List.getElem?_eq_getElem hi]
    simp

theorem exists_polynomial_recipe (dec : A → K) (hd : Function.Surjective dec)
    (ps : List (MvPolynomial (Fin n) K)) :
    ∃ codes : List (PolyCode A), ∀ x : Fin n → K,
      recipeEval dec (unconditional codes) (List.ofFn x) = {ps.map (eval x)} := by
  choose encode h using exists_polynomial_code (n := n) dec hd
  refine ⟨ps.map encode, fun x => ?_⟩
  rw [recipeEval_unconditional, List.map_map]
  have he : codeEval dec (List.ofFn x) ∘ encode = ⇑(eval x) := funext (fun p => h p x)
  rw [he]

theorem contact_one_unit (x : Fin n → K) (a : K) :
    IsUnit (eval (fun i => a * x i) (1 : MvPolynomial (Fin n) K)) := by
  rw [map_one]
  exact isUnit_one

end Q478.Arith
