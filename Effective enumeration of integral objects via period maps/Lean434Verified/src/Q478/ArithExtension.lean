import Q478.ArithCode
import Q478.ArithCoeff

namespace Q478.Arith

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

theorem powerCode_map {F : Type} [Field F] (f : K →+* F) (α : K) (q : List (ℤ × ℕ)) :
    powerCodeEval (f α) q = f (powerCodeEval α q) := by
  induction q with
  | nil => simp [powerCodeEval]
  | cons a l ih =>
    simp only [powerCodeEval, List.foldr_cons] at ih ⊢
    rw [ih, map_add, map_div₀, map_intCast, map_natCast, map_mul]

variable [CharZero K]

theorem exists_extension_code (α : K) (h : Algebra.adjoin ℚ ({α} : Set K) = ⊤)
    (p : MvPolynomial (Fin n) K) :
    ∃ code : PolyCode (List (ℤ × ℕ)), ∀ {F : Type} [Field F] [Algebra K F] (x : Fin n → F),
      codeEval (powerCodeEval (algebraMap K F α)) (List.ofFn x) code =
        eval₂Hom (algebraMap K F) x p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b, rfl⟩ := powerCode_surjective α h a
    refine ⟨[([], b)], ?_⟩
    intro F _ _ x
    simp [codeEval, powerCode_map]
  | add p q hp hq =>
    obtain ⟨u, hu⟩ := hp
    obtain ⟨v, hv⟩ := hq
    refine ⟨u ++ v, ?_⟩
    intro F _ _ x
    rw [map_add, ← hu x, ← hv x]
    simp [codeEval]
  | mul_X p i hp =>
    obtain ⟨u, hu⟩ := hp
    refine ⟨u.map (fun z => (z.1 ++ [i.val], z.2)), ?_⟩
    intro F _ _ x
    have hi : i.val < (List.ofFn x).length := by simpa using i.isLt
    rw [codeEval_mul_var, hu x, map_mul, List.getElem?_eq_getElem hi]
    simp

theorem exists_extension_recipe (α : K) (h : Algebra.adjoin ℚ ({α} : Set K) = ⊤)
    (ps : List (MvPolynomial (Fin n) K)) :
    ∃ codes : List (PolyCode (List (ℤ × ℕ))),
      ∀ {F : Type} [Field F] [Algebra K F] (x : Fin n → F),
        recipeEval (powerCodeEval (algebraMap K F α)) (unconditional codes) (List.ofFn x) =
          {ps.map (eval₂Hom (algebraMap K F) x)} := by
  choose encode he using exists_extension_code (n := n) α h
  refine ⟨ps.map encode, ?_⟩
  intro F _ _ x
  rw [recipeEval_unconditional, List.map_map]
  have hh : codeEval (powerCodeEval (algebraMap K F α)) (List.ofFn x) ∘ encode =
      ⇑(eval₂Hom (algebraMap K F) x) := funext (fun p => he p x)
  rw [hh]

end Q478.Arith
