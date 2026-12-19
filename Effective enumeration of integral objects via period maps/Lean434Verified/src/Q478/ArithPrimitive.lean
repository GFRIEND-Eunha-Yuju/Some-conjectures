import Q478.ArithExtension

namespace Q478.Arith

open MvPolynomial

theorem numberField_primitive (K : Type) [Field K] [NumberField K] :
    ∃ α : K, Algebra.adjoin ℚ ({α} : Set K) = ⊤ := by
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  exact ⟨b.gen, b.adjoin_gen_eq_top⟩

theorem numberField_recipes (K : Type) [Field K] [NumberField K] :
    ∃ α : K, Algebra.adjoin ℚ ({α} : Set K) = ⊤ ∧
      ∀ {n : ℕ} (ps : List (MvPolynomial (Fin n) K)),
        ∃ codes : List (PolyCode (List (ℤ × ℕ))),
          ∀ {F : Type} [Field F] [Algebra K F] (x : Fin n → F),
            recipeEval (powerCodeEval (algebraMap K F α)) (unconditional codes) (List.ofFn x) =
              {ps.map (eval₂Hom (algebraMap K F) x)} := by
  obtain ⟨α, h⟩ := numberField_primitive K
  exact ⟨α, h, fun {_} ps => exists_extension_recipe α h ps⟩

end Q478.Arith
