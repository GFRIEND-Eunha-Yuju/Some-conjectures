import Q472.FieldModel.Lists

/-!
Appending the leading coefficient 1 to a list of lower coefficients
parametrizes all monic integer polynomials. Casting the list to the
rationals preserves the polynomial used by the field model.
-/

namespace Q472.FieldModel.Monic

open Polynomial

private theorem top_coeff (p : List ℤ) :
    (Lists.poly (p ++ [1])).coeff p.length = 1 := by
  rw [Lists.coeff_poly]
  induction p with
  | nil => rfl
  | cons a p ih => simpa using ih

theorem degree (p : List ℤ) :
    (Lists.poly (p ++ [1])).natDegree = p.length := by
  apply le_antisymm
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [Lists.coeff_poly]
    have h : (p ++ [1]).length ≤ k := by simpa using hk
    simp only [List.getElem?_eq_none h, Option.getD_none]
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [top_coeff]; exact one_ne_zero)

theorem monic (p : List ℤ) : (Lists.poly (p ++ [1])).Monic := by
  change (Lists.poly (p ++ [1])).coeff (Lists.poly (p ++ [1])).natDegree = 1
  rw [degree, top_coeff]

private theorem exists_list_of_degree (n : ℕ) (p : Polynomial ℤ)
    (hd : p.natDegree = n) (hc : p.coeff n = 1) :
    ∃ l : List ℤ, Lists.poly (l ++ [1]) = p := by
  induction n generalizing p with
  | zero =>
    refine ⟨[], ?_⟩
    simpa [hc] using (Polynomial.eq_C_of_natDegree_eq_zero hd).symm
  | succ n ih =>
    have hd' : p.divX.natDegree = n := by
      simp [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hd]
    have hc' : p.divX.coeff n = 1 := by
      rw [Polynomial.coeff_divX]
      exact hc
    obtain ⟨l, hl⟩ := ih p.divX hd' hc'
    refine ⟨p.coeff 0 :: l, ?_⟩
    rw [List.cons_append, Lists.poly_cons, hl, add_comm, X_mul_divX_add]

theorem exists_list (p : Polynomial ℤ) (hp : p.Monic) :
    ∃ l : List ℤ, Lists.poly (l ++ [1]) = p :=
  exists_list_of_degree p.natDegree p rfl hp.leadingCoeff

theorem map_cast (l : List ℤ) :
    Lists.poly (l.map (fun i : ℤ => (i : ℚ))) = (Lists.poly l).map (Int.castRingHom ℚ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, Lists.poly_cons, ih, Lists.poly_cons,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X] <;> rfl

end Q472.FieldModel.Monic
