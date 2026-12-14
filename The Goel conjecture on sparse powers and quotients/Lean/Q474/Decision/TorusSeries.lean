import Q474.Decision.WordCoordinates
import Q474.TorusNonzero

namespace Q474.Decision.FieldCode

open Q474.Geometry AddMonoidAlgebra
noncomputable section

variable {K : Type} [Field K] [NumberField K] {k : ℕ}

def liftedRow (k B : ℕ) (row : List ℕ) : Option (Fin k) → ℤ
  | none => 0
  | some i => (row.getD i.val 0 : ℤ) - B

def orbitOfBasis (y : Fin k → Kˣ) (m : ℕ) :=
  orbitTuple (fun i => (y i : K)) (fun i => (y i).ne_zero) m

theorem eval_liftedRow (y : Fin k → Kˣ) (m B : ℕ) (row : List ℕ)
    (z c : K) (h : RowRepresents y B row z) :
    torusEvaluation (orbitOfBasis y m) (single (liftedRow k B row) c) = c * z ^ m := by
  obtain ⟨j, rfl, _, rfl⟩ := h
  rw [torusEvaluation_single, Fintype.prod_option]
  simp only [liftedRow, zpow_zero, one_mul, groupWord, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro i _
  have hj : (List.ofFn j).getD i.val 0 = j i := by
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hj]
  change ((y i : K) ^ m) ^ (j i - (B : ℤ)) = ((y i : K) ^ (j i - (B : ℤ))) ^ m
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

def classTerm (k w r B : ℕ) (row : List ℕ) (t : List K × K) :
    AddMonoidAlgebra K (Option (Fin k) → ℤ) :=
  Q474.Decision.horner ((w : AddMonoidAlgebra K (Option (Fin k) → ℤ)) *
    single (Pi.basisFun ℤ (Option (Fin k)) none) 1 +
    (r : AddMonoidAlgebra K (Option (Fin k) → ℤ)))
    (t.1.map singleZeroRingHom) * single (liftedRow k B row) (t.2 ^ r)

theorem eval_classTerm (y : Fin k → Kˣ) (w r B m : ℕ) (hm : 0 < m)
    (row : List ℕ) (t : List K × K) (h : RowRepresents y B row (t.2 ^ w)) :
    torusEvaluation (orbitOfBasis y m) (classTerm k w r B row t) =
      Q474.Decision.horner ((w * m + r : ℕ) : K) t.1 * t.2 ^ (w * m + r) := by
  have ht : (orbitOfBasis y m none : K) = (m : K) := by
    simp [orbitOfBasis, orbitTuple, hm]
  have hc : (torusEvaluation (orbitOfBasis y m)) ∘
      (singleZeroRingHom (M := Option (Fin k) → ℤ) (R := K) : K →
        AddMonoidAlgebra K (Option (Fin k) → ℤ)) = id := by
    funext c
    change torusEvaluation _ (single 0 c) = c
    simp [torusEvaluation_single]
  rw [classTerm, map_mul, eval_liftedRow y m B row _ _ h, ← Q474.Decision.horner_map,
    List.map_map, hc, List.map_id, map_add, map_mul, map_natCast, map_natCast,
    torusEvaluation_basis, ht, Nat.cast_add, Nat.cast_mul, pow_add, pow_mul, mul_comm (t.2 ^ r)]

def classLaurent (k w r B : ℕ) (rows : List (List ℕ)) (terms : List (List K × K)) :
    AddMonoidAlgebra K (Option (Fin k) → ℤ) :=
  ((rows.zip terms).map fun z => classTerm k w r B z.1 z.2).sum

theorem eval_classLaurent (y : Fin k → Kˣ) (w r B m : ℕ) (hm : 0 < m)
    (rows : List (List ℕ)) (terms : List (List K × K))
    (h : List.Forall₂ (RowRepresents y B) rows (terms.map fun t => t.2 ^ w)) :
    torusEvaluation (orbitOfBasis y m) (classLaurent k w r B rows terms) =
      seriesValue terms (w * m + r) := by
  induction terms generalizing rows with
  | nil =>
    have he : rows = [] := List.forall₂_nil_right_iff.mp h
    simp [classLaurent, he, seriesValue]
  | cons t ts ih =>
    rw [List.map_cons] at h
    obtain ⟨row, rs, hr, hrest, rfl⟩ := List.forall₂_cons_right_iff.mp h
    simp only [classLaurent, seriesValue, List.zip_cons_cons, List.map_cons, List.sum_cons,
      map_add, eval_classTerm y w r B m hm row t hr]
    exact congrArg (_ + ·) (ih rs hrest)

end
end Q474.Decision.FieldCode
