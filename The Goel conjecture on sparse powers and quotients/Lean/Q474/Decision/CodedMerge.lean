import Q474.Decision.WordCoordinates
import Q474.Decision.WordBasis
import Q474.Decision.SeriesPeriod
import Q474.Arithmetic.RecurrenceProgression

namespace Q474.Decision.FieldCode

open Q474.Arithmetic
variable {K : Type*} [Field K] {k n : ℕ}

def basisCharacter (y : Fin k → Kˣ) : Multiplicative (Fin k → ℤ) →* Kˣ where
  toFun u := groupWord y u.toAdd
  map_one' := by change groupWord y 0 = 1; simp [groupWord]
  map_mul' := by
    intro u v
    change groupWord y (u.toAdd + v.toAdd) = _
    simp only [groupWord, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem basisCharacter_injective {x : Fin n → Kˣ} {y : Fin k → Kˣ} {B : ℕ}
    (h : WordBasis x y B) : Function.Injective (basisCharacter y) := by
  intro u v he
  change groupWord y u.toAdd = groupWord y v.toAdd at he
  have hz : u.toAdd - v.toAdd = 0 :=
    h.1 _ ((groupWord_sub _ _ _).trans (div_eq_one.mpr he))
  exact Multiplicative.toAdd.injective (sub_eq_zero.mp hz)

def rowWeight (k B : ℕ) (row : List ℕ) : Multiplicative (Fin k → ℤ) :=
  Multiplicative.ofAdd fun i => (row.getD i.val 0 : ℤ) - B

theorem eval_rowWeight (y : Fin k → Kˣ) (B : ℕ) (row : List ℕ) (z : K)
    (h : RowRepresents y B row z) :
    (basisCharacter y (rowWeight k B row) : K) = z := by
  obtain ⟨j, rfl, _, he⟩ := h
  have hj : (fun i : Fin k => ((List.ofFn j).getD i.val 0 : ℤ) - B) = decodedRow B j := by
    funext i
    have hji : (List.ofFn j).getD i.val 0 = j i := by
      simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hji]
    rfl
  unfold rowWeight
  rw [hj]
  exact he

def termUnit (terms : List (List K × K)) (hne : ∀ t ∈ terms, t.2 ≠ 0) (i : Fin terms.length) :
    Kˣ := Units.mk0 (terms.get i).2 (hne _ (terms.get_mem i))

noncomputable def codedMerge (k w r B : ℕ) (rows : List (List ℕ))
    (terms : List (List K × K)) (hne : ∀ t ∈ terms, t.2 ≠ 0) :
    MonoidAlgebra (Polynomial K) (Multiplicative (Fin k → ℤ)) :=
  mergedClass Finset.univ (fun i => listPolynomial (terms.get i).1) (termUnit terms hne)
    (fun i => rowWeight k B (rows.getD i.val [])) w r

theorem eval_codedMerge [NumberField K] (y : Fin k → Kˣ) (w r B m : ℕ)
    (rows : List (List ℕ)) (terms : List (List K × K)) (hne : ∀ t ∈ terms, t.2 ≠ 0)
    (h : List.Forall₂ (RowRepresents y B) rows (terms.map fun t => t.2 ^ w)) :
    recurrenceEval ((Units.coeHom K).comp (basisCharacter y)) m
      (codedMerge k w r B rows terms hne) = seriesValue terms (w * m + r) := by
  have hc (i : Fin terms.length) (_ : i ∈ Finset.univ) :
      ((Units.coeHom K).comp (basisCharacter y)) (rowWeight k B (rows.getD i.val [])) =
        (termUnit terms hne i : K) ^ w := by
    obtain ⟨hl, hh⟩ := List.forall₂_iff_get.mp h
    have hrow : i.val < rows.length := by rw [hl, List.length_map]; exact i.isLt
    have hm : i.val < (terms.map fun t => t.2 ^ w).length := by rw [List.length_map]; exact i.isLt
    apply eval_rowWeight
    simpa [List.getD_eq_getElem?_getD, hrow, termUnit] using hh i.val hrow hm
  rw [codedMerge, eval_mergedClass _ _ _ _ _ _ _ hc, seriesValue_expSum]
  simp only [polynomialSequence, expSum, termUnit, listPolynomial_eval] <;> rfl

end Q474.Decision.FieldCode
