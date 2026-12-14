import Q474.Arithmetic.PowerPolynomial
import Q474.Counter.GaloisSquarefree

namespace Q474.Arithmetic

open Q474.Decision Q474.Decision.FieldCode Q474.Counter Polynomial

variable {K : Type} [Field K]

theorem weight_closure_top {n k B : ℕ} {x : Fin n → Kˣ} {y : Fin k → Kˣ}
    (h : WordBasis x y B) (g : Fin n → Multiplicative (Fin k → ℤ))
    (hg : ∀ i, basisCharacter y (g i) = x i) :
    Subgroup.closure (Set.range g) = ⊤ := by
  choose v _ hv using h.2.1
  have he (j : Fin k) : basisCharacter y (groupWord g (v j)) = y j := by
    rw [groupWord, map_prod]
    simp only [map_zpow, hg]
    exact hv j
  apply top_unique
  intro t _
  have ht : (∏ j, groupWord g (v j) ^ t.toAdd j) = t := by
    apply basisCharacter_injective h
    rw [map_prod]
    simp only [map_zpow, he]
    rfl
  rw [← ht]
  apply Subgroup.prod_mem
  intro j _
  apply Subgroup.zpow_mem
  unfold groupWord
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.zpow_mem
  apply Subgroup.subset_closure
  exact ⟨i, rfl⟩

theorem variable_powerPolynomial [NumberField K] [Normal ℚ K]
    {terms : List (List K × K)} (hne : ∀ t ∈ terms, t.2 ≠ 0)
    {f : ℚ[X]} (hf : Irreducible f)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (termUnit terms hne i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (termUnit terms hne i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (termUnit terms hne i / termUnit terms hne j))
    (hcard : 1 < terms.length)
    (hc : ∀ i : Fin terms.length, Q474.Decision.horner 0 (terms.get i).1 ≠ 0)
    {w k B : ℕ} (hw : 0 < w) {y : Fin k → Kˣ} {rows : List (List ℕ)}
    (hbas : WordBasis (fun i => termUnit terms hne i ^ w) y B)
    (hrows : List.Forall₂ (RowRepresents y B) rows (terms.map fun t => t.2 ^ w))
    (r : ℕ) :
    Squarefree (powerPolynomial k r B rows terms) ∧
      1 < (powerPolynomial k r B rows terms).coeff.support.card := by
  let g := fun i : Fin terms.length => rowWeight k B (rows.getD i.val [])
  let c := fun i : Fin terms.length =>
    Q474.Decision.horner 0 (terms.get i).1 * (terms.get i).2 ^ r
  have hg (i : Fin terms.length) : basisCharacter y (g i) = termUnit terms hne i ^ w := by
    obtain ⟨hl, hh⟩ := List.forall₂_iff_get.mp hrows
    have hrow : i.val < rows.length := by rw [hl, List.length_map]; exact i.isLt
    have hm : i.val < (terms.map fun t => t.2 ^ w).length := by rw [List.length_map]; exact i.isLt
    apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    unfold g
    apply eval_rowWeight
    simpa [List.getD_eq_getElem?_getD, hrow, termUnit] using hh i.val hrow hm
  have hcoeff (i) : c i ≠ 0 := mul_ne_zero (hc i) (pow_ne_zero _ (hne _ (terms.get_mem i)))
  let coord : Fin k → Additive (Multiplicative (Fin k → ℤ)) →+ ℤ := fun j =>
    { toFun := fun z => z.toMul.toAdd j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y := by
    intro x z h
    by_contra! hn
    exact h (Additive.toMul.injective (Multiplicative.toAdd.injective (funext hn)))
  have hn : 1 < Fintype.card (Fin terms.length) := by simpa using hcard
  constructor
  · exact rootForm_squarefree hf (termUnit terms hne) hb hall hnt hw (basisCharacter y)
      (basisCharacter_injective hbas) g hg (weight_closure_top hbas g hg) coord sep hn hcoeff
  · have hi := rootFamily_index_injective (termUnit terms hne) hnt hw (basisCharacter y) g hg
    exact hn.trans_eq (rootForm_card hi hcoeff).symm

end Q474.Arithmetic

