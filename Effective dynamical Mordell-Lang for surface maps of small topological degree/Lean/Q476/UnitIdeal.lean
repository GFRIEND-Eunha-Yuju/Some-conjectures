import Q476.IdentityGrid

/-! A search for points in parallel with polynomial identities for the unit ideal. -/
namespace Q476.Algo
open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}
namespace UnitIdeal

abbrev Code (n : ℕ) (K : Type*) := List (K × List (Fin n))

def term (a : K) : List (Fin n) → PolyExpr (Fin n) K
  | [] => .const a
  | i :: l => .mul (term a l) (.var i)

def expression : Code n K → PolyExpr (Fin n) K
  | [] => .const 0
  | (a, l) :: ps => .add (term a l) (expression ps)

theorem expr_append (p q : Code n K) :
    (expression (p ++ q)).toMv = (expression p).toMv + (expression q).toMv := by
  induction p with
  | nil => simp [expression, PolyExpr.toMv]
  | cons t l ih =>
    obtain ⟨a, w⟩ := t
    simp only [List.cons_append, expression, PolyExpr.toMv, ih, add_assoc]

theorem expr_mul (p : Code n K) (i : Fin n) :
    (expression (p.map (fun t => (t.1, i :: t.2)))).toMv = (expression p).toMv * X i := by
  induction p with
  | nil => simp [expression, PolyExpr.toMv]
  | cons t l ih =>
    obtain ⟨a,w⟩ := t
    simp only [List.map_cons, expression, term, PolyExpr.toMv, ih, add_mul]

theorem onto (p : MvPolynomial (Fin n) K) :
    ∃ l : Code n K, (expression l).toMv = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨[(a, [])], by simp [expression, term, PolyExpr.toMv]⟩
  | add p q hp hq =>
    obtain ⟨l,rfl⟩ := hp
    obtain ⟨r,rfl⟩ := hq
    exact ⟨l ++ r, expr_append l r⟩
  | mul_X p i hp =>
    obtain ⟨l,rfl⟩ := hp
    exact ⟨_, expr_mul l i⟩

def sumExpr : List (PolyExpr (Fin n) K) → PolyExpr (Fin n) K
  | [] => .const 0
  | p :: ps => .add p (sumExpr ps)

theorem sumExpr_toMv (l : List (PolyExpr (Fin n) K)) :
    (sumExpr l).toMv = (l.map PolyExpr.toMv).sum := by
  induction l <;> simp [sumExpr, PolyExpr.toMv, *]

variable (F : List (PolyExpr (Fin n) K))

def combination (a : List (Code n K)) : PolyExpr (Fin n) K :=
  .add (sumExpr (List.ofFn fun i : Fin F.length =>
    (expression (a[i.val]?.getD [])).mul (F.get i))) (.const (-1))

theorem combination_eq (a : List (Code n K)) :
    (combination F a).toMv = 0 ↔
    (∑ i : Fin F.length, (expression (a[i.val]?.getD [])).toMv * (F.get i).toMv) = 1 := by
  simp [combination, PolyExpr.toMv, sumExpr_toMv, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, ← sub_eq_add_neg, sub_eq_zero]

theorem no_point_iff [IsAlgClosed K] :
    (¬ ∃ x : Fin n → K, ∀ p ∈ F, p.value x = 0) ↔
    ∃ a : List (Code n K), (combination F a).toMv = 0 := by
  classical
  let v := fun i : Fin F.length => (F.get i).toMv
  let I := Ideal.span (Set.range v)
  have mem (x : Fin n → K) : x ∈ zeroLocus K I ↔ ∀ p ∈ F, p.value x = 0 := by
    rw [show I = Ideal.span (Set.range v) from rfl, zeroLocus_span]
    simp only [Set.mem_setOf_eq, Set.forall_mem_range, v, aeval_eq_eval,
      ← PolyExpr.value_eq_eval]
    exact ⟨fun h p hp => by obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp; exact h i,
      fun h i => h _ (List.get_mem F i)⟩
  have one : (¬ ∃ x : Fin n → K, ∀ p ∈ F, p.value x = 0) ↔ (1 : MvPolynomial (Fin n) K) ∈ I := by
    constructor
    · intro hn
      have hr : (1 : MvPolynomial (Fin n) K) ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I, mem_vanishingIdeal_iff]
        exact fun x hx => (hn ⟨x, (mem x).mp hx⟩).elim
      obtain ⟨d,hd⟩ := hr
      simpa using hd
    · rintro hu ⟨x,hx⟩
      have he := (mem_zeroLocus_iff.mp ((mem x).mpr hx)) 1 hu
      simpa using he
  rw [one]
  unfold I
  rw [Ideal.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c,hc⟩
    choose cs hs using fun i => onto (c i)
    refine ⟨List.ofFn cs, (combination_eq F _).mpr ?_⟩
    refine Eq.trans (Finset.sum_congr rfl ?_) hc
    intro i _
    simp [List.getElem?_eq_getElem, i.isLt, hs, v]
  · rintro ⟨a,ha⟩
    exact ⟨fun i => (expression (a[i.val]?.getD [])).toMv, (combination_eq F a).mp ha⟩

end UnitIdeal
end Q476.Algo

