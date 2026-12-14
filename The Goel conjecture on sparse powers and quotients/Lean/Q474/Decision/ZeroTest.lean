import Q474.Decision.ListCompute
import Q474.Decision.LowDegree
import Q474.Decision.Reduction

namespace Q474.Decision.Rational

def zeroAt (rel p : List Code) : Bool :=
  (reduce rel p).all isZero

theorem zeroAt_primrec : Primrec₂ zeroAt :=
  (list_all_primrec isZero_primrec).comp₂ reduce_primrec

variable {K : Type*} [Field K] [CharZero K]

/-- The greatest power is omitted. The code gives its expression in
    the basis of smaller powers of the primitive element. -/
def Relation (a : K) (rel : List Code) : Prop :=
  rel.length = (minpoly ℚ a).natDegree ∧ a ^ rel.length = eval a rel

private theorem vanish (a : K) (p : List Code) (h : ∀ c ∈ p, decode c = 0) :
    eval a p = 0 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [eval_cons, h c (by simp), ih (fun _ ht => h _ (List.mem_cons_of_mem _ ht))]
    simp

theorem zeroAt_iff {a : K} {rel : List Code} (hr : Relation a rel) (p : List Code) :
    zeroAt rel p = true ↔ eval a p = 0 := by
  rw [zeroAt, List.all_eq_true, ← eval_reduce a rel hr.2 p]
  constructor
  · exact fun h => vanish a _ fun c hc => (isZero_iff c).mp (h c hc)
  · intro h c hc
    have hl : ((reduce rel p).map decode).length ≤ (minpoly ℚ a).natDegree := by
      rw [List.length_map, ← hr.1]
      exact reduce_length rel p
    apply (isZero_iff c).mpr
    refine FieldCode.horner_zero_coeffs a _ hl ?_ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    simpa only [eval, List.map_map, Function.comp_def] using h

theorem relation_exists (a : K) (ha : IsIntegral ℚ a) : ∃ rel, Relation a rel := by
  have aux : ∀ l : List ℚ, ∃ p : List Code, p.map decode = l := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons c l ih =>
      obtain ⟨p, hp⟩ := ih
      obtain ⟨x, hx⟩ := decode_surjective c
      exact ⟨x :: p, by rw [List.map_cons, hp, hx]⟩
  obtain ⟨l, hl, he⟩ := FieldCode.exists_horner_relation a ha
  obtain ⟨p, rfl⟩ := aux l
  refine ⟨p, by simpa only [List.length_map] using hl, ?_⟩
  simpa only [eval, List.length_map, List.map_map, Function.comp_def] using he

end Q474.Decision.Rational
