import Q474.Arithmetic.EffectiveContent
import Q474.Arithmetic.Tail

/-! Restrict a polynomial-exponential list to a progression, merge equal roots,
and compute the content of the resulting list of polynomial coefficients. -/

namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K]

def evalTermList (L : List (K × Polynomial K)) (m : ℕ) : K :=
  (L.map fun z => z.2.eval (m : K) * z.1 ^ m).sum

theorem evalTermList_cons (z : K × Polynomial K) (L : List (K × Polynomial K)) (m : ℕ) :
    evalTermList (z :: L) m = z.2.eval (m : K) * z.1 ^ m + evalTermList L m := by
  simp only [evalTermList, List.map_cons, List.sum_cons]

open Classical in
def insertTerm (a : K × Polynomial K) : List (K × Polynomial K) → List (K × Polynomial K)
  | [] => [a]
  | z :: L => if z.1 = a.1 then (z.1, a.2 + z.2) :: L else z :: insertTerm a L

theorem insertTerm_eval (a : K × Polynomial K) (L : List (K × Polynomial K)) (m : ℕ) :
    evalTermList (insertTerm a L) m =
      a.2.eval (m : K) * a.1 ^ m + evalTermList L m := by
  induction L with
  | nil => rw [insertTerm, evalTermList_cons]
  | cons z L ih =>
    rw [insertTerm]
    split
    · rename_i hz
      simp only [evalTermList_cons, Polynomial.eval_add, add_mul, hz, add_assoc]
    · rw [evalTermList_cons, ih, evalTermList_cons, add_left_comm]

theorem insertTerm_root_iff (a : K × Polynomial K) (L : List (K × Polynomial K)) (x : K) :
    x ∈ (insertTerm a L).map Prod.fst ↔ x = a.1 ∨ x ∈ L.map Prod.fst := by
  induction L with
  | nil => simp [insertTerm]
  | cons z L ih =>
    rw [insertTerm]
    split
    · rename_i hz
      simp [hz]
    · simp only [List.map_cons, List.mem_cons, ih]
      exact or_left_comm

theorem insertTerm_nodup (a : K × Polynomial K) (L : List (K × Polynomial K))
    (h : (L.map Prod.fst).Nodup) : ((insertTerm a L).map Prod.fst).Nodup := by
  induction L with
  | nil => simp [insertTerm]
  | cons z L ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [insertTerm]
    split
    · rw [List.map_cons, List.nodup_cons]
      exact h
    · rename_i hz
      rw [List.map_cons, List.nodup_cons, insertTerm_root_iff]
      exact ⟨not_or.mpr ⟨hz, h.1⟩, ih h.2⟩

def progressionTerm (z : K × Polynomial K) (w r : ℕ) : K × Polynomial K :=
  (z.1 ^ w, Polynomial.C (z.1 ^ r) *
    z.2.comp (Polynomial.C (w : K) * Polynomial.X + Polynomial.C (r : K)))

/-- A cancelled root is kept with coefficient zero. This preserves the gcd. -/
def mergeProgression (L : List (K × Polynomial K)) (w r : ℕ) :
    List (K × Polynomial K) :=
  L.foldr (fun z tail => insertTerm (progressionTerm z w r) tail) []

theorem mergeProgression_cons (z : K × Polynomial K) (L : List (K × Polynomial K)) (w r : ℕ) :
    mergeProgression (z :: L) w r =
      insertTerm (progressionTerm z w r) (mergeProgression L w r) := rfl

theorem mergeProgression_eval (L : List (K × Polynomial K)) (w r m : ℕ) :
    evalTermList (mergeProgression L w r) m = evalTermList L (w * m + r) := by
  induction L with
  | nil => simp [mergeProgression, evalTermList]
  | cons z L ih =>
    rw [mergeProgression_cons, insertTerm_eval, ih, evalTermList_cons]
    exact congrArg (fun x => x + evalTermList L (w * m + r))
      (polynomial_exponential_progression z.2 z.1 w m r).symm

theorem mergeProgression_nodup (L : List (K × Polynomial K)) (w r : ℕ) :
    ((mergeProgression L w r).map Prod.fst).Nodup := by
  induction L with
  | nil => simp [mergeProgression]
  | cons z L ih =>
    rw [mergeProgression_cons]
    exact insertTerm_nodup _ _ ih

theorem mergeProgression_root_iff (L : List (K × Polynomial K)) (w r : ℕ) (x : K) :
    x ∈ (mergeProgression L w r).map Prod.fst ↔ ∃ z ∈ L, x = z.1 ^ w := by
  induction L with
  | nil => simp [mergeProgression]
  | cons z L ih =>
    rw [mergeProgression_cons, insertTerm_root_iff, ih]
    simp [progressionTerm]

def mergedCoefficients (L : List (K × Polynomial K)) (w r : ℕ) : List (Polynomial K) :=
  (mergeProgression L w r).map Prod.snd

theorem dvd_merged_content_iff (L : List (K × Polynomial K)) (w r : ℕ) (c : Polynomial K) :
    c ∣ listContent (mergedCoefficients L w r) ↔
      ∀ z ∈ mergeProgression L w r, c ∣ z.2 := by
  rw [dvd_listContent_iff, mergedCoefficients]
  constructor
  · exact fun h z hz => h _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  · intro h p hp
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
    exact h z hz

theorem effective_insertTerm :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K × Polynomial K) (L : List (K × Polynomial K)), getE (insertTerm a L)) := by
  eff_intro' K a
  eff_list_induction z L ih
  · rw [insertTerm]
    eff
  · rw [insertTerm]
    eff

theorem effective_mergeProgression :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (L : List (K × Polynomial K)) (w r : ℕ), getE (mergeProgression L w r)) := by
  eff_intro' K L w r
  eff_have : INPUT l : List (K × Polynomial K), getE (mergeProgression l w r)
  · eff_list_induction z l ih
    · eff_change getE ([] : List (K × Polynomial K))
      eff
    · rw [mergeProgression_cons]
      eff_have : getE (progressionTerm z w r)
      · unfold progressionTerm
        eff
      eff_apply effective_insertTerm K (progressionTerm z w r) (mergeProgression l w r) <;> eff
  eff

theorem effective_mergedCoefficients :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (L : List (K × Polynomial K)) (w r : ℕ), getE (mergedCoefficients L w r)) := by
  eff_intro' K L w r
  eff_have : getE (mergeProgression L w r)
  · eff_apply effective_mergeProgression K L w r <;> eff
  unfold mergedCoefficients
  eff

theorem effective_merged_content :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (L : List (K × Polynomial K)) (w r : ℕ),
      getE (listContent (mergedCoefficients L w r))) := by
  eff_intro' K L w r
  eff_have : getE (mergedCoefficients L w r)
  · eff_apply effective_mergedCoefficients K L w r <;> eff
  eff_apply effective_listContent K (mergedCoefficients L w r) <;> eff

end
end Q474.Arithmetic
