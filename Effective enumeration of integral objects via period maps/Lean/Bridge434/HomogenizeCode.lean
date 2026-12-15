import Q478.ArithHomogenize
import OAI.NumberTheory.EffectiveVojta.SolverTheorems

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

def homogenizeDegree (p : Poly) : ℕ :=
  p.foldr (fun t d => if t.1.length ≤ d then d else t.1.length) 0

theorem homogenizeDegree_ge (p : Poly) : ∀ t ∈ p, t.1.length ≤ homogenizeDegree p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    intro t ht
    change t.1.length ≤ if a.1.length ≤ homogenizeDegree p then homogenizeDegree p
      else a.1.length
    rcases List.mem_cons.mp ht with rfl | ht
    · split <;> omega
    · have h := ih t ht
      split <;> omega

/-- The leading occurrence of i includes the complement of the affine chart. -/
def homogenizeCode (i : ℕ) (p : Poly) : Poly :=
  p.map fun t =>
    (i :: (t.1 ++ List.replicate (homogenizeDegree p - t.1.length) i), t.2)

theorem homogenizeCode_degree (i : ℕ) (p : Poly) :
    ∀ t ∈ homogenizeCode i p, t.1.length = homogenizeDegree p + 1 := by
  intro t ht
  unfold homogenizeCode at ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  simp [Nat.add_sub_of_le (homogenizeDegree_ge p s hs)]

theorem homogenizeCode_eval_zero_iff (i : ℕ) (p : Poly) {F : Type} [Field F]
    (β : F) (xs : List F) :
    (homogenizeCode i p).eval β xs = 0 ↔
      xs[i]?.getD 0 = 0 ∨ p.eval β (xs.map fun a => a / xs[i]?.getD 0) = 0 := by
  let x : ℕ → F := fun j => xs[j]?.getD 0
  let q := p.map fun t => (t.1, t.2.eval β)
  have hq : ∀ t ∈ q, t.1.length ≤ homogenizeDegree p := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact homogenizeDegree_ge p s hs
  have hm := Set.ext_iff.mp (Arith.chart_closed_code i (homogenizeDegree p) q hq).2 x
  have hn : (fun j : ℕ => (xs.map fun a => a / xs[i]?.getD 0)[j]?.getD 0) =
      (fun j => x j / x i) := by
    funext j
    rw [List.getElem?_map]
    unfold x
    cases xs[j]? <;> simp
  have he : (homogenizeCode i p).eval β xs = 0 ↔
      x i = 0 ∨ x i ≠ 0 ∧ p.eval β (xs.map fun a => a / xs[i]?.getD 0) = 0 := by
    simp only [Poly.eval, hn, homogenizeCode, List.map_map, Function.comp_def]
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Arith.wordEval, Arith.padTerms,
      q, List.map_map, Function.comp_def] using hm
  rw [he]
  change (x i = 0 ∨ x i ≠ 0 ∧ _) ↔ (x i = 0 ∨ _)
  tauto

#print axioms homogenizeCode_degree
#print axioms homogenizeCode_eval_zero_iff

end Q478.External
