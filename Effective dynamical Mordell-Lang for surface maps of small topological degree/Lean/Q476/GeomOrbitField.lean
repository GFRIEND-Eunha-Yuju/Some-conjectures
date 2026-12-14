import Q476.AlgoNormalize
import Q476.AlgoOrbit

/-! A fixed number field for all normalized coordinates of a legal orbit.
Only the constants in the input expressions and the initial tuple are adjoined. -/

namespace Q476.GeomOrbitField

open Algo

variable {L : Type*} [Field L] [Algebra ℚ L] {d : ℕ}

private def constants : PolyExpr (Fin d) L → List L
  | .const a => [a]
  | .var _ => []
  | .add p q => constants p ++ constants q
  | .mul p q => constants p ++ constants q
  | .pow p _ => constants p

private theorem value_mem (E : IntermediateField ℚ L) (p : PolyExpr (Fin d) L)
    (x : Fin d → L) (hx : ∀ i, x i ∈ E)
    (h : ∀ a ∈ constants p, a ∈ E) : p.value x ∈ E := by
  induction p with
  | const a => exact h a (by simp [constants])
  | var i => exact hx i
  | add p q hp hq =>
    exact E.add_mem (hp fun a ha => h a (List.mem_append.mpr (.inl ha)))
      (hq fun a ha => h a (List.mem_append.mpr (.inr ha)))
  | mul p q hp hq =>
    exact E.mul_mem (hp fun a ha => h a (List.mem_append.mpr (.inl ha)))
      (hq fun a ha => h a (List.mem_append.mpr (.inr ha)))
  | pow p n hp => exact pow_mem (hp h) n

variable [DecidableEq L]

private theorem step_mem (E : IntermediateField ℚ L)
    (charts : List (Fin d → PolyExpr (Fin d) L))
    (hc : ∀ c ∈ charts, ∀ i, ∀ a ∈ constants (c i), a ∈ E)
    (p q : NormalPoint L d) (hp : ∀ i, p.val i ∈ E)
    (step : projectiveStep charts p = some q) : ∀ i, q.val i ∈ E := by
  change (firstChart charts p.val).map decode = some q at step
  cases choice : firstChart charts p.val with
  | none => simp [choice] at step
  | some v =>
    rw [choice] at step
    have eq : decode v = q := Option.some.inj step
    obtain ⟨c, hm, he⟩ := firstChart_some_mem _ _ _ choice
    have hv (i : Fin d) : v.val i ∈ E := by
      rw [← he]
      exact value_mem E (c i) p.val hp (hc c hm i)
    rw [← eq]
    exact fun i => E.div_mem (hv i) (hv (pivot v))

private theorem iterate_mem (E : IntermediateField ℚ L)
    (charts : List (Fin d → PolyExpr (Fin d) L))
    (hc : ∀ c ∈ charts, ∀ i, ∀ a ∈ constants (c i), a ∈ E)
    (j : ℕ) (p q : NormalPoint L d) (hp : ∀ i, p.val i ∈ E)
    (run : partialIterate (projectiveStep charts) j p = some q) : ∀ i, q.val i ∈ E := by
  induction j generalizing q with
  | zero =>
    change some p = some q at run
    exact Option.some.inj run ▸ hp
  | succ j ih =>
    obtain ⟨r, hr, last⟩ := partialIterate_prefix (projectiveStep charts) p q j 1 run
    rw [partialIterate_one] at last
    exact step_mem E charts hc r q (ih r hr) last

theorem finite [Algebra.IsAlgebraic ℚ L]
    (charts : List (Fin d → PolyExpr (Fin d) L)) (j : ℕ) (x : ℕ → NormalPoint L d)
    (h : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n+1))) :
    ∃ E : IntermediateField ℚ L, FiniteDimensional ℚ E ∧ ∀ n i, (x n).val i ∈ E := by
  let values := (List.ofFn (x 0).val) ++
    charts.flatMap (fun c => (List.ofFn c).flatMap constants)
  let S : Set L := (values.toFinset : Set L)
  have : Finite S := values.toFinset.finite_toSet.to_subtype
  let E := IntermediateField.adjoin ℚ S
  have finiteE : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (S := S)
    (fun a _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).isIntegral)
  have mem (a) (ha : a ∈ values) : a ∈ E :=
    IntermediateField.subset_adjoin ℚ S (List.mem_toFinset.mpr ha)
  have hc : ∀ c ∈ charts, ∀ i, ∀ a ∈ constants (c i), a ∈ E := by
    intro c hmem i a ha
    exact mem a (List.mem_append.mpr (.inr (List.mem_flatMap.mpr
      ⟨c,hmem,List.mem_flatMap.mpr ⟨c i,List.mem_ofFn.mpr ⟨i,rfl⟩,ha⟩⟩)))
  refine ⟨E,finiteE,?_⟩
  intro n
  induction n with
  | zero => exact fun i => mem _ (List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  | succ n ih => exact iterate_mem E charts hc j (x n) (x (n+1)) ih (h n)

end Q476.GeomOrbitField

