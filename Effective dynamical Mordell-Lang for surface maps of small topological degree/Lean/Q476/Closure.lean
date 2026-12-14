import Q476.ClosureRing
import Q476.ClosureField
import Q476.ClosureCharacterization

/-! A computable algebraic closure of a computably presented field of characteristic zero.
The sequence of algebraically closed models is confined to the proofs in ClosureCompare.
Arithmetic here uses only term formation, the equality search, and enumeration. -/

namespace Q476.Algo.Closure

open FiniteVariables

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [Encodable K]

theorem mk_horner (n : ℕ) (ps : List (PolyExpr ℕ K)) :
    mk (hornerExpr n ps) = horner (mk (.var n)) (ps.map mk) := by
  induction ps with
  | nil => exact mk_one
  | cons p ps ih =>
    change mk (.add p (.mul (.var n) (hornerExpr n ps))) =
      mk p + mk (.var n) * horner (mk (.var n)) (ps.map mk)
    rw [mk_add, mk_mul, ih]

theorem mk_root (n : ℕ) (ps : List (PolyExpr ℕ K)) :
    mk (rootExpr n ps) = rootVal (mk (.var n)) (ps.map mk) := by
  cases ps with
  | nil => rfl
  | cons p ps => exact mk_horner n (p :: ps)

theorem root_at (n : ℕ) : rootVal (mk (.var n)) ((coeff K n).map mk) = 0 := by
  rw [← mk_root]
  exact mk_equation n

theorem integral_term (p : PolyExpr ℕ K)
    (h : ∀ i ∈ occurrences p, IsIntegral K (mk (.var i) : F K)) :
    IsIntegral K (mk p) := by
  induction p with
  | const a =>
    rw [mk_const]
    exact isIntegral_algebraMap
  | var i => exact h i (by simp [occurrences])
  | add p q hp hq =>
    rw [mk_add]
    exact (hp fun i hi => h i (List.mem_append.mpr (.inl hi))).add
      (hq fun i hi => h i (List.mem_append.mpr (.inr hi)))
  | mul p q hp hq =>
    rw [mk_mul]
    exact (hp fun i hi => h i (List.mem_append.mpr (.inl hi))).mul
      (hq fun i hi => h i (List.mem_append.mpr (.inr hi)))
  | pow p n hp =>
    rw [mk_pow]
    exact (hp h).pow n

theorem integral_var (n : ℕ) : IsIntegral K (mk (.var n) : F K) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine integral_rootVal _ _ ?_ (root_at n)
    intro c hc
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
    exact integral_term p fun i hi => ih i (coeff_lt n p hp i hi)

theorem integral_all (x : F K) : IsIntegral K x := by
  obtain ⟨p,rfl⟩ := mk_surjective x
  exact integral_term p fun i _ => integral_var i

instance : Field (F K) := makeField K (F K) integral_all

instance : Algebra.IsAlgebraic K (F K) := ⟨fun x => (integral_all x).isAlgebraic⟩

instance : IsAlgClosed (F K) := by
  apply closed_of_rootVal
  intro cs
  obtain ⟨n,hn⟩ := coeff_onto (cs.map term)
  refine ⟨mk (.var n), ?_⟩
  have hr := root_at (K := K) n
  rw [hn] at hr
  simpa [List.map_map, Function.comp_def] using hr

instance : IsAlgClosure K (F K) := ⟨inferInstance, inferInstance⟩

end Q476.Algo.Closure
