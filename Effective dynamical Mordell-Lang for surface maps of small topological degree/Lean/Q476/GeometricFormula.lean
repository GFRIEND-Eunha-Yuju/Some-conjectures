import Q476.GeometricSearch
import Q476.AlgoFiniteVariables
import Q476.AlgoEmbedding

namespace Q476.Algo.GeometricSearch
open MvPolynomial FiniteVariables
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed L]
    {n : ℕ} {σ τ : Type}

theorem geometric_field (F : List (PolyExpr (Fin n) K)) :
    Geometric F ↔ ∃ x : Fin n → L, ∀ p ∈ F, aeval x p.toMv = 0 := by
  let I := Ideal.span (Set.range (eqs F))
  have point (x : Fin n → L) :
      x ∈ zeroLocus L I ↔ ∀ p ∈ F, aeval x p.toMv = 0 := by
    unfold I
    rw [zeroLocus_span]
    simp only [Set.mem_setOf_eq, Set.forall_mem_range, eqs]
    exact ⟨fun h p hp => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp; exact h i,
      fun h i => h _ (List.get_mem F i)⟩
  have no : (¬ ∃ x : Fin n → L, ∀ p ∈ F, aeval x p.toMv = 0) ↔
      (1 : MvPolynomial (Fin n) K) ∈ I := by
    constructor
    · intro hn
      have hr : (1 : MvPolynomial (Fin n) K) ∈ I.radical := by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := L) I, mem_vanishingIdeal_iff]
        exact fun x hx => (hn ⟨x, (point x).mp hx⟩).elim
      obtain ⟨d,hd⟩ := hr
      simpa using hd
    · rintro hu ⟨x,hx⟩
      have he := (mem_zeroLocus_iff.mp ((point x).mpr hx)) 1 hu
      simpa using he
  exact not_iff_not.mp ((Semicontinuity.one_mem_span_iff_no_common_zero (eqs F)).symm.trans no.symm)

theorem eval_reindex (e : σ → τ) (p : PolyExpr σ K) (x : τ → L) :
    aeval x (p.reindex e).toMv = aeval (fun i => x (e i)) p.toMv := by
  induction p <;> simp [PolyExpr.reindex, PolyExpr.toMv, *]

theorem eval_agree (p : PolyExpr σ K) (x y : σ → L)
    (agree : ∀ i ∈ occurrences p, x i = y i) :
    aeval x p.toMv = aeval y p.toMv := by
  induction p with
  | const _ => simp [PolyExpr.toMv]
  | var i => simp [PolyExpr.toMv, agree i (by simp [occurrences])]
  | add p q hp hq =>
    simp only [PolyExpr.toMv, map_add]
    exact congrArg₂ (· + ·) (hp fun i hi => agree i (List.mem_append.mpr (.inl hi)))
      (hq fun i hi => agree i (List.mem_append.mpr (.inr hi)))
  | mul p q hp hq =>
    simp only [PolyExpr.toMv, map_mul]
    exact congrArg₂ (· * ·) (hp fun i hi => agree i (List.mem_append.mpr (.inl hi)))
      (hq fun i hi => agree i (List.mem_append.mpr (.inr hi)))
  | pow p d hp =>
    simp only [PolyExpr.toMv, map_pow]
    rw [hp agree]

variable [DecidableEq σ] [DecidableEq K] [CharZero K] [Encodable K]

def feasible (F : List (PolyExpr σ K)) : Bool := solve (numbered F)

theorem feasible_iff (F : List (PolyExpr σ K)) :
    feasible F = true ↔ ∃ x : σ → L, ∀ p ∈ F, aeval x p.toMv = 0 := by
  rw [feasible, solve_iff, geometric_field (L := L)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨fun i => y (index (variableList F) i), ?_⟩
    intro p hp
    rw [← eval_reindex (index (variableList F)) p y]
    exact hy _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  · rintro ⟨x, hx⟩
    refine ⟨assignment (variableList F) x, ?_⟩
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [eval_reindex]
    refine (eval_agree p _ x ?_).trans (hx p hp)
    intro i hi
    exact assignment_index (variableList F) x i (List.mem_flatMap.mpr ⟨p, hp, hi⟩)

def product : List (PolyExpr σ K) → PolyExpr σ K
  | [] => .const 1
  | p :: ps => .mul p (product ps)

theorem nonvanishing (ps : List (PolyExpr σ K)) (x : σ → L) :
    aeval x (product ps).toMv ≠ 0 ↔ ∀ p ∈ ps, aeval x p.toMv ≠ 0 := by
  induction ps with
  | nil => simp [product, PolyExpr.toMv]
  | cons p ps ih =>
    simp only [product, PolyExpr.toMv, map_mul, mul_ne_zero_iff, ih]
    simp

def constraints (c : Clause σ K) : List (PolyExpr (Option σ) K) :=
  (.add (.mul (.var none) (PolyExpr.reindex some (product c.nonzeros))) (.const (-1))) ::
    c.zeros.map (PolyExpr.reindex some)

def HoldsOver (c : Clause σ K) (x : σ → L) : Prop :=
  (∀ p ∈ c.zeros, aeval x p.toMv = 0) ∧ ∀ p ∈ c.nonzeros, aeval x p.toMv ≠ 0

theorem clause_iff (c : Clause σ K) :
    feasible (constraints c) = true ↔ ∃ x : σ → L, HoldsOver c x := by
  have val (y : Option σ → L) : (∀ p ∈ constraints c, aeval y p.toMv = 0) ↔
      y none * aeval (fun i => y (some i)) (product c.nonzeros).toMv = 1 ∧
      ∀ p ∈ c.zeros, aeval (fun i => y (some i)) p.toMv = 0 := by
    simp [constraints, PolyExpr.toMv, eval_reindex, ← sub_eq_add_neg, sub_eq_zero]
  rw [feasible_iff (L := L)]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨he,hz⟩ := (val y).mp hy
    refine ⟨fun i => y (some i), hz, (nonvanishing c.nonzeros _).mp ?_⟩
    intro hn
    rw [hn, mul_zero] at he
    exact zero_ne_one he
  · rintro ⟨x,hz,hn⟩
    refine ⟨fun i => match i with
      | none => (aeval x (product c.nonzeros).toMv)⁻¹
      | some j => x j, ?_⟩
    apply (val _).mpr
    exact ⟨inv_mul_cancel₀ ((nonvanishing c.nonzeros x).mpr hn), hz⟩

def sat (F : DNF σ K) : Bool := F.any fun c => feasible (constraints c)

theorem sat_iff (F : DNF σ K) :
    sat F = true ↔ ∃ x : σ → L, ∃ c ∈ F, HoldsOver c x := by
  rw [sat, List.any_eq_true]
  constructor
  · rintro ⟨c,hc,h⟩
    obtain ⟨x,hx⟩ := (clause_iff (L := L) c).mp h
    exact ⟨x,c,hc,hx⟩
  · rintro ⟨x,c,hc,h⟩
    exact ⟨c,hc,(clause_iff (L := L) c).mpr ⟨x,h⟩⟩

end Q476.Algo.GeometricSearch

