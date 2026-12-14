import Q476.AlgoSample
import Q476.AlgoBranches

/-! Extract a finite determining sample from a constructible subset of affine space.
The coefficient variables and the coordinates of a new point are solved for together. -/

namespace Q476.Algo.SampleOracle

variable {σ : Type} {K : Type*} [Field K] {m : ℕ}

def eval (B : Fin m → PolyExpr σ K) (p : σ → K) : (Fin m → K) →ₗ[K] K where
  toFun c := ∑ i, c i * (B i).value p
  map_add' := by
    intro c d
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro a c
    simp [smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem eval_apply (B : Fin m → PolyExpr σ K) (p : σ → K) (c : Fin m → K) :
    eval B p c = ∑ i, c i * (B i).value p := rfl

private def total : {n : ℕ} → (Fin n → PolyExpr σ K) → PolyExpr σ K
  | 0, _ => .const 0
  | n + 1, terms => .add (terms 0) (total (n := n) (fun i => terms i.succ))

private theorem total_value (terms : Fin m → PolyExpr σ K) (x : σ → K) :
    (total terms).value x = ∑ i, (terms i).value x := by
  induction m with
  | zero => simp [total, PolyExpr.value]
  | succ n ih =>
    rw [total, PolyExpr.value, Fin.sum_univ_succ, ih]

def constraints (B : Fin m → PolyExpr σ K) (S : List (σ → K)) :
    Clause (σ ⊕ Fin m) K where
  zeros := S.map fun q => total (fun i : Fin m =>
    .mul (.var (.inr i)) (.const ((B i).value q)))
  nonzeros := [total (fun i : Fin m =>
    .mul (.var (.inr i)) (PolyExpr.reindex Sum.inl (B i)))]

def formula (F : DNF σ K) (B : Fin m → PolyExpr σ K) (S : List (σ → K)) :
    DNF (σ ⊕ Fin m) K :=
  DNF.inter (DNF.rename Sum.inl F) [constraints B S]

theorem formula_iff (F : DNF σ K) (B : Fin m → PolyExpr σ K) (S : List (σ → K))
    (x : σ ⊕ Fin m → K) :
    DNF.Holds (formula F B S) x ↔
      DNF.Holds F (fun j => x (.inl j)) ∧
      (∀ q ∈ S, eval B q (fun i => x (.inr i)) = 0) ∧
      eval B (fun j => x (.inl j)) (fun i => x (.inr i)) ≠ 0 := by
  rw [formula, DNF.holds_inter, DNF.holds_rename]
  apply and_congr_right
  intro _
  simp [DNF.Holds, Clause.Holds, constraints, total_value, PolyExpr.value,
    PolyExpr.value_reindex, eval_apply]

variable [DecidableEq σ] [DecidableEq K] [Encodable K]

private def equations (F : DNF σ K) : List (PolyExpr σ K) :=
  F.flatMap fun c => c.zeros ++ c.nonzeros

private def activeVars (F : DNF σ K) : List σ :=
  (FiniteVariables.variableList (equations F)).dedup

/-- Number only the variables that occur, so no encoding of σ is needed. -/
def candidate (F : DNF σ K) (n : ℕ) (i : σ) : K :=
  ZeroSearch.candidate ((activeVars F).length + 1) n (FiniteVariables.index (activeVars F) i)

def accepts (F : DNF σ K) (n : ℕ) : Bool :=
  F.any fun c =>
    c.zeros.all (fun p => decide (p.value (candidate F n) = 0)) &&
    c.nonzeros.all (fun p => decide (p.value (candidate F n) ≠ 0))

theorem accepts_iff (F : DNF σ K) (n : ℕ) :
    accepts F n = true ↔ DNF.Holds F (candidate F n) := by
  simp [accepts, DNF.Holds, Clause.Holds, List.any_eq_true, List.all_eq_true]

variable [CharZero K]

theorem accepts_some (F : DNF σ K) (h : ∃ x, DNF.Holds F x) :
    ∃ n, accepts F n = true := by
  obtain ⟨x, c, hc, hz, hn⟩ := h
  obtain ⟨n, he⟩ := ZeroSearch.complete (FiniteVariables.assignment (activeVars F) x)
  have agree (p : PolyExpr σ K) (hp : p ∈ c.zeros ++ c.nonzeros) :
      p.value (candidate F n) = p.value x := by
    apply FiniteVariables.value_eq_of_agree
    intro i hi
    unfold candidate
    rw [he]
    apply FiniteVariables.assignment_index
    unfold activeVars FiniteVariables.variableList equations
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨p, List.mem_flatMap.mpr ⟨c, hc, hp⟩, hi⟩
  refine ⟨n, (accepts_iff F n).mpr ⟨c, hc, ?_, ?_⟩⟩
  · intro p hp
    rw [agree p (List.mem_append.mpr (.inl hp))]
    exact hz p hp
  · intro p hp
    rw [agree p (List.mem_append.mpr (.inr hp))]
    exact hn p hp

variable [Fintype σ] [IsAlgClosed K]

private def sat (F : DNF σ K) : Bool :=
  DNF.sat (@polynomialDecision K _ _ _ _ _) F

private theorem sat_iff (F : DNF σ K) : sat F = true ↔ ∃ x, DNF.Holds F x :=
  DNF.sat_iff (@polynomialDecision K _ _ _ _ _) (@polynomialDecision_iff K _ _ _ _ _) F

/-- Test satisfiability before searching the codes of field assignments. -/
def solution (F : DNF σ K) : Option (σ → K) :=
  if h : sat F = true then
    some (candidate F (Nat.find (accepts_some F ((sat_iff F).mp h))))
  else none

theorem solution_some (F : DNF σ K) (x : σ → K) (h : solution F = some x) :
    DNF.Holds F x := by
  by_cases hs : sat F = true
  · rw [solution, dif_pos hs] at h
    rw [← Option.some.inj h]
    exact (accepts_iff F _).mp (Nat.find_spec (accepts_some F ((sat_iff F).mp hs)))
  · rw [solution, dif_neg hs] at h
    contradiction

theorem solution_none (F : DNF σ K) (h : solution F = none) :
    ¬ ∃ x, DNF.Holds F x := by
  intro hx
  rw [solution, dif_pos ((sat_iff F).mpr hx)] at h
  contradiction

def find (F : DNF σ K) (B : Fin m → PolyExpr σ K) (S : List (σ → K)) :
    Option (σ → K) :=
  (solution (formula F B S)).map fun x j => x (.inl j)

theorem find_correct (F : DNF σ K) (B : Fin m → PolyExpr σ K) :
    Sample.Correct {p | DNF.Holds F p} (eval B) (find F B) where
  sound := by
    intro S p h
    unfold find at h
    cases hs : solution (formula F B S) with
    | none => simp [hs] at h
    | some x =>
      rw [hs, Option.map_some] at h
      rw [← Option.some.inj h]
      obtain ⟨hp, hz, hn⟩ := (formula_iff F B S x).mp (solution_some _ x hs)
      exact ⟨hp, fun i => x (.inr i), hz, hn⟩
  complete := by
    rintro S h ⟨p, hp, c, hz, hn⟩
    unfold find at h
    cases hs : solution (formula F B S) with
    | none =>
      exact solution_none _ hs ⟨Sum.elim p c, (formula_iff F B S _).mpr ⟨hp, hz, hn⟩⟩
    | some x => simp [hs] at h

def points (F : DNF σ K) (B : Fin m → PolyExpr σ K) : List (σ → K) :=
  Sample.sample (find F B) m

theorem points_spec (F : DNF σ K) (B : Fin m → PolyExpr σ K) :
    (points F B).length ≤ m ∧
    (∀ p ∈ points F B, DNF.Holds F p) ∧
    (∀ c : Fin m → K, (∀ p ∈ points F B, (∑ i, c i * (B i).value p) = 0) ↔
      ∀ p, DNF.Holds F p → (∑ i, c i * (B i).value p) = 0) := by
  have hdim : Module.finrank K (Fin m → K) = m := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have h := Sample.sample_spec (find_correct F B) m hdim.le
  exact ⟨h.1.trans hdim.le, h.2.1, h.2.2⟩

end Q476.Algo.SampleOracle
