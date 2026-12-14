import Q476.AlgoEquations

/-! Enumerate exponent vectors of a prescribed degree using natural numbers.
The last coordinate receives all remaining degree. -/

namespace Q476.Algo

namespace MonomialEnumeration

private def leading (remaining N : ℕ) : List ℕ :=
  if remaining = 0 then [N] else List.range (N + 1)

private theorem leading_le {remaining N j : ℕ} (h : j ∈ leading remaining N) :
    j ≤ N := by
  cases remaining with
  | zero =>
      have eq : j = N := by simpa [leading] using h
      exact eq.le
  | succ k =>
      have lt : j < N + 1 := List.mem_range.mp (by simpa [leading] using h)
      exact Nat.le_of_lt_succ lt

private theorem leading_mem {d N : ℕ} (a : Fin (d + 1) → ℕ)
    (h : (∑ i, a i) = N) : a 0 ∈ leading d N := by
  rw [Fin.sum_univ_succ] at h
  cases d with
  | zero => simpa [leading] using h
  | succ d =>
      have lt : a 0 < N + 1 := by omega
      simpa [leading] using List.mem_range.mpr lt

def rows : (d N : ℕ) → List (Fin d → ℕ)
  | 0, N => if N = 0 then [fun _ => 0] else []
  | d + 1, N => (leading d N).flatMap fun j =>
      (rows d (N - j)).map fun a => Fin.cons (α := fun _ => ℕ) j a

theorem mem_rows (d N : ℕ) (a : Fin d → ℕ) :
    a ∈ rows d N ↔ (∑ i, a i) = N := by
  induction d generalizing N with
  | zero =>
      have eq : a = fun _ => 0 := Subsingleton.elim _ _
      by_cases hn : N = 0
      · simp [rows, hn, eq]
      · simp [rows, hn, Ne.symm hn]
  | succ d ih =>
      rw [rows]
      constructor
      · intro h
        obtain ⟨j, hj, member⟩ := List.mem_flatMap.mp h
        obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp member
        have sumTail := (ih (N - j) tail).mp ht
        have bound := leading_le hj
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega
      · intro h
        refine List.mem_flatMap.mpr ⟨a 0, leading_mem a h, ?_⟩
        refine List.mem_map.mpr ⟨fun i => a i.succ, ?_, Fin.cons_self_tail a⟩
        apply (ih _ _).mpr
        rw [Fin.sum_univ_succ] at h
        omega

end MonomialEnumeration

open MonomialEnumeration

def monomialCount (d N : ℕ) : ℕ := (rows d N).length

def monomialExponents (d N : ℕ) : Fin (monomialCount d N) → Fin d → ℕ :=
  let table := rows d N
  fun i => table[i.val]'i.isLt

private theorem monomialExponents_get (d N : ℕ) (i : Fin (monomialCount d N)) :
    monomialExponents d N i = (rows d N)[i.val]'i.isLt := rfl

theorem monomialExponents_degree (d N : ℕ) (i : Fin (monomialCount d N)) :
    (∑ j, monomialExponents d N i j) = N := by
  apply (mem_rows d N _).mp
  rw [monomialExponents_get]
  exact List.getElem_mem i.isLt

theorem monomialExponents_complete (d N : ℕ) (a : Fin d → ℕ) (h : (∑ j, a j) = N) :
    ∃ i : Fin (monomialCount d N), monomialExponents d N i = a := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp ((mem_rows d N a).mpr h)
  exact ⟨⟨i, hi⟩, (monomialExponents_get d N ⟨i, hi⟩).trans eq⟩

variable {K : Type*} [Field K]

private def multiplyExpressions {d : ℕ} : List (PolyExpr (Fin d) K) → PolyExpr (Fin d) K
  | [] => .const 1
  | p :: rest => .mul p (multiplyExpressions rest)

private theorem multiplyExpressions_toMv {d : ℕ} (ps : List (PolyExpr (Fin d) K)) :
    (multiplyExpressions ps).toMv = (ps.map PolyExpr.toMv).prod := by
  induction ps <;> simp [multiplyExpressions, PolyExpr.toMv, *]

def monomialBasis (d N : ℕ) : Fin (monomialCount d N) → PolyExpr (Fin d) K :=
  let exponents := monomialExponents d N
  fun i => multiplyExpressions (List.ofFn fun j : Fin d => .pow (.var j) (exponents i j))

theorem monomialBasis_toMv (d N : ℕ) (i : Fin (monomialCount d N)) :
    (monomialBasis (K := K) d N i).toMv =
      ∏ j, (MvPolynomial.X j : MvPolynomial (Fin d) K) ^ monomialExponents d N i j := by
  simp [monomialBasis, multiplyExpressions_toMv, List.map_ofFn, Function.comp_def,
    List.prod_ofFn, PolyExpr.toMv]

theorem monomialBasis_value (d N : ℕ) (i : Fin (monomialCount d N)) (x : Fin d → K) :
    (monomialBasis d N i).value x = ∏ j, x j ^ monomialExponents d N i j := by
  rw [PolyExpr.value_eq_eval, monomialBasis_toMv]
  simp

theorem monomialBasis_homogeneous (d N : ℕ) (i : Fin (monomialCount d N)) :
    (monomialBasis (K := K) d N i).toMv.IsHomogeneous N := by
  rw [monomialBasis_toMv]
  have hom := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun j => (MvPolynomial.X j : MvPolynomial (Fin d) K) ^ monomialExponents d N i j)
    (monomialExponents d N i) (fun j _ => MvPolynomial.isHomogeneous_X_pow _ _)
  rw [monomialExponents_degree] at hom
  exact hom

theorem monomialBasis_linear_homogeneous (d N : ℕ) (c : Fin (monomialCount d N) → K) :
    (∑ i, MvPolynomial.C (c i) * (monomialBasis (K := K) d N i).toMv).IsHomogeneous N :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
    (monomialBasis_homogeneous (K := K) d N i).C_mul (c i)

theorem monomialBasis_spans (d N : ℕ) (p : MvPolynomial (Fin d) K) (hp : p.IsHomogeneous N) :
    ∃ c : Fin (monomialCount d N) → K, ∀ x : Fin d → K,
      MvPolynomial.eval x p = ∑ i, c i * (monomialBasis d N i).value x := by
  classical
  have partialSum (s : Finset (Fin d →₀ ℕ)) (sub : s ⊆ p.support) :
      ∃ c : Fin (monomialCount d N) → K, ∀ x : Fin d → K,
        (∑ a ∈ s, p.coeff a * ∏ j, x j ^ a j) =
          ∑ i, c i * (monomialBasis d N i).value x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => by simp⟩
    | @insert a s ha ih =>
        obtain ⟨c, hc⟩ := ih (fun b hb => sub (Finset.mem_insert_of_mem hb))
        have degree : (∑ j, a j) = N := by
          calc
            _ = ∑ j ∈ a.support, a j := by
              symm
              exact Finset.sum_subset (Finset.subset_univ _)
                (fun j _ hj => Finsupp.notMem_support_iff.mp hj)
            _ = N := (hp.degree_eq_sum_deg_support (sub (Finset.mem_insert_self a s))).symm
        obtain ⟨i, hi⟩ := monomialExponents_complete d N (fun j => a j) degree
        refine ⟨fun k => (if k = i then p.coeff a else 0) + c k, ?_⟩
        intro x
        rw [Finset.sum_insert ha, hc x]
        simp [add_mul, Finset.sum_add_distrib, ite_mul, monomialBasis_value, hi]
  obtain ⟨c, hc⟩ := partialSum p.support (fun _ h => h)
  refine ⟨c, fun x => ?_⟩
  rw [MvPolynomial.eval_eq']
  exact hc x

end Q476.Algo
