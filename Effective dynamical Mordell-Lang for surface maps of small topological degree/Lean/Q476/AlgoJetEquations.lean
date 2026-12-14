import Q476.AlgoJetSpan
import Q476.AlgoJetCoeff
import Q476.GeometricFormula

/-! A fixed polynomial system with parameters for the centre of the jet.
The coefficient identities hold over every field extension. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {d : ℕ}

private def sumList {σ : Type} : List (PolyExpr σ K) → PolyExpr σ K
  | [] => .const 0
  | p :: ps => .add p (sumList ps)

private theorem sumList_aeval {σ : Type} (ps : List (PolyExpr σ K)) (z : σ → L) :
    aeval z (sumList ps).toMv = (ps.map fun p => aeval z p.toMv).sum := by
  induction ps <;> simp [sumList, PolyExpr.toMv, *]

private def sumFin {σ : Type} {l : ℕ} (f : Fin l → PolyExpr σ K) : PolyExpr σ K :=
  sumList (List.ofFn f)

private theorem sumFin_aeval {σ : Type} {l : ℕ} (f : Fin l → PolyExpr σ K) (z : σ → L) :
    aeval z (sumFin f).toMv = ∑ k, aeval z (f k).toMv := by
  simp [sumFin, sumList_aeval, List.map_ofFn, Function.comp_def, List.sum_ofFn]

private theorem from_left {σ : Type} (p : PolyExpr (Fin d) K)
    (x : Fin d → L) (u : σ → L) :
    aeval (Sum.elim x u) (p.reindex (Sum.inl : Fin d → Fin d ⊕ σ)).toMv =
      aeval x p.toMv := by
  induction p <;> simp [PolyExpr.reindex, PolyExpr.toMv, *]

private def term {σ : Type} (p : PolyExpr (Fin d) K) (a b : Fin d → ℕ) (v : σ) :
    PolyExpr (Fin d ⊕ σ) K :=
  if ∀ i, b i ≤ a i then .mul (.var (.inr v)) ((jetCoeff p (a - b)).reindex Sum.inl)
  else .const 0

private theorem term_aeval {σ : Type} (p : PolyExpr (Fin d) K) (a b : Fin d → ℕ)
    (v : σ) (x : Fin d → L) (u : σ → L) :
    aeval (Sum.elim x u) (term p a b v).toMv =
      (monomial (Finsupp.equivFunOnFinite.symm b) (u v) *
        shift x (MvPolynomial.map (algebraMap K L) p.toMv)).coeff
          (Finsupp.equivFunOnFinite.symm a) := by
  have sub : Finsupp.equivFunOnFinite.symm (a - b) =
      Finsupp.equivFunOnFinite.symm a - Finsupp.equivFunOnFinite.symm b := by
    ext i
    rfl
  have le : Finsupp.equivFunOnFinite.symm b ≤ Finsupp.equivFunOnFinite.symm a ↔
      ∀ i, b i ≤ a i := Iff.rfl
  rw [term, coeff_monomial_mul']
  simp only [le]
  split
  · simp only [PolyExpr.toMv, map_mul, aeval_X, from_left,
      Sum.elim_inr, jetCoeff_aeval, sub]
  · simp [PolyExpr.toMv]

variable (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (N : ℕ)

private def equation (j i : Fin d) (a : Fin d → ℕ) :
    PolyExpr (Fin d ⊕ JetVars d E.length N) K :=
  .add ((jetCoeff (F i) a).reindex Sum.inl)
    (.mul (.const (-1)) (sumFin fun k : Fin (F j :: E).length =>
      sumFin fun t : Fin (jetIndices d N).length =>
        term ((F j :: E).get k) a ((jetIndices d N).get t) (i, k, t)))

private theorem equation_iff (j i : Fin d) (a : Fin d → ℕ) (x : Fin d → L)
    (u : JetVars d E.length N → L) :
    aeval (Sum.elim x u) (equation E F N j i a).toMv = 0 ↔
      (shift x (MvPolynomial.map (algebraMap K L) (F i).toMv)).coeff
        (Finsupp.equivFunOnFinite.symm a) =
      ∑ k : Fin (F j :: E).length, ∑ t : Fin (jetIndices d N).length,
        (monomial (Finsupp.equivFunOnFinite.symm ((jetIndices d N).get t)) (u (i, k, t)) *
          shift x (MvPolynomial.map (algebraMap K L) ((F j :: E).get k).toMv)).coeff
            (Finsupp.equivFunOnFinite.symm a) := by
  simp only [equation, PolyExpr.toMv, map_add, map_sub, map_mul, map_neg, map_one, neg_one_mul,
    from_left, jetCoeff_aeval, sumFin_aeval, term_aeval,
    ← sub_eq_add_neg, sub_eq_zero]

def jetEquations (j : Fin d) : List (PolyExpr (Fin d ⊕ JetVars d E.length N) K) :=
  (List.finRange d).flatMap fun i => (jetIndices d N).map (equation E F N j i)

theorem jet_iff (x : Fin d → L) (j : Fin d) :
    Jet E F N x j ↔ ∃ u : JetVars d E.length N → L,
      ∀ q ∈ jetEquations E F N j, aeval (Sum.elim x u) q.toMv = 0 := by
  unfold Jet
  simp only [mem_jet_span_iff]
  constructor
  · intro h
    choose c hc using h
    refine ⟨fun t => c t.1 t.2.1 t.2.2, ?_⟩
    intro q hq
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi
    exact (equation_iff E F N j i a x _).mpr (hc i a ha)
  · rintro ⟨u, hu⟩ i
    refine ⟨fun k t => u (i, k, t), ?_⟩
    intro a ha
    apply (equation_iff E F N j i a x u).mp
    exact hu _ (List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)

end Q476.Algo.LocalCharts
