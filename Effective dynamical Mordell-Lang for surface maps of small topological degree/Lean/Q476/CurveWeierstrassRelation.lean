import Mathlib
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd

/-! A Weierstrass equation from sections of pole orders two and three. -/

namespace Q476.CurveWeierstrassRelation

open AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem raise_bound {P : Place K F} {m n : ℤ} {f : F}
    (h : f ∈ LSpace (Finsupp.single P m)) (le : m ≤ n) :
    f ∈ LSpace (Finsupp.single P n) := by
  classical
  apply lSpace_mono _ h
  intro Q
  by_cases hq : Q = P
  · subst Q
    simpa using le
  · simp [Finsupp.single_eq_of_ne hq]

private theorem product_bound {P : Place K F} {m n : ℤ} {f g : F}
    (hf : f ∈ LSpace (Finsupp.single P m)) (hg : g ∈ LSpace (Finsupp.single P n)) :
    f * g ∈ LSpace (Finsupp.single P (m + n)) := by
  rw [Finsupp.single_add]
  exact mul_mem_lSpace_add hf hg

private theorem not_lower {P : Place K F} {m : ℤ} {f : F}
    (hf : f ≠ 0) (ord : P.ord f = -m) :
    f ∉ LSpace (Finsupp.single P (m - 1)) := by
  intro h
  have bound := (mem_lSpace_iff_ord.mp h).resolve_left hf P
  rw [Finsupp.single_eq_same, ord] at bound
  omega

/-- The term with the largest pole among nonzero coefficients cannot be
cancelled by a sum from the preceding Riemann–Roch space. -/
theorem independent_of_orders {n : ℕ} (P : Place K F) (v : Fin n → F)
    (w : Fin n → ℤ) (ordered : StrictMono w)
    (members : ∀ i, v i ∈ LSpace (Finsupp.single P (w i)))
    (nonzero : ∀ i, v i ≠ 0) (orders : ∀ i, P.ord (v i) = -w i) :
    LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c relation j
  by_contra hj
  let support := Finset.univ.filter (fun i => c i ≠ 0)
  have hs : support.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let m := support.max' hs
  have hm : c m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem support hs)).2
  have low : (∑ i ∈ Finset.univ.erase m, c i • v i) ∈
      LSpace (Finsupp.single P (w m - 1)) := by
    apply Submodule.sum_mem
    intro i hi
    by_cases hz : c i = 0
    · simp [hz]
    have hle : i ≤ m := Finset.le_max' support i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    have lt := ordered (lt_of_le_of_ne hle (Finset.mem_erase.mp hi).1)
    exact Submodule.smul_mem _ _ (raise_bound (members i) (by omega))
  have eq := Finset.sum_erase_add Finset.univ (fun i => c i • v i) (Finset.mem_univ m)
  rw [relation] at eq
  have last : c m • v m ∈ LSpace (Finsupp.single P (w m - 1)) := by
    have e : c m • v m = -(∑ i ∈ Finset.univ.erase m, c i • v i) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact eq
    rw [e]
    exact Submodule.neg_mem _ low
  exact not_lower (nonzero m) (orders m) ((Submodule.smul_mem_iff _ hm).mp last)

def monomials (x y : F) : Fin 6 → F := ![1, x, y, x ^ 2, x * y, x ^ 3]

def poleOrder (i : Fin 6) : ℤ := if i.val = 0 then 0 else i.val + 1

private theorem poleOrder_strict : StrictMono poleOrder := by
  intro i j h
  unfold poleOrder
  split_ifs <;> omega

private theorem monomials_mem (P : Place K F) {x y : F}
    (hx : x ∈ LSpace (Finsupp.single P 2)) (hy : y ∈ LSpace (Finsupp.single P 3))
    (i : Fin 6) : monomials x y i ∈ LSpace (Finsupp.single P (poleOrder i)) := by
  fin_cases i
  · change (1 : F) ∈ LSpace (Finsupp.single P 0)
    rw [Finsupp.single_zero]
    exact one_mem_lSpace_zero
  · exact hx
  · exact hy
  · change x ^ 2 ∈ LSpace (Finsupp.single P 4)
    rw [sq]
    exact product_bound hx hx
  · change x * y ∈ LSpace (Finsupp.single P 5)
    exact product_bound (m := 2) (n := 3) hx hy
  · change x ^ 3 ∈ LSpace (Finsupp.single P 6)
    rw [pow_succ, sq]
    exact product_bound (product_bound hx hx) hx

theorem independent_monomials (P : Place K F) {x y : F}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ∈ LSpace (Finsupp.single P 2)) (hy : y ∈ LSpace (Finsupp.single P 3))
    (ox : P.ord x = -2) (oy : P.ord y = -3) :
    LinearIndependent K (monomials x y) := by
  apply independent_of_orders P _ poleOrder poleOrder_strict (monomials_mem P hx hy)
  · intro i
    fin_cases i <;> simp [monomials, hx0, hy0]
  · intro i
    fin_cases i
    · exact P.ord_one
    · exact ox
    · exact oy
    · change P.ord (x ^ 2) = -4
      rw [sq, P.ord_mul hx0 hx0, ox]
      norm_num
    · change P.ord (x * y) = -5
      rw [P.ord_mul hx0 hy0, ox, oy]
      norm_num
    · change P.ord (x ^ 3) = -6
      rw [pow_succ, P.ord_mul (pow_ne_zero _ hx0) hx0, sq, P.ord_mul hx0 hx0, ox]
      norm_num

theorem span_monomials (P : Place K F) {x y : F}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ∈ LSpace (Finsupp.single P 2)) (hy : y ∈ LSpace (Finsupp.single P 3))
    (ox : P.ord x = -2) (oy : P.ord y = -3) (hell : ell (Finsupp.single P 6) = 6) :
    Submodule.span K (Set.range (monomials x y)) = LSpace (Finsupp.single P 6) := by
  let _ : FiniteDimensional K (LSpace (Finsupp.single P 6)) :=
    Module.finite_of_finrank_pos (by change 0 < ell (Finsupp.single P 6); omega)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply raise_bound (monomials_mem P hx hy i)
    unfold poleOrder
    split_ifs <;> omega
  · rw [finrank_span_eq_card (independent_monomials P hx0 hy0 hx hy ox oy),
      Fintype.card_fin]
    exact hell.symm

theorem expand_square (P : Place K F) {x y : F}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ∈ LSpace (Finsupp.single P 2)) (hy : y ∈ LSpace (Finsupp.single P 3))
    (ox : P.ord x = -2) (oy : P.ord y = -3) (hell : ell (Finsupp.single P 6) = 6) :
    ∃ c : Fin 6 → K, c 5 ≠ 0 ∧ (∑ i, c i • monomials x y i) = y ^ 2 := by
  have hy₂ : y ^ 2 ∈ Submodule.span K (Set.range (monomials x y)) := by
    rw [span_monomials P hx0 hy0 hx hy ox oy hell, sq]
    exact product_bound hy hy
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy₂
  refine ⟨c, ?_, e⟩
  intro hc
  have ord : P.ord (y ^ 2) = -6 := by
    rw [sq, P.ord_mul hy0 hy0, oy]
    norm_num
  apply not_lower (m := 6) (pow_ne_zero 2 hy0) ord
  rw [← e]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : i = 5
  · simp [hi, hc]
  apply Submodule.smul_mem
  apply raise_bound (monomials_mem P hx hy i)
  unfold poleOrder
  split_ifs <;> omega

/-- Multiplication of both coordinates by the cubic coefficient makes
the new cubic monic over the original constant field. -/
def equation (c : Fin 6 → K) : WeierstrassCurve K :=
  ⟨-c 4, c 3, -(c 5 * c 2), c 5 * c 1, c 5 ^ 2 * c 0⟩

theorem scaled_equation {x y : F} (c : Fin 6 → K)
    (e : (∑ i, c i • monomials x y i) = y ^ 2) :
    ((equation c).baseChange F).toAffine.Equation
      (algebraMap K F (c 5) * x) (algebraMap K F (c 5) * y) := by
  have sum : y ^ 2 = algebraMap K F (c 0) + algebraMap K F (c 1) * x +
      algebraMap K F (c 2) * y + algebraMap K F (c 3) * x ^ 2 +
      algebraMap K F (c 4) * (x * y) + algebraMap K F (c 5) * x ^ 3 := by
    simpa [Fin.sum_univ_succ, monomials, Algebra.smul_def, add_assoc] using e.symm
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [equation, WeierstrassCurve.baseChange, WeierstrassCurve.map,
    map_neg, map_mul, map_pow]
  linear_combination (algebraMap K F (c 5)) ^ 2 * sum

theorem scaled_generators {x y : F} {c : K} (hc : c ≠ 0)
    (gen : IntermediateField.adjoin K ({x, y} : Set F) = ⊤) :
    IntermediateField.adjoin K ({algebraMap K F c * x, algebraMap K F c * y} : Set F) = ⊤ := by
  let S := IntermediateField.adjoin K ({algebraMap K F c * x, algebraMap K F c * y} : Set F)
  have hn : algebraMap K F c ≠ 0 := by
    intro h
    apply hc
    apply (algebraMap K F).injective
    rwa [map_zero]
  have recover (z : F) (hz : algebraMap K F c * z ∈ S) : z ∈ S := by
    have h := S.div_mem hz (S.algebraMap_mem c)
    rwa [mul_div_cancel_left₀ z hn] at h
  change S = ⊤
  apply top_unique
  rw [← gen]
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  apply recover
  apply IntermediateField.subset_adjoin
  rcases Set.mem_insert_iff.mp hz with rfl | hy
  · exact Set.mem_insert _ _
  · rw [Set.mem_singleton_iff.mp hy]
    simp

theorem exists_model (P : Place K F) {x y : F}
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx : x ∈ LSpace (Finsupp.single P 2)) (hy : y ∈ LSpace (Finsupp.single P 3))
    (ox : P.ord x = -2) (oy : P.ord y = -3) (hell : ell (Finsupp.single P 6) = 6)
    (gen : IntermediateField.adjoin K ({x, y} : Set F) = ⊤) :
    ∃ (W : WeierstrassCurve K) (X Y : F), (W.baseChange F).toAffine.Equation X Y ∧
      IntermediateField.adjoin K ({X, Y} : Set F) = ⊤ := by
  obtain ⟨c, hc, e⟩ := expand_square P hx0 hy0 hx hy ox oy hell
  exact ⟨equation c, _, _, scaled_equation c e, scaled_generators hc gen⟩

end Q476.CurveWeierstrassRelation
