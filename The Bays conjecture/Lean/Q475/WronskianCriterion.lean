import Mathlib

namespace Q475

open Matrix

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Rows start at derivative order zero. -/
noncomputable def wronskianMatrix (D : Derivation K F F) {n : ℕ} (x : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => D^[i.val] (x j)

/-- The first coefficient determines a relation through order n−1 when the
trailing columns form an invertible matrix. -/
private theorem wronskian_tail (D : Derivation K F F) {n : ℕ} (x : Fin (n+1) → F)
    (ht : (wronskianMatrix D (fun j : Fin n => x j.succ)).det ≠ 0)
    (a : Fin (n+1) → F) (h0 : a 0 = 0)
    (hrow : ∀ i : Fin n, ∑ j, D^[i.val] (x j) * a j = 0) : a = 0 := by
  have ha : (fun j : Fin n => a j.succ) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero ht
    rw [Matrix.mulVec_zero]
    funext i
    have h := hrow i
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    exact h
  funext j
  refine Fin.cases h0 (fun k => ?_) j
  exact congrFun ha k

/-- Any relation over constants survives each application of the derivation. -/
theorem iterate_constant_relation (D : Derivation K F F) {ι : Type*} [Fintype ι]
    (x : ι → F) (c : ι → K) (he : ∑ i, c i • x i = 0) (r : ℕ) :
    ∑ i, D^[r] (x i) * algebraMap K F (c i) = 0 := by
  induction r with
  | zero =>
    simpa only [Function.iterate_zero_apply, Algebra.smul_def, mul_comm] using he
  | succ r ih =>
    have h := congrArg D ih
    simp only [map_sum, Derivation.leibniz, Derivation.map_algebraMap,
      smul_eq_mul, mul_zero, zero_add, map_zero] at h
    simpa only [Function.iterate_succ_apply', mul_comm] using h

/-- Normalising a kernel vector to have initial coordinate one makes its
derivative vanish by the inductive hypothesis on the remaining columns. -/
theorem wronskian_det_ne_zero (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    {n : ℕ} (x : Fin n → F) (hx : LinearIndependent K x) :
    (wronskianMatrix D x).det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : (wronskianMatrix D (fun j : Fin n => x j.succ)).det ≠ 0 :=
      ih _ (hx.comp Fin.succ (Fin.succ_injective n))
    intro hdet
    obtain ⟨a, hne, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hrow (i : Fin (n+1)) : ∑ j, D^[i.val] (x j) * a j = 0 := congrFun hker i
    have ha : a 0 ≠ 0 := fun h =>
      hne (wronskian_tail D x ht a h (fun i => hrow i.castSucc))
    let b := fun j => a j / a 0
    have hb : b 0 = 1 := div_self ha
    have hrel (i : Fin (n+1)) : ∑ j, D^[i.val] (x j) * b j = 0 := by
      simp only [b, ← mul_div_assoc, ← Finset.sum_div, hrow, zero_div]
    have hdiff : (fun j => D (b j)) = 0 := by
      refine wronskian_tail D x ht _ (by rw [hb, D.map_one_eq_zero]) ?_
      intro i
      have h := congrArg D (hrel i.castSucc)
      simp only [map_sum, Derivation.leibniz, Fin.val_castSucc, smul_eq_mul,
        Finset.sum_add_distrib, map_zero] at h
      have hn : ∑ j, b j * D (D^[i.val] (x j)) = 0 := by
        simpa only [Fin.val_succ, Function.iterate_succ_apply', mul_comm] using hrel i.succ
      rwa [hn, add_zero] at h
    choose c hc using fun j => hconst (b j) (congrFun hdiff j)
    have hsum : ∑ j, c j • x j = 0 := by
      simpa only [Algebra.smul_def, hc, Fin.val_zero, Function.iterate_zero_apply,
        mul_comm] using hrel 0
    have hz := (Fintype.linearIndependent_iff.mp hx c hsum) 0
    have he := hc 0
    rw [hz, map_zero, hb] at he
    exact zero_ne_one he

/-- In both directions, the constants used for linear relations are K. -/
theorem wronskian_det_ne_zero_iff (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    {n : ℕ} (x : Fin n → F) :
    (wronskianMatrix D x).det ≠ 0 ↔ LinearIndependent K x := by
  refine ⟨fun hdet => Fintype.linearIndependent_iff.mpr ?_, wronskian_det_ne_zero D hconst x⟩
  intro c he
  have hc : (fun j => algebraMap K F (c j)) = 0 := by
    apply Matrix.mulVec_injective_of_det_ne_zero hdet
    rw [Matrix.mulVec_zero]
    funext i
    exact iterate_constant_relation D x c he i.val
  intro j
  exact (algebraMap K F).injective (by rw [map_zero]; exact congrFun hc j)

end Q475
