import Q476.CurveBivariateHeight

namespace Q476.CurveBivariate

open Height Q476.CurveBivariateHeight

variable {L : Type*} [Field L] [Algebra ℚ L] {D N : ℕ}

def Accurate (code : L → ℕ) : Prop :=
  ∀ (E : IntermediateField ℚ L) (finite : FiniteDimensional ℚ E),
    letI : NumberField E := CurveFieldDescent.numberField E finite
    ∀ x : E, logHeight₁ x / (totalWeight E : ℝ) ≤ (code (x : L) : ℝ) ∧
      (code (x : L) : ℝ) ≤ logHeight₁ x / (totalWeight E : ℝ) + 4

def cost (code : L → ℕ) (p q : Table L D N) : ℕ :=
  D * (N + 1) + ∑ j, code (coefficients p q j)

private theorem grow {w a b u v m n B : ℝ}
    (hw : 0 < w) (ha : 0 ≤ a) (hm : m ≤ n) (hn : 1 ≤ n)
    (high : B + 12 < u) (pos : 0 ≤ B)
    (source : u ≤ a / w + 4) (dest : b / w ≤ v)
    (bound : 4*n*a ≤ w*B + (m*a + n*b)) : u < v := by
  by_contra! h
  have h₁ : (u-4)*w ≤ a := (le_div_iff₀ hw).mp (by linarith)
  have h₂ := (div_le_iff₀ hw).mp (dest.trans h)
  have h₃ : w*B < n*((2*u-12)*w) := by
    have h₄ : w*B < (2*u-12)*w := by
      rw [mul_comm w]
      exact mul_lt_mul_of_pos_right (by linarith) hw
    exact h₄.trans_le (le_mul_of_one_le_left
      ((mul_nonneg hw.le pos).trans h₄.le) hn)
  have h₄ : 0 ≤ n := zero_le_one.trans hn
  linarith only [bound, h₃, mul_le_mul_of_nonneg_right hm ha,
    mul_le_mul_of_nonneg_left h₁ h₄, mul_le_mul_of_nonneg_left h₂ h₄]

private theorem estimate {K : Type*} [Field K] [NumberField K]
    (c : K → ℕ)
    (precise : ∀ x, logHeight₁ x / (totalWeight K : ℝ) ≤ (c x : ℝ) ∧
      (c x : ℝ) ≤ logHeight₁ x / (totalWeight K : ℝ) + 4)
    (p q : Table K D N) (slope : 4*D + 16 ≤ N)
    (x y : K) (valid : Valid p q x y)
    (high : cost c p q + 12 < c x) : c x < c y := by
  have hw : 0 < (totalWeight K : ℝ) := by exact_mod_cast NumberField.totalWeight_pos K
  have coeff : (∑ j, logHeight₁ (coefficients p q j)) ≤
      (totalWeight K : ℝ) * ↑(∑ j, c (coefficients p q j)) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm]
    exact (div_le_iff₀ hw).mp (precise _).1
  have size : Real.log (Nat.card (Fin D × Fin (N+1))) ≤ (↑(D * (N+1)) : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    by_cases h : D * (N+1) = 0
    · simp [h]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
  have base := comparison p q x y valid
  have result : (c x : ℝ) < (c y : ℝ) := by
    refine grow (B := (cost c p q : ℝ)) (m := D) (n := N)
      hw (zero_le_logHeight₁ x) (by exact_mod_cast (show D ≤ N by omega))
      (by exact_mod_cast (show 1 ≤ N by omega)) (by exact_mod_cast high)
      (Nat.cast_nonneg _) (precise x).2 (precise y).1 ?_
    rw [cost, Nat.cast_add, mul_add]
    rw [Nat.cast_mul, Nat.cast_ofNat] at base
    exact base.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left size hw.le) coeff)
      le_rfl)
  exact_mod_cast result

omit [Algebra ℚ L] in
private theorem map_eval {K : Type*} [Field K] (f : K →+* L)
    (a : Table K D N) (x y : K) :
    f (eval a x y) = eval (fun j => f (a j)) (f x) (f y) := by
  simp only [eval, map_sum, map_mul, map_pow]

theorem crossing [Algebra.IsAlgebraic ℚ L] (code : L → ℕ) (accurate : Accurate code)
    (p q : Table L D N) (slope : 4*D + 16 ≤ N)
    (x y : L) (valid : Valid p q x y) (high : cost code p q + 12 < code x) :
    code x < code y := by
  classical
  let S := insert x (insert y (Set.range p ∪ Set.range q))
  have finiteS : S.Finite := (((Set.finite_range p).union (Set.finite_range q)).insert y).insert x
  letI : Finite S := finiteS.to_subtype
  let E := IntermediateField.adjoin ℚ S
  have finite : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (S := S)
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).isIntegral)
  have mem : S ⊆ (E : Set L) := IntermediateField.subset_adjoin ℚ S
  let X : E := ⟨x,mem (Or.inl rfl)⟩
  let Y : E := ⟨y,mem (Or.inr (Or.inl rfl))⟩
  let P : Table E D N := fun j => ⟨p j,mem (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)))⟩
  let Q : Table E D N := fun j => ⟨q j,mem (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩)))⟩
  let f : E →+* L := algebraMap E L
  have hp : f (eval P X Y) = eval p x y := map_eval f P X Y
  have hq : f (eval Q X Y) = eval q x y := map_eval f Q X Y
  have ok : Valid P Q X Y := by
    constructor
    · intro zero
      exact valid.1 (by rw [← hq, zero, map_zero])
    · apply f.injective
      rw [map_mul, map_pow, hp, hq]
      exact valid.2
  have cost_eq : cost (fun z : E => code z) P Q = cost code p q := by
    unfold cost
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold coefficients
    split <;> rfl
  letI : NumberField E := CurveFieldDescent.numberField E finite
  apply estimate (fun z : E => code z) (accurate E finite) P Q slope X Y ok
  rw [cost_eq]
  exact high

end Q476.CurveBivariate
