import Q476.CurveMobius

/-! Executable projective normal form from one supplied characteristic root. -/

namespace Q476.CurveMobiusData

open Matrix
open Q476.CurveMobius

inductive Form (K : Type*) where
  | identity
  | translation
  | scaling (a : K)

variable {K : Type*} [Field K]

def Form.step : Form K → Option K → Option K
  | .identity => id
  | .translation => CurveLinear.translate
  | .scaling a => CurveLinear.scale a

def Form.Valid : Form K → Prop
  | .identity => True
  | .translation => True
  | .scaling a => a ≠ 0 ∧ a ≠ 1

structure Data (K : Type*) where
  C : Matrix (Fin 2) (Fin 2) K
  form : Form K

def Data.Valid (D : Data K) (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  D.C.det ≠ 0 ∧ D.form.Valid ∧ Function.Semiconj (act D.C) D.form.step (act M)

def Data.Cinv (D : Data K) : Matrix (Fin 2) (Fin 2) K :=
  (D.C 0 0 * D.C 1 1 - D.C 0 1 * D.C 1 0)⁻¹ •
    !![D.C 1 1, -D.C 0 1; -D.C 1 0, D.C 0 0]

theorem Data.Cinv_eq (D : Data K) : D.Cinv = D.C⁻¹ := by
  unfold Data.Cinv
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.det_fin_two, Matrix.adjugate_fin_two]

variable {M : Matrix (Fin 2) (Fin 2) K} {D : Data K}

theorem Data.Valid.inverse_mul (h : D.Valid M) : D.Cinv * D.C = 1 := by
  rw [D.Cinv_eq, D.C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.1)]

theorem Data.Valid.mul_inverse (h : D.Valid M) : D.C * D.Cinv = 1 := by
  rw [D.Cinv_eq, D.C.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.1)]

theorem Data.Valid.inverse_det (h : D.Valid M) : D.Cinv.det ≠ 0 := by
  intro hz
  have e := congrArg Matrix.det h.mul_inverse
  rw [Matrix.det_mul, hz, mul_zero, Matrix.det_one] at e
  exact zero_ne_one e

def Data.pull (C : Matrix (Fin 2) (Fin 2) K) (D : Data K) : Data K :=
  ⟨C * D.C, D.form⟩

theorem pull_valid {N C : Matrix (Fin 2) (Fin 2) K} (hc : C.det ≠ 0)
    (hn : N.det ≠ 0) (e : M * C = C * N) (h : D.Valid N) :
    (Data.pull C D).Valid M := by
  refine ⟨?_, h.2.1, ?_⟩
  · change (C * D.C).det ≠ 0
    rw [Matrix.det_mul]
    exact mul_ne_zero hc h.1
  · change Function.Semiconj (act (C * D.C)) D.form.step (act M)
    intro z
    rw [act_mul _ _ h.1, act_mul _ _ h.1, h.2.2 z, ← act_mul _ _ hn,
      ← e, act_mul _ _ hc]

theorem direct_valid {N C : Matrix (Fin 2) (Fin 2) K} {tag : Form K}
    (hc : C.det ≠ 0) (hn : N.det ≠ 0) (e : M * C = C * N)
    (valid : tag.Valid) (step : ∀ z, act N z = tag.step z) :
    (Data.mk C tag).Valid M := by
  refine ⟨hc, valid, ?_⟩
  change Function.Semiconj (act C) tag.step (act M)
  intro z
  rw [← step, ← act_mul _ _ hn, ← e, act_mul _ _ hc]

variable [DecidableEq K]

def evaluate (M : Matrix (Fin 2) (Fin 2) K) (z : Option K) : Option K :=
  let v := M *ᵥ coordinates z
  if v 1 = 0 then none else some (v 0 / v 1)

theorem evaluate_eq_act (M : Matrix (Fin 2) (Fin 2) K) : evaluate M = act M := by
  funext z
  by_cases h : (M *ᵥ coordinates z) 1 = 0 <;>
    simp only [evaluate, act, project, ite_eq_left, h]

def Data.forward (D : Data K) : Option K → Option K := evaluate D.C

def Data.backward (D : Data K) : Option K → Option K := evaluate D.Cinv

def upperData (a b d : K) : Data K :=
  if a = d then
    if b = 0 then ⟨1, .identity⟩ else ⟨!![b, 0; 0, d], .translation⟩
  else ⟨!![1, b; 0, d - a], .scaling (a / d)⟩

def classifyEntries (a b c d μ : K) : Data K :=
  if c = 0 then upperData a b d
  else Data.pull !![μ - d, 1; c, 0] (upperData μ 1 (a + d - μ))

def classify (M : Matrix (Fin 2) (Fin 2) K) (μ : K) : Data K :=
  classifyEntries (M 0 0) (M 0 1) (M 1 0) (M 1 1) μ

theorem upperData_valid (a b d : K) (ha : a ≠ 0) (hd : d ≠ 0) :
    (upperData a b d).Valid !![a, b; 0, d] := by
  unfold upperData
  by_cases same : a = d
  · subst a
    rw [ite_eq_left rfl]
    by_cases hb : b = 0
    · subst b
      rw [ite_eq_left rfl]
      refine ⟨by simp, True.intro, ?_⟩
      change Function.Semiconj (act (1 : Matrix (Fin 2) (Fin 2) K)) id
        (act !![d, 0; 0, d])
      intro z
      rw [act_one, act_one, act_upper _ _ _ hd]
      cases z <;> simp [hd]
    rw [ite_eq_right hb]
    apply direct_valid (N := !![d, d; 0, d])
    · simp [Matrix.det_fin_two, hb, hd]
    · simp [Matrix.det_fin_two, hd]
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp [mul_comm]
    · exact True.intro
    · intro z
      rw [act_upper _ _ _ hd]
      cases z <;> simp [Form.step, CurveLinear.translate, add_div, hd]
  · rw [ite_eq_right same]
    apply direct_valid (N := !![a, 0; 0, d])
    · simp [Matrix.det_fin_two, sub_ne_zero.mpr (Ne.symm same)]
    · simp [Matrix.det_fin_two, ha, hd]
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have e : a * b + b * (d - a) = b * d := by ring
      simp [e, mul_comm d (d - a)]
    · exact ⟨div_ne_zero ha hd, mt (div_eq_one_iff_eq hd).mp same⟩
    · intro z
      rw [act_upper _ _ _ hd]
      cases z <;> simp [Form.step, CurveLinear.scale, div_mul_eq_mul_div]

theorem classifyEntries_valid (a b c d μ : K) (invertible : a * d - b * c ≠ 0)
    (root : μ ^ 2 - (a + d) * μ + (a * d - b * c) = 0) :
    (classifyEntries a b c d μ).Valid !![a, b; c, d] := by
  unfold classifyEntries
  by_cases hc : c = 0
  · subst c
    rw [ite_eq_left rfl]
    have had : a * d ≠ 0 := by simpa using invertible
    exact upperData_valid a b d (left_ne_zero_of_mul had) (right_ne_zero_of_mul had)
  rw [ite_eq_right hc]
  have prod_eq : μ * (a + d - μ) = a * d - b * c := by linear_combination -root
  have prod_ne : μ * (a + d - μ) ≠ 0 := by rw [prod_eq]; exact invertible
  apply pull_valid (N := !![μ, 1; 0, a + d - μ])
  · simp [Matrix.det_fin_two, hc]
  · simpa [Matrix.det_fin_two] using prod_ne
  · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    have e : a * (μ - d) + b * c = (μ - d) * μ := by linear_combination -root
    have e' : c * (μ - d) + d * c = c * μ := by ring
    have e'' : μ - d + (a + d - μ) = a := by ring
    simp [e, e', e'']
  · exact upperData_valid μ 1 (a + d - μ) (left_ne_zero_of_mul prod_ne)
      (right_ne_zero_of_mul prod_ne)

theorem classify_valid (M : Matrix (Fin 2) (Fin 2) K) (μ : K) (hM : M.det ≠ 0)
    (root : M.charpoly.eval μ = 0) : (classify M μ).Valid M := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at root
  rw [Matrix.det_fin_two] at hM
  have entries : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have checked := classifyEntries_valid _ _ _ _ μ hM (by simpa using root)
  rw [← entries] at checked
  exact checked

theorem Data.Valid.forward_backward (h : D.Valid M) (z : Option K) :
    D.forward (D.backward z) = z := by
  unfold Data.forward Data.backward
  rw [evaluate_eq_act, evaluate_eq_act, ← act_mul _ _ h.inverse_det, h.mul_inverse, act_one]

theorem Data.Valid.backward_forward (h : D.Valid M) (z : Option K) :
    D.backward (D.forward z) = z := by
  unfold Data.forward Data.backward
  rw [evaluate_eq_act, evaluate_eq_act, ← act_mul _ _ h.1, h.inverse_mul, act_one]

theorem Data.Valid.semiconj (h : D.Valid M) :
    Function.Semiconj D.forward D.form.step (evaluate M) := by
  unfold Data.forward
  rw [evaluate_eq_act, evaluate_eq_act]
  exact h.2.2

theorem Data.Valid.backward_semiconj (h : D.Valid M) :
    Function.Semiconj D.backward (evaluate M) D.form.step := by
  have inj : Function.Injective D.forward :=
    Function.LeftInverse.injective (g := D.backward) h.backward_forward
  intro z
  apply inj
  rw [h.forward_backward, h.semiconj _, h.forward_backward]

theorem Data.Valid.hit_iff (h : D.Valid M) (z : Option K) (targets : Finset (Option K))
    (n : ℕ) : (evaluate M)^[n] z ∈ targets ↔
      D.form.step^[n] (D.backward z) ∈ targets.image D.backward := by
  have inj : Function.Injective D.backward :=
    Function.LeftInverse.injective (g := D.forward) h.forward_backward
  rw [← h.backward_semiconj.iterate_right n z, Finset.mem_image]
  constructor
  · exact fun hz => ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, eq⟩
    exact inj eq ▸ hx

end Q476.CurveMobiusData
