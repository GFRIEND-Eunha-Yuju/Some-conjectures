import Q476.CurveLinear

/-!
Normal forms of a fractional linear transformation. We use the two
homogeneous coordinates [x : 1] and [1 : 0] on the projective line.
The splitting field of the characteristic polynomial suffices.
-/

namespace Q476.CurveMobius

open Matrix
open scoped Classical
noncomputable section

variable {K : Type*} [Field K]

def coordinates : Option K → Fin 2 → K
  | none => ![1, 0]
  | some x => ![x, 1]

def project (v : Fin 2 → K) : Option K :=
  if v 1 = 0 then none else some (v 0 / v 1)

def act (M : Matrix (Fin 2) (Fin 2) K) (z : Option K) : Option K :=
  project (M *ᵥ coordinates z)

theorem project_coordinates (z : Option K) : project (coordinates z) = z := by
  cases z <;> simp [coordinates, project]

theorem coordinates_ne_zero (z : Option K) : coordinates z ≠ 0 := by
  intro h
  cases z with
  | none => simpa [coordinates] using congrFun h 0
  | some x => simpa [coordinates] using congrFun h 1

theorem project_smul (v : Fin 2 → K) {c : K} (hc : c ≠ 0) :
    project (c • v) = project v := by
  simp [project, Pi.smul_apply, smul_eq_mul, hc, mul_div_mul_left]

theorem reconstruct {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ v = c • coordinates (project v) := by
  by_cases h : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro hz
      apply hv
      funext i
      fin_cases i <;> simp [hz, h]
    refine ⟨v 0, h0, ?_⟩
    funext i
    fin_cases i <;> simp [project, h, coordinates]
  · refine ⟨v 1, h, ?_⟩
    funext i
    fin_cases i <;> simp [project, h, coordinates, mul_div_cancel₀]

theorem act_mul (M N : Matrix (Fin 2) (Fin 2) K) (hN : N.det ≠ 0) (z : Option K) :
    act (M * N) z = act M (act N z) := by
  have nonzero : N *ᵥ coordinates z ≠ 0 := by
    intro h
    apply coordinates_ne_zero z
    apply Matrix.mulVec_injective_of_isUnit (N.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr hN))
    rw [h, Matrix.mulVec_zero]
  obtain ⟨c, hc, he⟩ := reconstruct nonzero
  change project ((M * N) *ᵥ coordinates z) = project (M *ᵥ coordinates (act N z))
  calc
    _ = project (M *ᵥ (c • coordinates (act N z))) := by
      rw [← Matrix.mulVec_mulVec]
      exact congrArg (fun v => project (M *ᵥ v)) he
    _ = _ := by rw [Matrix.mulVec_smul, project_smul _ hc]

theorem act_one (z : Option K) : act 1 z = z := by
  simp [act, project_coordinates]

theorem act_bijective (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    Function.Bijective (act M) := by
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have inverse : (M⁻¹).det ≠ 0 := by
    intro h
    have hd := congrArg Matrix.det (M.mul_nonsing_inv unit)
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  constructor
  · apply Function.LeftInverse.injective (g := act M⁻¹)
    intro z
    rw [← act_mul _ _ hM, M.nonsing_inv_mul unit, act_one]
  · apply Function.RightInverse.surjective (g := act M⁻¹)
    intro z
    rw [← act_mul _ _ inverse, M.mul_nonsing_inv unit, act_one]

theorem act_upper (a b d : K) (hd : d ≠ 0) (z : Option K) :
    act !![a, b; 0, d] z = z.map (fun x => (a * x + b) / d) := by
  cases z <;>
    simp [act, coordinates, project, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hd]

/-- The matrix of the conjugacy sends normal coordinates to the original ones. -/
def HasNormalForm (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∃ (C : Matrix (Fin 2) (Fin 2) K) (f : Option K → Option K),
    C.det ≠ 0 ∧ Function.Bijective (act C) ∧
    (f = id ∨ f = CurveLinear.translate ∨
      ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ f = CurveLinear.scale a) ∧
    Function.Semiconj (act C) f (act M)

theorem transport {M N C : Matrix (Fin 2) (Fin 2) K} (hc : C.det ≠ 0)
    (hn : N.det ≠ 0) (h : M * C = C * N) (normal : HasNormalForm N) :
    HasNormalForm M := by
  obtain ⟨B, f, hb, _, form, conjugate⟩ := normal
  have hcb : (C * B).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hc hb
  refine ⟨C * B, f, hcb, act_bijective _ hcb, form, ?_⟩
  intro z
  rw [act_mul _ _ hb, act_mul _ _ hb, conjugate z, ← act_mul _ _ hn, ← h, act_mul _ _ hc]

theorem normal_of_action {M : Matrix (Fin 2) (Fin 2) K} {f : Option K → Option K}
    (form : f = id ∨ f = CurveLinear.translate ∨
      ∃ a : K, a ≠ 0 ∧ a ≠ 1 ∧ f = CurveLinear.scale a)
    (h : ∀ z, act M z = f z) : HasNormalForm M := by
  refine ⟨1, f, by simp, act_bijective _ (by simp), form, ?_⟩
  intro z
  rw [act_one, act_one, h]

theorem normal_diagonal (a d : K) (ha : a ≠ 0) (hd : d ≠ 0) :
    HasNormalForm !![a, 0; 0, d] := by
  by_cases same : a = d
  · subst a
    apply normal_of_action (f := id) (Or.inl rfl)
    intro z
    rw [act_upper _ _ _ hd]
    cases z <;> simp [hd]
  · apply normal_of_action (f := CurveLinear.scale (a / d))
      (Or.inr (Or.inr ⟨a / d, div_ne_zero ha hd, mt (div_eq_one_iff_eq hd).mp same, rfl⟩))
    intro z
    rw [act_upper _ _ _ hd]
    cases z <;> simp [CurveLinear.scale, div_mul_eq_mul_div]

theorem upper (a b d : K) (ha : a ≠ 0) (hd : d ≠ 0) :
    HasNormalForm !![a, b; 0, d] := by
  by_cases same : a = d
  · subst a
    by_cases hb : b = 0
    · subst b
      exact normal_diagonal d d hd hd
    apply transport (N := !![d, d; 0, d]) (C := !![b, 0; 0, d])
    · simp [Matrix.det_fin_two, hb, hd]
    · simp [Matrix.det_fin_two, hd]
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      simp [mul_comm]
    · apply normal_of_action (f := CurveLinear.translate) (Or.inr (Or.inl rfl))
      intro z
      rw [act_upper _ _ _ hd]
      cases z <;> simp [CurveLinear.translate, add_div, hd]
  · apply transport (N := !![a, 0; 0, d]) (C := !![1, b; 0, d - a])
    · simp [Matrix.det_fin_two, sub_ne_zero.mpr (Ne.symm same)]
    · simp [Matrix.det_fin_two, ha, hd]
    · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
      have e : a * b + b * (d - a) = b * d := by ring
      simp [e, mul_comm d (d - a)]
    · exact normal_diagonal a d ha hd

/-- A root of the characteristic polynomial suffices, even when it is repeated.
For nonzero lower left entry the first new basis vector is (μ-d,c). -/
theorem normal_of_root_entries (a b c d μ : K) (invertible : a * d - b * c ≠ 0)
    (root : μ ^ 2 - (a + d) * μ + (a * d - b * c) = 0) :
    HasNormalForm !![a, b; c, d] := by
  by_cases hc : c = 0
  · subst c
    have had : a * d ≠ 0 := by simpa using invertible
    exact upper a b d (left_ne_zero_of_mul had) (right_ne_zero_of_mul had)
  have prod_eq : μ * (a + d - μ) = a * d - b * c := by linear_combination -root
  have prod_ne : μ * (a + d - μ) ≠ 0 := by rw [prod_eq]; exact invertible
  apply transport (N := !![μ, 1; 0, a + d - μ]) (C := !![μ - d, 1; c, 0])
  · simp [Matrix.det_fin_two, hc]
  · simpa [Matrix.det_fin_two] using prod_ne
  · rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    have e : a * (μ - d) + b * c = (μ - d) * μ := by linear_combination -root
    have e' : c * (μ - d) + d * c = c * μ := by ring
    have e'' : μ - d + (a + d - μ) = a := by ring
    simp [e, e', e'']
  · exact upper μ 1 (a + d - μ) (left_ne_zero_of_mul prod_ne)
      (right_ne_zero_of_mul prod_ne)

theorem normal_of_root (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0)
    (μ : K) (root : M.charpoly.eval μ = 0) : HasNormalForm M := by
  rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two] at root
  rw [Matrix.det_fin_two] at hM
  have entries : M = !![M 0 0, M 0 1; M 1 0, M 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [entries]
  apply normal_of_root_entries _ _ _ _ μ hM
  simpa using root

theorem normal_of_splits (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0)
    (hsplit : M.charpoly.Splits) : HasNormalForm M := by
  have degree_ne : M.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim]
    norm_num
  obtain ⟨μ, hμ⟩ := hsplit.exists_eval_eq_zero degree_ne
  exact normal_of_root M hM μ hμ

/-- The change of coordinates can be made in the finite splitting field of
the characteristic polynomial of the given matrix. -/
theorem normal_over_finite_extension (M : Matrix (Fin 2) (Fin 2) K) (hM : M.det ≠ 0) :
    FiniteDimensional K M.charpoly.SplittingField ∧
    HasNormalForm (M.map (algebraMap K M.charpoly.SplittingField)) := by
  refine ⟨inferInstance, normal_of_splits _ ?_ ?_⟩
  · rw [Matrix.det_fin_two] at hM
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply, ← map_mul, ← map_sub]
    intro h
    apply hM
    apply (algebraMap K M.charpoly.SplittingField).injective
    rw [map_zero]
    exact h
  · rw [Matrix.charpoly_map]
    exact Polynomial.SplittingField.splits M.charpoly

/-- Pulling the target back by the conjugating bijection preserves every
iterate test, including time zero and visits to the point at infinity. -/
theorem conjugate_hit_iff {M C : Matrix (Fin 2) (Fin 2) K} {f : Option K → Option K}
    (conjugate : Function.Semiconj (act C) f (act M))
    (z : Option K) (targets : Set (Option K)) (n : ℕ) :
    (act M)^[n] (act C z) ∈ targets ↔ f^[n] z ∈ act C ⁻¹' targets := by
  rw [Set.mem_preimage, conjugate.iterate_right n z]

variable {L : Type*} [Field L]

/-- Extending the field commutes with the fractional linear action at all points. -/
theorem extend_action (i : K →+* L) (M : Matrix (Fin 2) (Fin 2) K) :
    Function.Semiconj (Option.map i) (act M) (act (M.map i)) := by
  intro z
  have hcoords : M.map i *ᵥ coordinates (z.map i) =
      fun j => i ((M *ᵥ coordinates z) j) := by
    funext j
    cases z <;> simp [coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  unfold act
  rw [hcoords]
  have hz (x : K) : i x = 0 ↔ x = 0 := by
    rw [← map_zero i, i.injective.eq_iff]
  unfold project
  simp only [hz]
  split_ifs <;> simp only [Option.map_none, Option.map_some, map_div₀]

theorem extend_hit_iff (i : K →+* L) (M : Matrix (Fin 2) (Fin 2) K)
    (z : Option K) (targets : Set (Option K)) (n : ℕ) :
    (act (M.map i))^[n] (z.map i) ∈ Option.map i '' targets ↔
      (act M)^[n] z ∈ targets := by
  have inject : Function.Injective (Option.map i) := by
    intro x y
    cases x <;> cases y <;> simp [i.injective.eq_iff]
  rw [← (extend_action i M).iterate_right n z]
  constructor
  · rintro ⟨x, hx, eq⟩
    exact inject eq ▸ hx
  · exact fun h => ⟨_, h, rfl⟩

end
end Q476.CurveMobius
