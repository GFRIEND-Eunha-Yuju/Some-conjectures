import Q473.Variety.Character

/-! Integral matrices for continuous homomorphisms between real tori. -/

namespace Q473.ModelBridge

variable {d e f : ℕ}

/-- Restriction to each source circle and projection to each target circle
give the entries of the rectangular matrix. -/
theorem continuous_torus_matrix_rect
    (F : (Fin d → Additive Circle) →+ (Fin e → Additive Circle)) (hF : Continuous F) :
    ∃ M : Matrix (Fin e) (Fin d) ℤ, ∀ x a, F x a = ∑ b, M a b • x b := by
  have hentry (a : Fin e) (b : Fin d) :
      ∃ z : ℤ, ∀ t : Additive Circle, F (Pi.single b t) a = z • t := by
    let χ : Additive Circle →+ Additive Circle :=
      { toFun := fun t => F (Pi.single b t) a
        map_zero' := by simp
        map_add' := by
          intro s t
          have hs : (Pi.single b (s + t) : Fin d → Additive Circle) =
              Pi.single b s + Pi.single b t := by
            funext i
            by_cases hi : i = b <;> simp [hi]
          rw [hs, map_add, Pi.add_apply] }
    have hb : Continuous (fun t : Additive Circle => (Pi.single b t : Fin d → Additive Circle)) := by
      apply continuous_pi
      intro i
      by_cases hi : i = b
      · simp only [Pi.single_apply, ite_eq_left hi]
        exact continuous_id
      · simp only [Pi.single_apply, ite_eq_right hi]
        exact continuous_const
    exact Variety.circle_character χ ((continuous_apply a).comp (hF.comp hb))
  choose z hz using hentry
  refine ⟨Matrix.of z, ?_⟩
  intro x a
  have hx : (∑ b, (Pi.single b (x b) : Fin d → Additive Circle)) = x := by
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  calc
    F x a = F (∑ b, Pi.single b (x b)) a := by rw [hx]
    _ = ∑ b, F (Pi.single b (x b)) a := by rw [map_sum, Finset.sum_apply]
    _ = ∑ b, (Matrix.of z) a b • x b := Finset.sum_congr rfl fun b _ => hz a b (x b)

/-- A root of unity of order greater than the absolute difference
distinguishes any two different integer powers. -/
private theorem circle_zsmul_ext {a b : ℤ}
    (h : ∀ z : Additive Circle, a • z = b • z) : a = b := by
  by_contra hne
  let n := (a - b).natAbs + 1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  let χ : ZMod n →+ Additive Circle :=
    { toFun := fun x => Additive.ofMul (ZMod.toCircle x)
      map_zero' := (ZMod.toCircle (N := n)).map_zero_eq_one
      map_add' := fun x y => ZMod.toCircle.map_add_eq_mul x y }
  have hinj : Function.Injective χ := by
    intro x y he
    exact ZMod.injective_toCircle (congrArg Additive.toMul he)
  have hab : a • (1 : ZMod n) = b • (1 : ZMod n) := by
    apply hinj
    rw [map_zsmul, map_zsmul, h]
  have hz : ((a - b : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    simpa only [zsmul_eq_mul, mul_one] using hab
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz
  have hd : n ∣ (a - b).natAbs := by
    refine ⟨k.natAbs, ?_⟩
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.not_succ_le_self _) (Nat.le_of_dvd
    (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hd)

theorem torus_matrix_ext_rect (M N : Matrix (Fin e) (Fin d) ℤ)
    (h : ∀ (x : Fin d → Additive Circle) a,
      (∑ b, M a b • x b) = ∑ b, N a b • x b) : M = N := by
  apply Matrix.ext
  intro a b
  apply circle_zsmul_ext
  intro z
  simpa [Pi.single_apply, smul_ite] using h (Pi.single b z) a

theorem torus_matrix_unique_rect (F : (Fin d → Additive Circle) →+ (Fin e → Additive Circle))
    (M N : Matrix (Fin e) (Fin d) ℤ)
    (hM : ∀ x a, F x a = ∑ b, M a b • x b)
    (hN : ∀ x a, F x a = ∑ b, N a b • x b) : M = N :=
  torus_matrix_ext_rect M N fun x a => (hM x a).symm.trans (hN x a)

theorem integral_matrix_sum_mul_rect (M : Matrix (Fin f) (Fin e) ℤ)
    (N : Matrix (Fin e) (Fin d) ℤ) (x : Fin d → Additive Circle) (i : Fin f) :
    (∑ j, (M * N) i j • x j) = ∑ j, M i j • (∑ k, N j k • x k) := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem integral_matrix_sum_one_rect (x : Fin d → Additive Circle) (i : Fin d) :
    (∑ j, (1 : Matrix (Fin d) (Fin d) ℤ) i j • x j) = x i := by
  simp [Matrix.one_apply, ite_smul]

end Q473.ModelBridge
