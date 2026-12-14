import Q475.DenominatorBase

namespace Q475

/-- If the stabilizer annihilates a spanning set of character differences,
each of its coordinates is a root of unity of bounded order. -/
theorem stabilizer_finite_full {n : ℕ} (V : Set (Point n)) (B : Finset (ExpBlock n))
    (hfull : Submodule.span ℚ (blockDifferences B) = ⊤)
    (h : ∀ z ∈ pureStabilizer V, ∀ b ∈ B, ∀ u ∈ b.support, ∀ w ∈ b.support,
      character u z = character w z) : (pureStabilizer V).Finite := by
  classical
  have hspan (v : Fin n → ℚ) (hv : v ∈ Submodule.span ℚ (blockDifferences B)) :
      ∃ N : ℕ, 0 < N ∧ ∃ u : Fin n → ℤ, (∀ i, (u i : ℚ) = (N : ℚ) * v i) ∧
        ∀ z ∈ pureStabilizer V, character u z = 1 := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, u, hu, w, hw, rfl⟩ := hx
      refine ⟨1, one_pos, u - w, by simp, ?_⟩
      intro z hz
      have hwz : character w z ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hz.1 i)
      have he : character (u - w) z = character u z / character w z := by
        simp only [character, Pi.sub_apply, zpow_sub₀ (hz.1 _), Finset.prod_div_distrib]
      rw [he, h z hz b hb u hu w hw, div_self hwz]
    | zero => exact ⟨1, one_pos, 0, by simp, by simp [character]⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨M, hM, u, hu, hzu⟩ := ihx
      obtain ⟨N, hN, w, hw, hzw⟩ := ihy
      refine ⟨M * N, mul_pos hM hN, fun i => u i * (N : ℤ) + w i * (M : ℤ), ?_, ?_⟩
      · intro i
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
          Pi.add_apply, hu, hw]
        ring
      · intro z hz
        simp only [character, zpow_add₀ (hz.1 _), zpow_mul, Finset.prod_mul_distrib,
          Finset.prod_zpow]
        change character u z ^ (N : ℤ) * character w z ^ (M : ℤ) = 1
        rw [hzu z hz, hzw z hz, one_zpow, one_zpow, one_mul]
    | smul q x _ ih =>
      obtain ⟨N, hN, u, hu, hzu⟩ := ih
      refine ⟨q.den * N, mul_pos q.den_pos hN, fun i => u i * q.num, ?_, ?_⟩
      · intro i
        have hq : q * (q.den : ℚ) = q.num :=
          (eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (Rat.num_div_den q).symm
        rw [Int.cast_mul, hu, ← hq, Nat.cast_mul, Pi.smul_apply, smul_eq_mul]
        ring
      · intro z hz
        simp only [character, zpow_mul, Finset.prod_zpow]
        change character u z ^ q.num = 1
        rw [hzu z hz, one_zpow]
  have hcoord (i : Fin n) : ∃ N : ℕ, 0 < N ∧ ∀ z ∈ pureStabilizer V, z i ^ N = 1 := by
    obtain ⟨N, hN, u, hu, hzu⟩ := hspan (fun k => if k = i then 1 else 0)
      (by rw [hfull]; trivial)
    refine ⟨N, hN, ?_⟩
    intro z hz
    have he := hzu z hz
    unfold character at he
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)] at he
    · have hi : u i = (N : ℤ) := by
        have hi' : (u i : ℚ) = N := by simpa using hu i
        exact_mod_cast hi'
      simpa only [hi, zpow_natCast] using he
    · intro k _ hki
      have hk : u k = 0 := by
        have hk' : (u k : ℚ) = 0 := by simpa [hki] using hu k
        exact_mod_cast hk'
      rw [hk, zpow_zero]
  choose N hN using hcoord
  let f : pureStabilizer V → ∀ i : Fin n, ↥(Polynomial.nthRootsFinset (N i) (1 : ℂ)) :=
    fun z i => ⟨z.val i, (Polynomial.mem_nthRootsFinset (hN i).1 (1 : ℂ)).mpr
      ((hN i).2 z.val z.property)⟩
  apply Set.finite_coe_iff.mp
  refine Finite.of_injective f ?_
  intro z w he
  exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))

end Q475
