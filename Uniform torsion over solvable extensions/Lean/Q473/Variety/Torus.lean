import Q473.Main.Fixed

/-! The division bound for any group admitting an injection into a compact real torus. -/

noncomputable section
namespace Q473.Variety

open Q473.Main

theorem division_card_of_torus {P : Type*} [AddCommGroup P] (d : ℕ)
    (e : P →+ (Fin d → Additive Circle)) (he : Function.Injective e)
    (n : ℕ) (hn : 0 < n) :
    Finite ↥(division P n) ∧ Nat.card ↥(division P n) ≤ n ^ d := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let send : ↥(division P n) → Fin d → rootsOfUnity n ℂ := fun x j =>
    ⟨Circle.toUnits (e x.val j).toMul, by
      have hz : n • (e x.val j) = 0 := by
        have h : n • e x.val = 0 := by
          rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]
        exact congrFun h j
      have hp : (e x.val j).toMul ^ n = 1 := hz
      change (Circle.toUnits (e x.val j).toMul) ^ n = 1
      rw [← map_pow, hp, map_one]⟩
  have hi : Function.Injective send := by
    intro x y h
    apply Subtype.ext
    apply he
    funext j
    change (e x.val j).toMul = (e y.val j).toMul
    apply Circle.ext
    exact congrArg (fun z : rootsOfUnity n ℂ => (z.val : ℂ)) (congrFun h j)
  refine ⟨Finite.of_injective send hi, (Nat.card_le_card_of_injective send hi).trans ?_⟩
  rw [Nat.card_fun, Nat.card_fin]
  exact Nat.pow_le_pow_left (card_rootsOfUnity ℂ n) d

end Q473.Variety
