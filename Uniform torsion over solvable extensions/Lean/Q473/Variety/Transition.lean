import Q473.Variety.Roots

/-! Reduction of standard torsion coordinates agrees with multiplication on a real torus. -/

namespace Q473.Variety

open Q473.Main

/-- Multiplication by the ratio of two levels reduces the standard character. -/
theorem toCircle_castHom_nsmul {n d m : ℕ} [NeZero n] [NeZero m]
    (hd : 0 < d) (hm : m = d * n) (h : n ∣ m) (x : ZMod m) :
    d • Additive.ofMul (ZMod.toCircle x) =
      Additive.ofMul (ZMod.toCircle (ZMod.castHom h (ZMod n) x)) := by
  have hx : ZMod.castHom h (ZMod n) x = (x.val : ZMod n) := by
    simpa only [ZMod.natCast_zmod_val] using
      (map_natCast (ZMod.castHom h (ZMod n)) x.val)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hm' : (m : ℂ) = (d : ℂ) * n := by exact_mod_cast hm
  rw [hx]
  change ZMod.toCircle x ^ d = ZMod.toCircle (x.val : ZMod n)
  apply Circle.ext
  rw [Circle.coe_pow, ZMod.toCircle_apply x, ZMod.toCircle_natCast,
    ← Complex.exp_nat_mul, hm']
  apply congrArg Complex.exp
  field_simp

theorem torusDivisionEquiv_symm_apply (r n : ℕ) (hn : 0 < n) [NeZero n]
    (x : Fin r → ZMod n) (i : Fin r) :
    ((torusDivisionEquiv r n hn).symm x).val i =
      Additive.ofMul (ZMod.toCircle (x i)) := by
  rfl

theorem torusDivisionEquiv_apply_toCircle (r n : ℕ) (hn : 0 < n) [NeZero n]
    (x : ↥(division (Fin r → Additive Circle) n)) (i : Fin r) :
    Additive.ofMul (ZMod.toCircle (torusDivisionEquiv r n hn x i)) = x.val i := by
  rw [← torusDivisionEquiv_symm_apply r n hn, AddEquiv.symm_apply_apply]

/-- The transition from level m to level n is coordinatewise reduction modulo n. -/
theorem torusDivisionEquiv_transition {r n d m : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hm : m = d * n) (h : n ∣ m) (hmpos : 0 < m)
    (x : ↥(division (Fin r → Additive Circle) m))
    (y : ↥(division (Fin r → Additive Circle) n))
    (hy : y.val = d • x.val) (i : Fin r) :
    torusDivisionEquiv r n hn y i =
      ZMod.castHom h (ZMod n) (torusDivisionEquiv r m hmpos x i) := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero m := ⟨hmpos.ne'⟩
  apply ZMod.injective_toCircle
  change Additive.ofMul (ZMod.toCircle (torusDivisionEquiv r n hn y i)) =
    Additive.ofMul (ZMod.toCircle (ZMod.castHom h (ZMod n) (torusDivisionEquiv r m hmpos x i)))
  rw [torusDivisionEquiv_apply_toCircle, ← toCircle_castHom_nsmul hd hm h,
    torusDivisionEquiv_apply_toCircle]
  exact congrFun hy i

end Q473.Variety
