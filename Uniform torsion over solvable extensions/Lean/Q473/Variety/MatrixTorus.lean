import Q473.Variety.Roots

/-! Integer matrices on a real torus and their action on full division subgroups. -/

noncomputable section
namespace Q473.Variety

open Q473.Main

private def torusCoordinate (n : ℕ) [NeZero n] : ZMod n →+ Additive Circle where
  toFun a := Additive.ofMul (ZMod.toCircle a)
  map_zero' := (ZMod.toCircle (N := n)).map_zero_eq_one
  map_add' a b := ZMod.toCircle.map_add_eq_mul a b

variable {d n : ℕ}

/-- Evaluating the reduced matrix product in one circle coordinate gives
the integral linear combination of the corresponding roots of unity. -/
theorem torusDivisionEquiv_symm_mulVec_apply (hn : 0 < n)
    (M : Matrix (Fin d) (Fin d) ℤ) (x : Fin d → ZMod n) (i : Fin d) :
    ((torusDivisionEquiv d n hn).symm
      ((M.map (Int.castRingHom (ZMod n))).mulVec x)).val i =
      ∑ j, M i j • ((torusDivisionEquiv d n hn).symm x).val j := by
  letI : NeZero n := ⟨hn.ne'⟩
  change torusCoordinate n (∑ j, (M i j : ZMod n) * x j) =
    ∑ j, M i j • torusCoordinate n (x j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul]

/-- In division coordinates the torus action is multiplication by the reduction of M. -/
theorem torusDivisionEquiv_mulVec (hn : 0 < n) (M : Matrix (Fin d) (Fin d) ℤ)
    (x y : ↥(division (Fin d → Additive Circle) n))
    (h : ∀ i, y.val i = ∑ j, M i j • x.val j) :
    torusDivisionEquiv d n hn y =
      (M.map (Int.castRingHom (ZMod n))).mulVec (torusDivisionEquiv d n hn x) := by
  apply (torusDivisionEquiv d n hn).symm.injective
  rw [AddEquiv.symm_apply_apply]
  apply Subtype.ext
  funext i
  rw [torusDivisionEquiv_symm_mulVec_apply, AddEquiv.symm_apply_apply]
  exact h i

/-- Coordinate form of the matrix action on torus division points. -/
theorem torusDivisionEquiv_mulVec_apply (hn : 0 < n) (M : Matrix (Fin d) (Fin d) ℤ)
    (x y : ↥(division (Fin d → Additive Circle) n))
    (h : ∀ i, y.val i = ∑ j, M i j • x.val j) (i : Fin d) :
    torusDivisionEquiv d n hn y i =
      (M.map (Int.castRingHom (ZMod n))).mulVec (torusDivisionEquiv d n hn x) i :=
  congrFun (torusDivisionEquiv_mulVec hn M x y h) i

end Q473.Variety
