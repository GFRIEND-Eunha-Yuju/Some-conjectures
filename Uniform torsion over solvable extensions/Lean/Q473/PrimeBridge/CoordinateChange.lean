import Q473.PrimeBridge.Tower
import Q473.PrimeBridge.BasisMatrix

/-! The same integral basis change acts compatibly on the entire torsion tower. -/

namespace Q473.PrimeBridge

open Q473.DepthBridge

variable {N M H X : Type} [AddCommGroup H] [AddCommGroup X]
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] {p : ℕ}
    (b : H ≃ₗ[ℤ] (N → ℤ)) (c : H ≃ₗ[ℤ] (M → ℤ))

theorem cast_basisMatrix_inv_mul (R : Type) [CommRing R] :
    (basisMatrix c b).map (Int.castRingHom R) *
      (basisMatrix b c).map (Int.castRingHom R) = 1 := by
  apply Matrix.ext
  intro i j
  have h := congrArg (Int.castRingHom R) (congrFun (congrFun (basisMatrix_inv_mul b c) i) j)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · simpa only [if_pos hij, map_one, Matrix.map_apply, map_sum, map_mul] using h
  · simpa only [if_neg hij, map_zero, Matrix.map_apply, map_sum, map_mul] using h

noncomputable def residueBasisChange (R : Type) [CommRing R] : (N → R) ≃+ (M → R) where
  toFun := ((basisMatrix b c).map (Int.castRingHom R)).mulVec
  invFun := ((basisMatrix c b).map (Int.castRingHom R)).mulVec
  left_inv x := by
    rw [Matrix.mulVec_mulVec, cast_basisMatrix_inv_mul b c R, Matrix.one_mulVec]
  right_inv x := by
    rw [Matrix.mulVec_mulVec, cast_basisMatrix_inv_mul c b R, Matrix.one_mulVec]
  map_add' x y := by rw [Matrix.mulVec_add]

noncomputable def changeCoordinates (E : LayerCoordinates p N X) : LayerCoordinates p M X where
  coord n hn := (E.coord n hn).trans (residueBasisChange b c (ZMod (p ^ n)))
  compatible m n hm hmn x y hxy a := by
    have hcast (z : ℤ) :
        ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (Int.castRingHom (ZMod (p ^ n)) z) =
          Int.castRingHom (ZMod (p ^ m)) z :=
      map_intCast (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))) z
    change ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (∑ j, Int.castRingHom (ZMod (p ^ n)) (basisMatrix b c a j) *
          E.coord n (lt_of_lt_of_le hm hmn) x j) =
      ∑ j, Int.castRingHom (ZMod (p ^ m)) (basisMatrix b c a j) * E.coord m hm y j
    simp only [map_sum, map_mul, hcast, E.compatible m n hm hmn x y hxy]

theorem changeCoordinates_apply (E : LayerCoordinates p N X) (n : ℕ) (hn : 0 < n)
    (x : killedBy X p n) :
    (changeCoordinates b c E).coord n hn x =
      ((basisMatrix b c).map (Int.castRingHom (ZMod (p ^ n)))).mulVec (E.coord n hn x) :=
  rfl

end Q473.PrimeBridge
