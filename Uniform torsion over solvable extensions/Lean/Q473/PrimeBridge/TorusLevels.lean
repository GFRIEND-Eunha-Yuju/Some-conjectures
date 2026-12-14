import Q473.PrimeBridge.Tower
import Q473.Variety.Compatible

namespace Q473.PrimeBridge

open Q473.DepthBridge Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K)
    (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (p : ℕ) [Fact p.Prime]

/-- One complex torus identification gives compatible coordinates at all
positive prime-power levels on the geometric points. -/
noncomputable def torusLevels : LayerCoordinates p (Fin (2 * A.dim)) A.Points where
  coord n _ := A.divisionEquiv ι e (p ^ n) (pow_pos (Fact.out : p.Prime).pos n)
  compatible := by
    intro m n _ hmn x y hy i
    exact A.divisionEquiv_transition ι e
      (n := p ^ m) (m := p ^ n) (d := p ^ (n - m))
      (pow_pos (Fact.out : p.Prime).pos m) (pow_pos (Fact.out : p.Prime).pos n)
      (pow_pos (Fact.out : p.Prime).pos (n - m)) (pow_dvd_pow p hmn)
      (by rw [← pow_add, Nat.sub_add_cancel hmn]) x y hy i

theorem torusLevels_coord (n : ℕ) (hn : 0 < n)
    (x : killedBy A.Points p n) (i : Fin (2 * A.dim)) :
    (torusLevels A ι e p).coord n hn x i =
      A.divisionEquiv ι e (p ^ n) (pow_pos (Fact.out : p.Prime).pos n) x i := rfl

end Q473.PrimeBridge
