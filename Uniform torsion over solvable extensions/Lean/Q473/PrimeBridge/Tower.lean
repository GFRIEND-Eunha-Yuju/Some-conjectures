import Q473.DepthBridge.Primary

/-! Compatible additive coordinates on the positive torsion layers. -/
namespace Q473.PrimeBridge

open Q473.DepthBridge

structure LayerCoordinates (p : ℕ) (N X : Type*) [AddCommGroup X] where
  coord : ∀ n : ℕ, 0 < n → (killedBy X p n ≃+ (N → ZMod (p ^ n)))
  compatible : ∀ (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n)
      (x : killedBy X p n) (y : killedBy X p m),
      (p ^ (n-m)) • (x : X) = (y : X) → ∀ a : N,
      ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (coord n (lt_of_lt_of_le hm hmn) x a) = coord m hm y a

end Q473.PrimeBridge
