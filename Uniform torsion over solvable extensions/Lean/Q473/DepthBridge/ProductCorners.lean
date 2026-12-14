import Q473.Rank.Corner

/-! Product coordinates realize a pair of complementary corners. -/

namespace Q473.DepthBridge

theorem product_corners {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (T : Subring (AddMonoid.End Z)) (E : Z ≃+ (X × Y)) (n : ℕ)
    (f : X →+ Y) (hf : Function.Surjective f) (u : Y →+ X)
    (hu : ∀ x, u (f x) = n • x) (e q q' : ↥T)
    (he : ∀ z, E (e.val z) = ((E z).1, 0))
    (hq : ∀ z, E (q.val z) = (0, f (E z).1))
    (hq' : ∀ z, E (q'.val z) = (u (E z).2, 0)) :
    Q473.Rank.CornerPair e q q' n := by
  have hfu (y : Y) : f (u y) = n • y := by
    obtain ⟨x, rfl⟩ := hf y
    rw [hu, map_nsmul]
  have hc (z : Z) : E (z - e.val z) = (0, (E z).2) := by
    rw [map_sub, he]
    exact Prod.ext (sub_self _) (sub_zero _)
  constructor
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    apply E.injective
    change E (e.val (e.val z)) = E (e.val z)
    rw [he, he]
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    apply E.injective
    change E (q.val (e.val z) - e.val (q.val (e.val z))) = E (q.val z)
    rw [hc, hq, he, hq]
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    apply E.injective
    change E (e.val (q'.val (z - e.val z))) = E (q'.val z)
    rw [he, hq', hc, hq']
  · rw [← nsmul_eq_mul]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    apply E.injective
    change E (q'.val (q.val z)) = E (n • e.val z)
    rw [hq', hq, map_nsmul, he]
    exact Prod.ext (hu _) (smul_zero n).symm
  · rw [← nsmul_eq_mul]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    apply E.injective
    change E (q.val (q'.val z)) = E (n • (z - e.val z))
    rw [hq, hq', map_nsmul, hc]
    exact Prod.ext (smul_zero n).symm (hfu _)

end Q473.DepthBridge
