import Q473.Rank.Corner

/-! The off-diagonal blocks of an integral corner pair on a product module. -/

namespace Q473.DepthBridge

open Q473.Rank

variable {T R M : Type*} [Ring T] [CommRing R] [AddCommGroup M] [Module R M]
    (ρ : T →+* Module.End R (M × M))

/-- The block from the first factor to the second. -/
def tateForward (x : T) : Module.End R M :=
  (LinearMap.snd R M M).comp ((ρ x).comp (LinearMap.inl R M M))

/-- The block from the second factor to the first. -/
def tateBackward (y : T) : Module.End R M :=
  (LinearMap.fst R M M).comp ((ρ y).comp (LinearMap.inr R M M))

variable {e x y : T} {n : ℕ}

private theorem tate_complement_apply (hproj : ∀ u v, ρ e (u, v) = (u, 0)) (z : M × M) :
    (1 - ρ e) z = (0, z.2) := by
  obtain ⟨u, v⟩ := z
  rw [LinearMap.sub_apply, Module.End.one_apply, hproj]
  apply Prod.ext
  · exact sub_self u
  · exact sub_zero v

theorem tate_forward_apply (hproj : ∀ u v, ρ e (u, v) = (u, 0))
    (h : CornerPair e x y n) (u : M) :
    ρ x (u, 0) = (0, tateForward ρ x u) := by
  calc
    _ = ((1 - ρ e) * ρ x * ρ e) (u, 0) := by rw [(h.map ρ).forward]
    _ = _ := by
      rw [Module.End.mul_apply, hproj, Module.End.mul_apply, tate_complement_apply ρ hproj]
      rfl

theorem tate_backward_apply (hproj : ∀ u v, ρ e (u, v) = (u, 0))
    (h : CornerPair e x y n) (u : M) :
    ρ y (0, u) = (tateBackward ρ y u, 0) := by
  calc
    _ = (ρ e * ρ y * (1 - ρ e)) (0, u) := by rw [(h.map ρ).backward]
    _ = _ := by
      rw [Module.End.mul_apply, tate_complement_apply ρ hproj, Module.End.mul_apply]
      exact hproj (ρ y (0, u)).1 (ρ y (0, u)).2

theorem tate_left_apply (hproj : ∀ u v, ρ e (u, v) = (u, 0))
    (h : CornerPair e x y n) (u : M) :
    ρ (y * x) (u, 0) = (n • u, 0) := by
  rw [map_mul, (h.map ρ).left, Module.End.mul_apply, hproj]
  change (n : Module.End R (M × M)) • (u, (0 : M)) = (n • u, (0 : M))
  rw [Nat.cast_smul_eq_nsmul]
  exact Prod.ext rfl (smul_zero n)

theorem tate_right_apply (hproj : ∀ u v, ρ e (u, v) = (u, 0))
    (h : CornerPair e x y n) (u : M) :
    ρ (x * y) (0, u) = (0, n • u) := by
  rw [map_mul, (h.map ρ).right, Module.End.mul_apply, tate_complement_apply ρ hproj]
  change (n : Module.End R (M × M)) • ((0 : M), u) = ((0 : M), n • u)
  rw [Nat.cast_smul_eq_nsmul]
  exact Prod.ext (smul_zero n) rfl

/-- Both block compositions act as multiplication by the integral multiplier. -/
theorem tate_comp (e : T) (hproj : ∀ u v, ρ e (u, v) = (u, 0))
    (n : ℕ) (x y : T) (h : CornerPair e x y n) :
    (∀ u, tateBackward ρ y (tateForward ρ x u) = n • u) ∧
    (∀ u, tateForward ρ x (tateBackward ρ y u) = n • u) := by
  constructor
  · intro u
    have hleft := tate_left_apply ρ hproj h u
    rw [map_mul, Module.End.mul_apply, tate_forward_apply ρ hproj h,
      tate_backward_apply ρ hproj h] at hleft
    exact congrArg Prod.fst hleft
  · intro u
    have hright := tate_right_apply ρ hproj h u
    rw [map_mul, Module.End.mul_apply, tate_backward_apply ρ hproj h,
      tate_forward_apply ρ hproj h] at hright
    exact congrArg Prod.snd hright

end Q473.DepthBridge
