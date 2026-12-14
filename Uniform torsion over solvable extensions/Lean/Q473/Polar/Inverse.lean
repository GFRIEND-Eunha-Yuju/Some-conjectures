import Mathlib

/-!
The two coordinates here are the two blocks, each of size two in the application.
The integral calculation uses only the additive action of the off-diagonal block.
-/

namespace Q473.Polar

variable {X : Type*} [AddCommGroup X]

/-- The first factor of the polarizing map, as two integral shears. -/
def polarMix (a c : ℤ) : X × X →+ X × X :=
  let topRow := AddMonoidHom.fst X X + c • AddMonoidHom.snd X X
  topRow.prod (AddMonoidHom.snd X X + a • topRow)

def polarUnmix (a c : ℤ) : X × X →+ X × X :=
  let bottomRow := AddMonoidHom.snd X X - a • AddMonoidHom.fst X X
  (AddMonoidHom.fst X X - c • bottomRow).prod bottomRow

theorem polarMix_apply (a c : ℤ) (u : X × X) :
    polarMix a c u = (u.1 + c • u.2, u.2 + a • (u.1 + c • u.2)) := rfl

theorem polarUnmix_apply (a c : ℤ) (u : X × X) :
    polarUnmix a c u = (u.1 - c • (u.2 - a • u.1), u.2 - a • u.1) := rfl

theorem polarUnmix_mix (a c : ℤ) (u : X × X) :
    polarUnmix a c (polarMix a c u) = u := by
  simp [polarUnmix_apply, polarMix_apply]

theorem polarMix_unmix (a c : ℤ) (u : X × X) :
    polarMix a c (polarUnmix a c u) = u := by
  simp [polarMix_apply, polarUnmix_apply]

theorem polarMix_mem (a c : ℤ) (E : AddSubgroup X) {u : X × X}
    (hu : u ∈ E.prod E) : polarMix a c u ∈ E.prod E := by
  obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp hu
  have h := E.add_mem hx (E.zsmul_mem hy c)
  exact AddSubgroup.mem_prod.mpr ⟨h, E.add_mem hy (E.zsmul_mem h a)⟩

theorem polarUnmix_mem (a c : ℤ) (E : AddSubgroup X) {u : X × X}
    (hu : u ∈ E.prod E) : polarUnmix a c u ∈ E.prod E := by
  obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp hu
  have h := E.sub_mem hy (E.zsmul_mem hx a)
  exact AddSubgroup.mem_prod.mpr ⟨E.sub_mem hx (E.zsmul_mem h c), h⟩

/-- The numerator after removing the first factor. -/
def polarCore (p : ℕ) (Z : X →+ X) : X × X →+ X × X :=
  (AddMonoidHom.fst X X).prod
    (Z.comp (AddMonoidHom.fst X X) + (p ^ 2) • AddMonoidHom.snd X X)

def polarCoreInv (p : ℕ) (Z : X →+ X) : X × X →+ X × X :=
  ((p ^ 2) • AddMonoidHom.fst X X).prod
    (AddMonoidHom.snd X X - Z.comp (AddMonoidHom.fst X X))

theorem polarCore_apply (p : ℕ) (Z : X →+ X) (u : X × X) :
    polarCore p Z u = (u.1, Z u.1 + (p ^ 2) • u.2) := rfl

theorem polarCoreInv_apply (p : ℕ) (Z : X →+ X) (u : X × X) :
    polarCoreInv p Z u = ((p ^ 2) • u.1, u.2 - Z u.1) := rfl

def polarNum (p : ℕ) (a c : ℤ) (Z : X →+ X) : X × X →+ X × X :=
  (polarMix a c).comp (polarCore p Z)

def polarInvNum (p : ℕ) (a c : ℤ) (Z : X →+ X) : X × X →+ X × X :=
  (polarCoreInv p Z).comp (polarUnmix a c)

theorem polarInvNum_num (p : ℕ) (a c : ℤ) (Z : X →+ X) (u : X × X) :
    polarInvNum p a c Z (polarNum p a c Z u) = (p ^ 2) • u := by
  change polarCoreInv p Z (polarUnmix a c (polarMix a c (polarCore p Z u))) = _
  rw [polarUnmix_mix, polarCoreInv_apply, polarCore_apply]
  apply Prod.ext
  · rfl
  · change Z u.1 + (p ^ 2) • u.2 - Z u.1 = (p ^ 2) • u.2
    abel

theorem polarNum_invNum (p : ℕ) (a c : ℤ) (Z : X →+ X) (u : X × X) :
    polarNum p a c Z (polarInvNum p a c Z u) = (p ^ 2) • u := by
  have h (v : X × X) : polarCore p Z (polarCoreInv p Z v) = (p ^ 2) • v := by
    apply Prod.ext
    · rfl
    · change Z ((p ^ 2) • v.1) + (p ^ 2) • (v.2 - Z v.1) = (p ^ 2) • v.2
      rw [map_nsmul, smul_sub]
      abel
  change polarMix a c (polarCore p Z (polarCoreInv p Z (polarUnmix a c u))) = _
  rw [h, map_nsmul, polarMix_unmix]

theorem polarCore_mem (p : ℕ) (Z : X →+ X) (E : AddSubgroup X)
    (hZ : ∀ x ∈ E, Z x ∈ E) {u : X × X} (hu : u ∈ E.prod E) :
    polarCore p Z u ∈ E.prod E := by
  obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp hu
  exact AddSubgroup.mem_prod.mpr ⟨hx, E.add_mem (hZ _ hx) (E.nsmul_mem hy _)⟩

theorem polarNum_mem (p : ℕ) (a c : ℤ) (Z : X →+ X) (E : AddSubgroup X)
    (hZ : ∀ x ∈ E, Z x ∈ E) {u : X × X} (hu : u ∈ E.prod E) :
    polarNum p a c Z u ∈ E.prod E :=
  polarMix_mem a c E (polarCore_mem p Z E hZ hu)

theorem polarInvNum_mem (p : ℕ) (a c : ℤ) (Z : X →+ X) (E : AddSubgroup X)
    (hZ : ∀ x ∈ E, Z x ∈ E) {u : X × X} (hu : u ∈ E.prod E) :
    polarInvNum p a c Z u ∈ E.prod E := by
  obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp (polarUnmix_mem a c E hu)
  exact AddSubgroup.mem_prod.mpr ⟨E.nsmul_mem hx _, E.sub_mem hy (hZ _ hx)⟩

/-- A subgroup version of the intersection formula. No invariance of S under Z is needed. -/
theorem polarCore_intersection (p : ℕ) (Z : X →+ X) (E S : AddSubgroup X)
    (hZ : ∀ x ∈ E, Z x ∈ E) (u : X × X) :
    (∃ v ∈ E.prod E, polarCore p Z v ∈ S.prod S ∧ polarCore p Z v = u) ↔
      u ∈ (E ⊓ S).prod (E ⊓ S) ∧ ∃ w ∈ E, u.2 - Z u.1 = (p ^ 2) • w := by
  constructor
  · rintro ⟨v, hv, hs, rfl⟩
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp (polarCore_mem p Z E hZ hv)
    obtain ⟨sx, sy⟩ := AddSubgroup.mem_prod.mp hs
    refine ⟨AddSubgroup.mem_prod.mpr ⟨⟨hx, sx⟩, ⟨hy, sy⟩⟩,
      v.2, (AddSubgroup.mem_prod.mp hv).2, ?_⟩
    change Z v.1 + (p ^ 2) • v.2 - Z v.1 = (p ^ 2) • v.2
    abel
  · rintro ⟨hu, w, hw, heq⟩
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp hu
    have hv : polarCore p Z (u.1, w) = u := by
      apply Prod.ext
      · rfl
      · change Z u.1 + (p ^ 2) • w = u.2
        rw [← heq]
        abel
    refine ⟨(u.1, w), AddSubgroup.mem_prod.mpr ⟨hx.1, hw⟩, ?_, hv⟩
    rw [hv]
    exact AddSubgroup.mem_prod.mpr ⟨hx.2, hy.2⟩

section Rational

variable [Module ℚ X] {p : ℕ}

private theorem polar_divide_twice (hp : p ≠ 0) (f g : X →+ X)
    (h : ∀ u, g (f u) = (p ^ 2) • u) (u : X) :
    (p : ℚ)⁻¹ • g ((p : ℚ)⁻¹ • f u) = u := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [map_rat_smul, h, pow_two, mul_smul]
  simp only [← Nat.cast_smul_eq_nsmul ℚ p, inv_smul_smul₀ hpq]

/-- The rational equivalence with the given integral numerator and inverse numerator. -/
noncomputable def polarT (hp : p ≠ 0) (a c : ℤ) (Z : X →+ X) :
    (X × X) ≃ₗ[ℚ] (X × X) where
  toLinearMap := (p : ℚ)⁻¹ • (polarNum p a c Z).toRatLinearMap
  invFun u := (p : ℚ)⁻¹ • polarInvNum p a c Z u
  left_inv := polar_divide_twice hp (polarNum p a c Z) (polarInvNum p a c Z)
    (polarInvNum_num p a c Z)
  right_inv := polar_divide_twice hp (polarInvNum p a c Z) (polarNum p a c Z)
    (polarNum_invNum p a c Z)

theorem polarT_clear (hp : p ≠ 0) (a c : ℤ) (Z : X →+ X) (u : X × X) :
    p • polarT hp a c Z u = polarNum p a c Z u := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  change p • ((p : ℚ)⁻¹ • polarNum p a c Z u) = _
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hpq]

theorem polarT_symm_clear (hp : p ≠ 0) (a c : ℤ) (Z : X →+ X) (u : X × X) :
    p • (polarT hp a c Z).symm u = polarInvNum p a c Z u := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  change p • ((p : ℚ)⁻¹ • polarInvNum p a c Z u) = _
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hpq]

theorem polarT_denominators (hp : p ≠ 0) (a c : ℤ) (Z : X →+ X) (E : AddSubgroup X)
    (hZ : ∀ x ∈ E, Z x ∈ E) {u : X × X} (hu : u ∈ E.prod E) :
    p • polarT hp a c Z u ∈ E.prod E ∧ p • (polarT hp a c Z).symm u ∈ E.prod E := by
  rw [polarT_clear, polarT_symm_clear]
  exact ⟨polarNum_mem p a c Z E hZ hu, polarInvNum_mem p a c Z E hZ hu⟩

/-- Scale the intersection by p and undo the integral change of basis. -/
theorem polarT_intersection (hp : p ≠ 0) (a c : ℤ) (Z : X →+ X)
    (E : AddSubgroup X) (S : Submodule ℚ X) (hZ : ∀ x ∈ E, Z x ∈ E) (u : X × X) :
    (∃ v ∈ E.prod E, polarT hp a c Z v ∈ S.toAddSubgroup.prod S.toAddSubgroup ∧
      polarUnmix a c (p • polarT hp a c Z v) = u) ↔
    u ∈ (E ⊓ S.toAddSubgroup).prod (E ⊓ S.toAddSubgroup) ∧
      ∃ w ∈ E, u.2 - Z u.1 = (p ^ 2) • w := by
  have hclear (v : X × X) :
      polarUnmix a c (p • polarT hp a c Z v) = polarCore p Z v := by
    rw [polarT_clear]
    exact polarUnmix_mix a c (polarCore p Z v)
  rw [← polarCore_intersection p Z E S.toAddSubgroup hZ u]
  constructor
  · rintro ⟨v, hv, hs, heq⟩
    refine ⟨v, hv, ?_, (hclear v).symm.trans heq⟩
    rw [← hclear v]
    exact polarUnmix_mem a c S.toAddSubgroup
      ((S.toAddSubgroup.prod S.toAddSubgroup).nsmul_mem hs p)
  · rintro ⟨v, hv, hs, heq⟩
    refine ⟨v, hv, ?_, (hclear v).trans heq⟩
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp (polarMix_mem a c S.toAddSubgroup hs)
    exact AddSubgroup.mem_prod.mpr
      ⟨S.smul_mem ((p : ℚ)⁻¹) hx, S.smul_mem ((p : ℚ)⁻¹) hy⟩

end Rational

end Q473.Polar
