import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Field.Defs
import Mathlib.GroupTheory.OrderOfElement

/-! The concrete exponent group attached to a subsequence. -/

namespace Q474.Counter

variable {K ι : Type*} [Field K] (b : ι → Kˣ) (w : ℕ)

def powerGroup : Subgroup Kˣ := Subgroup.closure (Set.range (fun i => b i ^ w))

def powerGenerator (i : ι) : powerGroup b w :=
  ⟨b i ^ w, Subgroup.subset_closure ⟨i, rfl⟩⟩

theorem powerGenerator_apply (i : ι) :
    (powerGroup b w).subtype (powerGenerator b w i) = b i ^ w := rfl

theorem powerGroup_generated :
    Subgroup.closure (Set.range (powerGenerator b w)) = ⊤ := by
  apply top_unique
  intro x _
  let S := Subgroup.closure (Set.range (powerGenerator b w))
  have inside (y : Kˣ) (hy : y ∈ powerGroup b w) : (⟨y, hy⟩ : powerGroup b w) ∈ S := by
    refine Subgroup.closure_induction
      (p := fun z hz => (⟨z, hz⟩ : powerGroup b w) ∈ S) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨i, rfl⟩
    · exact S.one_mem
    · intro a d ha hd h₁ h₂
      exact S.mul_mem h₁ h₂
    · intro a ha h
      exact S.inv_mem h
  exact inside x.val x.property

theorem powerGroup_is_power (x : powerGroup b w) : ∃ y : Kˣ, y ^ w = x.val := by
  refine Subgroup.closure_induction
    (p := fun z _ => ∃ y : Kˣ, y ^ w = z) ?_ ?_ ?_ ?_ x.property
  · rintro _ ⟨i, rfl⟩
    exact ⟨b i, rfl⟩
  · exact ⟨1, one_pow _⟩
  · rintro a d _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, mul_pow _ _ _⟩
  · rintro a _ ⟨u, rfl⟩
    exact ⟨u⁻¹, inv_pow _ _⟩

theorem powerGroup_torsionFree (hw : 0 < w)
    (hkill : ∀ y : Kˣ, IsOfFinOrder y → y ^ w = 1) (x : powerGroup b w)
    (hx : IsOfFinOrder x) : x = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  obtain ⟨y, hy⟩ := powerGroup_is_power b w x
  have hyfin : IsOfFinOrder y := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨w * n, Nat.mul_pos hw hn, ?_⟩
    rw [pow_mul, hy]
    exact congrArg (fun z : powerGroup b w => z.val) hpow
  exact Subtype.ext (hy.symm.trans (hkill y hyfin))

end Q474.Counter
