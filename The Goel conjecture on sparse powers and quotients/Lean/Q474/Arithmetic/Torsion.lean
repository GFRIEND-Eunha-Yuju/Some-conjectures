import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Module.Torsion.Free

/-! The free group of roots used on a progression. -/
namespace Q474.Arithmetic

variable {K ι : Type*} [Field K]

/-- The modulus condition in terms of the cardinality of the roots of unity. -/
theorem rootPower_kill_of_card_dvd {w : ℕ} (hw : Nat.card (CommGroup.torsion Kˣ) ∣ w)
    (x : Kˣ) (hx : IsOfFinOrder x) : x ^ w = 1 := by
  have h : x ^ Nat.card (CommGroup.torsion Kˣ) = 1 :=
    Subtype.ext_iff.mp <| @pow_card_eq_one' (CommGroup.torsion Kˣ) _ ⟨x, hx⟩
  obtain ⟨d, rfl⟩ := hw
  rw [pow_mul, h, one_pow]

def rootPowerMap (Γ : Subgroup Kˣ) (w : ℕ) : Γ →* Kˣ :=
  (powMonoidHom (α := Kˣ) w).comp Γ.subtype

abbrev rootPowerGroup (Γ : Subgroup Kˣ) (w : ℕ) : Subgroup Kˣ :=
  (rootPowerMap Γ w).range

theorem rootPowerGroup_fg (Γ : Subgroup Kˣ) [Group.FG Γ] (w : ℕ) :
    Group.FG (rootPowerGroup Γ w) :=
  Group.fg_range (rootPowerMap Γ w)

theorem rootPowerGroup_torsionFree (Γ : Subgroup Kˣ) (w : ℕ)
    (hw : ∀ x : Kˣ, IsOfFinOrder x → x ^ w = 1) :
    IsMulTorsionFree (rootPowerGroup Γ w) := by
  constructor
  intro n hn x y h
  obtain ⟨g, hg⟩ := x.property
  obtain ⟨z, hz⟩ := y.property
  change (g : Kˣ) ^ w = (x : Kˣ) at hg
  change (z : Kˣ) ^ w = (y : Kˣ) at hz
  have he : (x : Kˣ) ^ n = (y : Kˣ) ^ n :=
    congrArg (rootPowerGroup Γ w).subtype h
  apply Subtype.ext
  rw [← hg, ← hz]
  by_cases hw0 : w = 0
  · rw [hw0, pow_zero, pow_zero]
  have hfin : IsOfFinOrder ((g : Kˣ) / (z : Kˣ)) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨w * n, Nat.mul_pos (Nat.pos_of_ne_zero hw0) (Nat.pos_of_ne_zero hn), ?_⟩
    rw [pow_mul, div_pow, hg, hz, div_pow]
    exact div_eq_one.mpr he
  have ht := hw _ hfin
  rw [div_pow] at ht
  exact div_eq_one.mp ht

/-- A basis of the power image, including the rank-zero case. -/
noncomputable def rootPowerBasis (Γ : Subgroup Kˣ) [Group.FG Γ] (w : ℕ)
    (hw : ∀ x : Kˣ, IsOfFinOrder x → x ^ w = 1) :
    Σ n : ℕ, Module.Basis (Fin n) ℤ (Additive (rootPowerGroup Γ w)) := by
  letI : IsMulTorsionFree (rootPowerGroup Γ w) := rootPowerGroup_torsionFree Γ w hw
  letI : Group.FG (rootPowerGroup Γ w) := rootPowerGroup_fg Γ w
  letI : Module.Finite ℤ (Additive (rootPowerGroup Γ w)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Module.basisOfFiniteTypeTorsionFree'

/-- The character is the inclusion. Every powered root has an explicit preimage. -/
theorem rootPower_character (Γ : Subgroup Kˣ) (w : ℕ)
    (b : ι → Kˣ) (hb : ∀ i, b i ∈ Γ) :
    ∃ (χ : rootPowerGroup Γ w →* Kˣ) (g : ι → rootPowerGroup Γ w),
      Function.Injective χ ∧ ∀ i, χ (g i) = b i ^ w :=
  ⟨(rootPowerGroup Γ w).subtype,
    fun i => (rootPowerMap Γ w).rangeRestrict ⟨b i, hb i⟩,
    Subtype.val_injective, fun _ => rfl⟩

theorem rootPower_lift (Γ : Subgroup Kˣ) (w : ℕ) (g : rootPowerGroup Γ w) :
    ∃ u : Kˣ, u ∈ Γ ∧ (g : Kˣ) = u ^ w := by
  obtain ⟨u, hu⟩ := g.property
  exact ⟨u, u.property, hu.symm⟩

/-- Simultaneous choice of the group, a finite integral basis, and the
character for the whole given family. -/
theorem rootPower_selection [Finite ι] (b : ι → Kˣ) (w : ℕ)
    (hw : ∀ x : Kˣ, IsOfFinOrder x → x ^ w = 1) :
    ∃ H : Subgroup Kˣ, Group.FG H ∧ IsMulTorsionFree H ∧
      (∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ (Additive H))) ∧
      (∀ x : H, ∃ u : Kˣ, (x : Kˣ) = u ^ w) ∧
      ∃ (χ : H →* Kˣ) (g : ι → H), Function.Injective χ ∧
        (∀ x, χ x = (x : Kˣ)) ∧ ∀ i, χ (g i) = b i ^ w := by
  let Γ := Subgroup.closure (Set.range b)
  let _ : Finite (Set.range b) := (Set.finite_range b).to_subtype
  let _ : Group.FG Γ := Group.closure_finite_fg (Set.range b)
  obtain ⟨n, B⟩ := rootPowerBasis Γ w hw
  refine ⟨rootPowerGroup Γ w, rootPowerGroup_fg Γ w, rootPowerGroup_torsionFree Γ w hw,
    ⟨n, ⟨B⟩⟩, ?_, ?_⟩
  · intro x
    obtain ⟨u, _, hu⟩ := rootPower_lift Γ w x
    exact ⟨u, hu⟩
  · exact ⟨(rootPowerGroup Γ w).subtype,
      fun i => (rootPowerMap Γ w).rangeRestrict ⟨b i, Subgroup.subset_closure ⟨i, rfl⟩⟩,
      Subtype.val_injective, fun _ => rfl, fun _ => rfl⟩

end Q474.Arithmetic
