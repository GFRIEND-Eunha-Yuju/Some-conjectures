import Mathlib

/-! The quotient presheaf for a twisted Cartier hyperplane.
Restriction keeps the rational representative and enlarges the submodule
of coefficients which vanish along the hyperplane. -/

namespace Q473.Height.HyperplaneGerms

open CategoryTheory TopologicalSpace Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    {X : TopCat.{0}} (R : X → Subring F) (constants : ∀ p c, algebraMap k F c ∈ R p)
    (G : X → F) (d : ℕ)

/-- Rational sections of the d-th twist on an open set. -/
def regular (U : Opens X) : Submodule k F where
  carrier := {r | ∀ p ∈ U, r / G p ^ d ∈ R p}
  zero_mem' := by intro p hp; simp
  add_mem' := by
    intro r s hr hs p hp
    rw [add_div]
    exact (R p).add_mem (hr p hp) (hs p hp)
  smul_mem' := by
    intro c r hr p hp
    rw [Algebra.smul_def, mul_div_assoc]
    exact (R p).mul_mem (constants p c) (hr p hp)

/-- Sections divisible in each local frame by the equation 1/G. -/
def killed (U : Opens X) : Submodule k F where
  carrier := {r | ∀ p ∈ U, r / G p ^ d * G p ∈ R p}
  zero_mem' := by intro p hp; simp
  add_mem' := by
    intro r s hr hs p hp
    rw [add_div, add_mul]
    exact (R p).add_mem (hr p hp) (hs p hp)
  smul_mem' := by
    intro c r hr p hp
    rw [Algebra.smul_def, mul_div_assoc, mul_assoc]
    exact (R p).mul_mem (constants p c) (hr p hp)

theorem killed_succ (hG : ∀ p, G p ≠ 0) (U : Opens X) :
    killed k R constants G (d + 1) U = regular k R constants G d U := by
  apply Submodule.ext
  intro r
  change (∀ p ∈ U, r / G p ^ (d + 1) * G p ∈ R p) ↔
    (∀ p ∈ U, r / G p ^ d ∈ R p)
  simp only [pow_succ, ← div_div, div_mul_cancel₀ _ (hG _)]

theorem killed_le_regular (hG : ∀ p, G p ≠ 0) (hinv : ∀ p, 1 / G p ∈ R p)
    (U : Opens X) : killed k R constants G d U ≤ regular k R constants G d U := by
  intro r hr p hp
  have h := (R p).mul_mem (hr p hp) (hinv p)
  rwa [mul_one_div, mul_div_cancel_right₀ _ (hG p)] at h

private abbrev twistImage (U : Opens X) :=
  (regular k R constants G d U).map (killed k R constants G d U).mkQ

private def twistRestrict {U V : Opens X} (i : V ⟶ U) :
    ↥(twistImage k R constants G d U) →ₗ[k] ↥(twistImage k R constants G d V) := by
  have h : killed k R constants G d U ≤ killed k R constants G d V :=
    fun _ hr p hp => hr p (leOfHom i hp)
  refine ((Submodule.factor h).comp (twistImage k R constants G d U).subtype).codRestrict
    (twistImage k R constants G d V) ?_
  rintro ⟨x, hx⟩
  obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
  exact Submodule.mem_map.mpr ⟨r, fun p hp => hr p (leOfHom i hp), rfl⟩

/-- The quotient of the two spaces of twisted rational sections on each open. -/
def twistPresheaf : X.Presheaf (ModuleCat.{0} k) where
  obj U := ModuleCat.of k ↥(twistImage k R constants G d U.unop)
  map {_ _} i := ModuleCat.ofHom (twistRestrict k R constants G d i.unop)
  map_id U := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
    rfl
  map_comp {U V W} i j := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, hx⟩
    obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
    rfl

/-- Class of a rational section modulo the local equation. -/
def twistClass (U : Opens X) : ↥(regular k R constants G d U) →ₗ[k]
    ↥((twistPresheaf k R constants G d).obj (op U)) :=
  ((killed k R constants G d U).mkQ.comp (regular k R constants G d U).subtype).codRestrict
    (twistImage k R constants G d U) (fun r => ⟨r.val, r.property, rfl⟩)

theorem twistClass_surjective (U : Opens X) :
    Function.Surjective (twistClass k R constants G d U) := by
  rintro ⟨x, hx⟩
  obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
  exact ⟨⟨r, hr⟩, rfl⟩

theorem twistClass_eq (U : Opens X) (r s : ↥(regular k R constants G d U)) :
    twistClass k R constants G d U r = twistClass k R constants G d U s ↔
      r.val - s.val ∈ killed k R constants G d U := by
  exact Subtype.ext_iff.trans (Submodule.Quotient.eq (killed k R constants G d U))

theorem twistClass_res {U V : Opens X} (i : V ⟶ U) (r : ↥(regular k R constants G d U)) :
    (twistPresheaf k R constants G d).map i.op (twistClass k R constants G d U r) =
      twistClass k R constants G d V ⟨r.val, fun p hp => r.property p (leOfHom i hp)⟩ :=
  rfl

variable (hG : ∀ p, G p ≠ 0) (hinv : ∀ p, 1 / G p ∈ R p)

theorem twistClass_kernel (U : Opens X) :
    LinearMap.range (Submodule.inclusion (killed_le_regular k R constants G d hG hinv U)) =
      LinearMap.ker (twistClass k R constants G d U) := by
  apply Submodule.ext
  intro r
  rw [LinearMap.mem_ker, ← map_zero (twistClass k R constants G d U), twistClass_eq]
  change _ ↔ r.val - 0 ∈ killed k R constants G d U
  rw [sub_zero]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.property
  · intro hr
    exact ⟨⟨r.val, hr⟩, rfl⟩

/-- The presheaf object is the upper twist modulo the included lower twist. -/
def twistQuotientEquiv (U : Opens X) :
    (↥(regular k R constants G d U) ⧸
      LinearMap.range (Submodule.inclusion (killed_le_regular k R constants G d hG hinv U))) ≃ₗ[k]
      ↥((twistPresheaf k R constants G d).obj (op U)) :=
  (Submodule.quotEquivOfEq _ _ (twistClass_kernel k R constants G d hG hinv U)).trans
    ((twistClass k R constants G d U).quotKerEquivOfSurjective
      (twistClass_surjective k R constants G d U))

theorem twistQuotientEquiv_mk (U : Opens X) (r : ↥(regular k R constants G d U)) :
    twistQuotientEquiv k R constants G d hG hinv U (Submodule.Quotient.mk r) =
      twistClass k R constants G d U r :=
  rfl

end
end Q473.Height.HyperplaneGerms
