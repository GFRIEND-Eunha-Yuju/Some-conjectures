import TestVanish57Wall
import OAI.NumberTheory.Transcendence.Geo.QC.Cohom
/-! The first wall only needs comparison of positive cohomology upstairs.
No finiteness or properness assumption is made on the spaces of sections. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000

variable {V : ComplexVariety} {M N Q : ModSh.{0,0,0} V.scheme.𝒪}
  {i : M.Hom N} {p : N.Hom Q}

/-- A positive-degree isomorphism is enough; neither sheaf must be acyclic. -/
lemma comparison (e : ShortExact i p) (j : ℕ)
    (hin : Function.Injective (i.H ((j : ℤ) + 1))) : Function.Surjective (p.H j) := by
  intro x
  apply (e.les.right (i := (j : ℤ)) rfl x).mp
  apply hin
  rw [map_zero]
  exact (e.les.left (i := (j : ℤ)) rfl _).mpr ⟨x, rfl⟩

lemma vanish_on_wall (e : ShortExact i p) (j : ℕ)
    (hin : Function.Injective (i.H ((j : ℤ) + 1)))
    (hout : Function.Surjective (i.H j)) : Subsingleton (Q.H j) := by
  have zero (x : Q.H j) : x = 0 := by
    obtain ⟨y, rfl⟩ := comparison e j hin x
    exact (e.les.mid j y).mpr (hout y)
  exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩

/-- This integer is used only for the quotient; it does not subtract
finranks of global section spaces on non-proper varieties. -/
def wallEuler (V : ComplexVariety) (Q : ModSh.{0,0,0} V.scheme.𝒪) : ℤ :=
  letI := Q.scalar V.structural.spSections
  ∑ᶠ j : ℕ, (-1 : ℤ) ^ j * (finrank ℂ (Q.H j) : ℤ)

/-- Exactness in degree zero converts the section quotient into H⁰ of the
wall. All degree calculations refer to the actual map in the exact sequence. -/
lemma rank_eq (e : ShortExact i p) (D C : WeilDivisor V.scheme)
    (hin : Function.Injective (i.H 1)) :
    letI := N.scalar V.structural.spSections
    letI := Q.scalar V.structural.spSections
    ∀ a : H0 V D ≃ₗ[ℂ] N.H 0,
    (∀ x : H0 V D, x.val ∈ H0 V C ↔ ∃ y, i.H 0 y = a x) →
    jumpRank V D C = finrank ℂ (Q.H 0) := by
  let := N.scalar V.structural.spSections
  let := Q.scalar V.structural.spSections
  intro a ha
  let l := (p.HLinear V.structural.spSections 0).comp a.toLinearMap
  have hs : Function.Surjective l := (comparison e 0 hin).comp a.surjective
  have hk : LinearMap.ker l = (H0 V C).comap (H0 V D).subtype := by
    ext x
    change p.H 0 (a x) = 0 ↔ x.val ∈ H0 V C
    rw [ha]; exact e.les.mid 0 (a x)
  unfold jumpRank
  rw [← hk]
  exact (l.quotKerEquivOfSurjective hs).finrank_eq

theorem euler_eq_jump (e : ShortExact i p) (D C : WeilDivisor V.scheme)
    (hi : ∀ j : ℕ, 0 < j → Function.Bijective (i.H j)) :
    letI := N.scalar V.structural.spSections
    ∀ a : H0 V D ≃ₗ[ℂ] N.H 0,
    (∀ x : H0 V D, x.val ∈ H0 V C ↔ ∃ y, i.H 0 y = a x) →
    wallEuler V Q = (jumpRank V D C : ℤ) := by
  let := N.scalar V.structural.spSections
  let := Q.scalar V.structural.spSections
  intro a ha
  unfold wallEuler
  rw [finsum_eq_single _ 0]
  · simp only [pow_zero,one_mul]
    exact congrArg (Nat.cast : ℕ → ℤ) (rank_eq e D C (hi 1 zero_lt_one).1 a ha).symm
  intro j hj
  have inj : Function.Injective (i.H ((j : ℤ) + 1)) := by
    rw [← Nat.cast_succ]
    exact (hi (j+1) (Nat.succ_pos _)).1
  have := vanish_on_wall e j inj (hi j (Nat.pos_of_ne_zero hj)).2
  simp [finrank_zero_of_subsingleton]

#print axioms comparison
#print axioms vanish_on_wall
#print axioms rank_eq
#print axioms euler_eq_jump
end Q478.Wall58
