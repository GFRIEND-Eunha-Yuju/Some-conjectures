import CechFraction
import CechFractionSquare
import CechOpenSquare

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace Bridge434.Cech
universe u
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency.types false

variable (K : Type u) {L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L]

theorem branch_square (s : 𝓞 L) :
    IsPullback (pointMap (awayMap (F := L) (R := 𝓞 K) s)) (affineMap K L)
      (affineMap (𝓞 K) (away (𝓞 L) L s)) (affineMap (𝓞 K) K) := by
  letI : IsLocalization ((nonZeroDivisors (𝓞 K)).map (algebraMap (𝓞 K) (away (𝓞 L) L s))) L := away_fraction K s
  exact fraction_square (𝓞 K) (away (𝓞 L) L s) K L (nonZeroDivisors (𝓞 K))

theorem branch_generic_fiber (s : 𝓞 L) {B : Scheme.{u}}
    (j : B ⟶ Spec (CommRingCat.of (𝓞 K))) [IsOpenImmersion j]
    (p : Spec (CommRingCat.of (away (𝓞 L) L s)) ⟶ B)
    (g : Spec (CommRingCat.of K) ⟶ B)
    (hp : p ≫ j = affineMap (𝓞 K) (away (𝓞 L) L s))
    (hg : g ≫ j = affineMap (𝓞 K) K)
    (T : Scheme.{u}) :
    pointMap (awayMap (F := L) (R := 𝓞 K) s) ≫ p = affineMap K L ≫ g ∧
    ∀ (x : T ⟶ Spec (CommRingCat.of (away (𝓞 L) L s)))
      (y : T ⟶ Spec (CommRingCat.of K)), x ≫ p = y ≫ g →
      ∃! k : T ⟶ Spec (CommRingCat.of L),
        k ≫ pointMap (awayMap (F := L) (R := 𝓞 K) s) = x ∧ k ≫ affineMap K L = y := by
  apply pullback_over_open j
  rw [hp, hg]
  exact branch_square K s

#print axioms branch_generic_fiber
end
end Bridge434.Cech

