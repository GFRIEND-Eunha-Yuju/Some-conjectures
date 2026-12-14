import Q474.Geometry.TorusUniversal
import Q474.Geometry.TorusGraphOpen
import Q474.Geometry.OrbitCharacter

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section

theorem effective_torusPower :
    Can (ALL (α K : Type) [Fintype α] [Field K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ INPUT (i : α) (z : ℤ), getE (torusPower K i z)) := by
  eff_intro' α K i z
  have he : torusPower K i z = MvPolynomial.X (true, i) ^ z.toNat *
      MvPolynomial.X (false, i) ^ (-z).toNat := by
    cases z <;> simp [torusPower]
  rw [he]
  eff

theorem effective_torusWord :
    Can (ALL (α K : Type) [Fintype α] [Field K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ INPUT w : α → ℤ, getE (torusWord K w)) := by
  eff_intro' α K w
  unfold torusWord
  eff [effective_torusPower]

variable {α K : Type} [Field K] [Fintype α]

theorem torusWord_point {W : Scheme.{0}} (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (w : α → ℤ) {L : Type} [Field L] (z : W.pt L) :
    (i.pt z).toRingHom (torusPresentation K α (torusWord K w)) =
      z.eval (sectionCharacter (stratumUnits i) w).val := by
  rw [torusWord_value, ← stratumUnits_monomial, Scheme.Hom.eval_spCoord]

theorem torusWord_orbit [CharZero K] (g : α → K) (hg : ∀ i, g i ≠ 0)
    (w : Option α → ℤ) (m : ℕ) (hm : 0 < m) :
    torusEvaluation (orbitTuple g hg m) (torusPresentation K (Option α) (torusWord K w)) =
      ((m : K) ^ (w none).toNat / (m : K) ^ (-w none).toNat) *
        (∏ i, g i ^ w (some i)) ^ m := by
  let i := 𝟙 (Sp (AddMonoidAlgebra K (Option α → ℤ)))
  let z := torusOrbit g hg m
  have he : i.pt z = torusOrbit g hg m := by simp [i, z]
  obtain ⟨_, ht, hu⟩ := stratum_orbit_values i g hg m hm z he
  have eq := torusWord_point i w z
  rw [he, torusOrbit, Sp.toRingHom_pt] at eq
  exact eq.trans (orbit_character_value _ g w m hm z ht hu)

end
end Q474.Geometry
