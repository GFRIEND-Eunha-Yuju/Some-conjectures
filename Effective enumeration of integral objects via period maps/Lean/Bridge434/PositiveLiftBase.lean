import PositiveGeometricTargets

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
namespace Positive
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

theorem lift_base {F M : IntermediateField ℚ ℂ} [NumberField F] [NumberField M]
    {X Y Y' : Scheme.{0}} {g : X ⟶ Y} {π : X ⟶ Sp qbar} {ρ : Y ⟶ Sp F}
    {b : Y' ⟶ Y} {ρ' : Y' ⟶ Sp M}
    (hg : g ≫ ρ = π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom)
    (hFM : F ≤ M)
    (sq : IsPullback b ρ' ρ (Sp.map (IntermediateField.inclusion hFM).toRingHom)) :
    ∃ g' : X ⟶ Y', g' ≫ b = g ∧
      g' ≫ ρ' = π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar M)).toRingHom := by
  have h : g ≫ ρ = (π ≫ Sp.map (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) ≫
      Sp.map (IntermediateField.inclusion hFM).toRingHom := by
    have hc : (IntermediateField.inclusion (nf_le_qbar M)).toRingHom.comp
        (IntermediateField.inclusion hFM).toRingHom =
        (IntermediateField.inclusion (nf_le_qbar F)).toRingHom :=
      RingHom.ext fun _ => rfl
    rw [hg, Category.assoc, ← Sp.map_comp, hc]
  exact ⟨sq.lift _ _ h, sq.lift_fst _ _ h, sq.lift_snd _ _ h⟩

end Positive
