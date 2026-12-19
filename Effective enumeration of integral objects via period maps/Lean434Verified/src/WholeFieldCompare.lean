import WholeFieldCertificate

/-! # §3.2: comparing geometric fibres over nested number fields -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Q478.External

namespace Positive.Whole

/-- The geometric fibre of the given `F`-model is the original geometric fibre over `K`.
The comparison respects the given maps to `Z₀`, not just the structure maps. -/
theorem compare_number_fields (K F : IntermediateField ℚ ℂ) [NumberField K] [NumberField F]
    (h : K ≤ F) {Z Z₀ ZF : Scheme.{0}} {t : Z ⟶ Z₀} {π' : Z ⟶ Sp qbar}
    {π : Z₀ ⟶ Sp K} {u : ZF ⟶ Z₀} {πF : ZF ⟶ Sp F}
    (sq : IsPullback t π' π (jointBase K))
    (sf : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom)) :
    ∃ f : Z ⟶ ZF,
      IsPullback f π' πF (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom) ∧
      f ≫ u = t := by
  obtain ⟨f, hfu, hfπ⟩ := lift_base (g := t) (π := π') (ρ := π) sq.w h sf
  refine ⟨f, IsPullback.of_right ?_ hfπ sf, hfu⟩
  have hc : (IntermediateField.inclusion (nf_le_qbar F)).toRingHom.comp
      (IntermediateField.inclusion h).toRingHom =
      (IntermediateField.inclusion (nf_le_qbar K)).toRingHom :=
    RingHom.ext fun _ ↦ rfl
  rw [hfu, ← Sp.map_comp, hc]
  exact sq

#print axioms compare_number_fields

end Positive.Whole
