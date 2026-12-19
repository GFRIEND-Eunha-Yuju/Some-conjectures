import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta.Geometry

namespace Positive

theorem big_fiber {X : Scheme.{0}} {L : X.Line} (h : Big L) :
    ∃ U : X.Opens, Nonempty U ∧
      ∀ {Y : Scheme.{0}} (b : Y ⟶ X) [IsAffineHom b],
        Nonempty (b ⁻¹ᵁ U) → Big (b.lineMap L) := by
  obtain ⟨d, hd, s, hs, ⟨x, hx⟩, ha⟩ := h
  refine ⟨X.unitOpen s, ⟨⟨x, hs.mem_unitOpen.mpr hx⟩⟩, ?_⟩
  intro Y b _ hU
  obtain ⟨⟨y, hy⟩⟩ := hU
  change b y ∈ X.unitOpen s at hy
  refine ⟨d, hd, ?_⟩
  rw [← map_pow]
  exact ⟨_, hs.pull b, ⟨y, (hs.mem_unitOpen.mp hy).map (b.mapOs y)⟩,
    by rw [← hs.preimage_unitOpen]; exact ha.preimage b⟩

#print axioms big_fiber
end Positive
