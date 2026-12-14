import Q474.Geometry.AmbientIdeal
import OAI.NumberTheory.Transcendence.Eff.SpanSemi
import Mathlib.RingTheory.Kaehler.Basic
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
open AGFrame
noncomputable section
private theorem range_elim {α β γ : Type} (f : α → γ) (g : β → γ) :
    Set.range f ∪ Set.range g = Set.range (Sum.elim f g) := by
  ext x
  constructor
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  · rintro ⟨a | b, rfl⟩
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩

theorem differential_zero_semi :
    Can (EFIELD K F, ALL [Algebra K F], getE (algebraMap K F) ⟶ₑ
      INPUT x : F →₀ F, semi (x ∈ KaehlerDifferential.kerTotal K F)) := by
  eff_intro' K F x
  unfold KaehlerDifferential.kerTotal
  rw [range_elim, range_elim]
  simp only [sub_eq_add_neg]
  eff [Vector.semi_span_range_mem]


end
end Q474.Geometry
