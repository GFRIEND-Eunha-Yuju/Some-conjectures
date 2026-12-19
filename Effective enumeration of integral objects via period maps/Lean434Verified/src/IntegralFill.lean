import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import IntegralUnique

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace Bridge434

universe u

theorem integral_fill {X Y V W : Scheme.{u}} {f : X ⟶ Y} (hf : IntegralLLP f)
    {i : V ⟶ W} [IsIntegralHom i] (a : X ⟶ V) (b : Y ⟶ W) (h : a ≫ i = f ≫ b) :
    ∃! l : Y ⟶ V, f ≫ l = a ∧ l ≫ i = b := by
  obtain ⟨l, hl, hr⟩ := hf.lift h
  refine ⟨l, ⟨hl, hr⟩, ?_⟩
  rintro g ⟨hg, hg'⟩
  exact integral_unique hf (i := i) (hg.trans hl.symm) (hg'.trans hr.symm)

end Bridge434
