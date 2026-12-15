import OAI.NumberTheory.Transcendence.Deep.PBC.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence

namespace Bridge434

universe u

theorem integral_unique {X Y V W : Scheme.{u}} {f : X ⟶ Y} (hf : IntegralLLP f)
    {i : V ⟶ W} [IsIntegralHom i] {a b : Y ⟶ V}
    (h : f ≫ a = f ≫ b) (hi : a ≫ i = b ≫ i) : a = b := by
  have hf₁ : pullback.lift a b hi ≫ pullback.fst i i = a := pullback.lift_fst ..
  have hf₂ : pullback.lift a b hi ≫ pullback.snd i i = b := pullback.lift_snd ..
  have sq : (f ≫ a) ≫ pullback.diagonal i = f ≫ pullback.lift a b hi := by
    apply pullback.hom_ext <;> simp [hf₁, hf₂, h]
  obtain ⟨g, _, hg⟩ := hf.lift (i := pullback.diagonal i) (a := f ≫ a)
    (b := pullback.lift a b hi) sq
  have ha : g = a := by
    simpa [hf₁] using congrArg (fun p => p ≫ pullback.fst i i) hg
  have hb : g = b := by
    simpa [hf₂] using congrArg (fun p => p ≫ pullback.snd i i) hg
  exact ha.symm.trans hb

end Bridge434
