import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Etale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace Bridge434.Cech

universe u

variable {A S V : Scheme.{u}}

theorem desc_existsUnique (a : A ⟶ S) [EffectiveEpi a] (g : A ⟶ V)
    (h : pullback.fst a a ≫ g = pullback.snd a a ≫ g) :
    ∃! l : S ⟶ V, a ≫ l = g := by
  have compatible : ∀ {Z : Scheme.{u}} (b c : Z ⟶ A), b ≫ a = c ≫ a → b ≫ g = c ≫ g := by
    intro Z b c he
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using
      congrArg (fun f : pullback a a ⟶ V => pullback.lift b c he ≫ f) h
  exact ⟨EffectiveEpi.desc a g compatible, EffectiveEpi.fac a g compatible,
    fun l hl => EffectiveEpi.uniq a g compatible l hl⟩

theorem effectiveEpi_of_etale_surjective (a : A ⟶ S) [Etale a] [Surjective a] :
    EffectiveEpi a := inferInstance

theorem etale_desc_existsUnique (a : A ⟶ S) [Etale a] [Surjective a] (g : A ⟶ V)
    (h : pullback.fst a a ≫ g = pullback.snd a a ≫ g) :
    ∃! l : S ⟶ V, a ≫ l = g :=
  desc_existsUnique a g h

end Bridge434.Cech
