import FramePadic
import GaloisMatchCover

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
universe u
variable {S A T V : Scheme.{u}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  {b : T ⟶ S}

theorem fixed_of_base_change (F : d.Frame b) (j : V ⟶ T) [Flat j] [Surjective j]
    (σ : T ⟶ T) (τ : V ⟶ V) (hσ : σ ≫ b = b) (h : j ≫ σ = τ ≫ j)
    (hf : (F.restrict j rfl).restrict τ
      (by rw [← Category.assoc, ← h, Category.assoc, hσ]) = F.restrict j rfl) :
    F.restrict σ hσ = F := by
  apply restrict_injective j
  change (F.restrict σ hσ).restrict j rfl = F.restrict j rfl
  rw [F.restrict_comp]
  rw [F.restrict_comp] at hf
  exact Eq.trans (by congr 1) hf

#print axioms fixed_of_base_change
end Bridge434.Cech.Datum.Frame
