import PositiveSpreadFinite
import PositiveSpreadTarget
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Spread

namespace Positive
noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

abbrev parameterTower := (RingTower.fg qbar ℂ).spec

def parameterMap (i : WithTop (Finset ℂ)) : parameterTower.obj i ⟶ Sp qbar :=
  WithTop.recTopCoe (Sp.map (algebraMap qbar ℂ))
    (fun s => Sp.map (algebraMap qbar (Algebra.adjoin qbar (s : Set ℂ)))) i

theorem fixed_parameter (c : Finset ℂ) :
    FixedBase parameterTower (fun i : Scope c => parameterMap i.idx) := by
  have hb (i : WithTop (Finset ℂ)) :
      parameterTower.map bot_le ≫ parameterMap ⊥ = parameterMap i := by
    induction i using WithTop.recTopCoe <;> exact (Sp.map_comp ..).symm
  intro i j h
  dsimp only
  rw [← hb i.idx, ← Category.assoc, parameterTower.map_comp, hb]

abbrev parameterNode (Z : SchFT qbar) (c : Finset ℂ) :=
  (fixed_parameter c).baseChange Z (sft_fp Z)

theorem parameter_projection (Z : SchFT qbar) {c : Finset ℂ} {i j : Scope c} (h : i ≤ j) :
    ((parameterNode Z c).cart h).hom ≫ (Z.cart (parameterMap i.idx)).hom =
      (Z.cart (parameterMap j.idx)).hom :=
  (fixed_parameter c).unif_comp (fun i => Z.cart (parameterMap i.idx)) (sft_fp Z) h

theorem recover_node {Z B C E : Scheme.{0}} {b : E ⟶ Z} {ρ : E ⟶ B}
    {π : Z ⟶ C} {α : B ⟶ C}
    (sq : IsPullback b ρ π α) {z : C ⟶ B} (hz : z ≫ α = 𝟙 _) :
    ∃ t : Z ⟶ E, IsPullback t π ρ z ∧ t ≫ b = 𝟙 Z := by
  have w : 𝟙 Z ≫ π = (π ≫ z) ≫ α := by rw [Category.assoc,hz,Category.comp_id,Category.id_comp]
  let t := sq.lift (𝟙 Z) (π ≫ z) w
  have tb : t ≫ b = 𝟙 Z := sq.lift_fst ..
  have tr : t ≫ ρ = π ≫ z := sq.lift_snd ..
  refine ⟨t,IsPullback.of_right ?_ tr sq,tb⟩
  rw [tb,hz]
  exact .of_horiz_isIso ⟨by simp⟩

#print axioms parameter_projection
#print axioms recover_node
end
end Positive
