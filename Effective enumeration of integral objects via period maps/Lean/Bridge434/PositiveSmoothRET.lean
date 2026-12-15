import PositiveSmoothRETBase
import PositiveSmoothRETField
import PositiveSmoothRETModel

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem smoothRET [FiniteRET] {X : SFT (Sp ℂ)} [Smooth X.π] {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    (f : E → X.pt s) (hp : IsProperMap f) (hl : IsLocalHomeomorph f) :
    ∃ (Y : SFT (Sp ℂ)) (p : Y ⟶ X) (e : E ≃ₜ Y.pt s),
      IsFinite p.hom ∧ Etale p.hom ∧ p.pt ∘ e = f := by
  obtain ⟨R,hR,A,ha,hc⟩ := smoothRETModel X
  obtain ⟨K,hK,hk,hsub⟩ := positiveSmoothRET_countable_field R
  let i : R →+* K :=
    { toFun := fun x => ⟨x.val,hsub x.val x.property⟩
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let u := Sp.map (algebraMap K ℂ)
  let v := Sp.map i
  have he : Sp.map (algebraMap R ℂ) = u ≫ v := by
    unfold u v
    rw [← Sp.map_comp]
    rfl
  rw [he] at hc
  obtain ⟨a⟩ := hc
  obtain ⟨b⟩ := smoothRETFactor a
  have : Smooth (A.baseChange v).π :=
    MorphismProperty.of_isPullback (P := @Smooth) (A.cart v).pb ha
  exact smoothRETBase b f hp hl

#print axioms smoothRET
end
end Positive

