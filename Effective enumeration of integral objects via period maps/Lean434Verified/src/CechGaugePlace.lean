import CechTwistSheets

open AlgebraicGeometry CategoryTheory NumberField IntermediateField Q478.Forms
open Bridge434.Inertia
namespace Bridge434.Cech.Twist
noncomputable section
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
variable {K M : Type} [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] {B C A : Type}

def goodSheet (v : Ideal (𝓞 K)) (H : Subgroup (M ≃ₐ[K] M)) (l : List A)
    (y : A → M) : Prop :=
  ∃ (p : Ideal (𝓞 (fixedField H))) (_ : p.IsPrime),
    p.LiesOver v ∧ p.ramificationIdx (𝓞 K) = 1 ∧
    ∀ a ∈ l, ∃ z : fixedField H, (z : M) = y a ∧ integralAt p z

variable [MulAction (M ≃ₐ[K] M) B] [MulAction (M ≃ₐ[K] M) C]

theorem goodSheet_iff (v : Ideal (𝓞 K)) (b : B) (l : List A) (f : A → sheetAlgebra K M B) :
    goodSheet v (MulAction.stabilizer (M ≃ₐ[K] M) b) l (fun a => (f a).val b) ↔
    ∃ (p : Ideal (𝓞 (fixedField (MulAction.stabilizer (M ≃ₐ[K] M) b)))) (_ : p.IsPrime),
      p.LiesOver v ∧ p.ramificationIdx (𝓞 K) = 1 ∧
      ∀ z ∈ (l.map f).map (sheetEvaluation K M b), integralAt p z := by
  constructor
  · rintro ⟨p, hp, ho, he, hi⟩
    refine ⟨p, hp, ho, he, ?_⟩
    intro z hz
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨w, hw, hw'⟩ := hi a ha
    have eq : w = sheetEvaluation K M b (f a) := Subtype.ext hw
    exact eq ▸ hw'
  · rintro ⟨p, hp, ho, he, hi⟩
    exact ⟨p, hp, ho, he, fun a ha => ⟨sheetEvaluation K M b (f a), rfl,
      hi _ (List.mem_map.mpr ⟨f a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩)⟩⟩

theorem sheet_stabilizer_eq (e : B ≃ C)
    (he : ∀ (σ : M ≃ₐ[K] M) b, e (σ • b) = σ • e b) (b : B) :
    MulAction.stabilizer (M ≃ₐ[K] M) (e b) = MulAction.stabilizer (M ≃ₐ[K] M) b := by
  ext σ
  change σ • e b = e b ↔ σ • b = b
  rw [← he, e.injective.eq_iff]

#print axioms goodSheet_iff
end
end Bridge434.Cech.Twist
