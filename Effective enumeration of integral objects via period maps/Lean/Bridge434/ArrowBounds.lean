import ArrowAway
import ArrowDegree

open NumberField
namespace Q478.External

set_option synthInstance.maxSize 1500
set_option maxHeartbeats 4600000

/-- The field of definition of an arrow has bounded degree and is
unramified at every prime outside the denominator. -/
theorem arrow_field_bounds {K E A Ω : Type} [Field K] [Field E] [Algebra K E]
    [NumberField K] [NumberField E] [IsGalois K E]
    [CommRing A] [Algebra (𝓞 K) A] (d : 𝓞 K)
    {B : Type} [CommRing B] [Algebra (𝓞 K) B] [IsLocalization.Away d B]
    [Algebra B A] [IsScalarTower (𝓞 K) B A] [Module.Finite B A]
    [Algebra.FormallyUnramified B A] (φ : A →ₐ[𝓞 K] E)
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (arrows : Finset (A →ₐ[𝓞 K] Ω)) (complete : ∀ f : A →ₐ[𝓞 K] Ω, f ∈ arrows) :
    let L := IntermediateField.adjoin K (Set.range φ)
    Module.finrank ℚ L ≤ Module.finrank ℚ K * arrows.card ∧
    ∀ q : Ideal (𝓞 L), q.IsPrime → q ≠ ⊥ → algebraMap (𝓞 K) (𝓞 L) d ∉ q →
      q.ramificationIdx (𝓞 K) = 1 := by
  let L := IntermediateField.adjoin K (Set.range φ)
  constructor
  · rw [← Module.finrank_mul_finrank ℚ K L]
    exact Nat.mul_le_mul_left _ (arrow_degree φ arrows.card arrows complete le_rfl)
  intro q hq hne hd
  obtain ⟨⟨w, hw, ho⟩⟩ := (inferInstance : Nonempty (q.primesOver (𝓞 E)))
  have hwne := Ideal.ne_bot_of_liesOver_of_ne_bot hne w
  have hdw : algebraMap (𝓞 K) (𝓞 E) d ∉ w := by
    rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) (𝓞 E)]
    rw [w.over_def q] at hd
    exact hd
  have hu := unramified_away_arrow (B := B) w hwne d hdw φ
  change (w.under (𝓞 L)).ramificationIdx (𝓞 K) = 1 at hu
  rwa [← w.over_def q] at hu

#print axioms arrow_field_bounds
end Q478.External
