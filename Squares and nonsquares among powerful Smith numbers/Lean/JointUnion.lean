import JointBad

namespace Smith.J
open Finset

def Bad (c : Fin 14 → ℕ) (K Q X Y Z D : ℕ) : Prop := ∃ i, ¬Safe (c i) K Q X Y Z D

instance badDecidable (c : Fin 14 → ℕ) (K Q X Y Z D : ℕ) :
    Decidable (Bad c K Q X Y Z D) := by
  unfold Bad
  infer_instance

theorem joint_union (c : Fin 14 → ℕ) (K Q Y Z D : ℕ) (hK : 0<K) (hQ : 0<Q)
    (hd : K∣Q) (hc : ∀ i, Nat.Coprime (c i) Q) (H : ℝ)
    (hH : ((Y:ℝ)+D+4)/Q ≤ H/K) :
    (((Finset.range Q).filter (fun X => Bad c K Q X Y Z D)).card : ℝ) / Q ≤
      (∑ i, (2*((c i:ℝ)+1)*H + 8*(c i:ℝ)))/K := by
  let T := fun i => (range Q).filter fun X => ¬ Safe (c i) K Q X Y Z D
  have sub : (range Q).filter (fun X => Bad c K Q X Y Z D) ⊆ univ.biUnion T := by
    intro x hx
    obtain ⟨xm, i, xi⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨xm, xi⟩⟩
  have b : ((range Q).filter (fun X => Bad c K Q X Y Z D)).card ≤ ∑ i, (T i).card :=
    (card_le_card sub).trans card_biUnion_le
  have br : (((range Q).filter (fun X => Bad c K Q X Y Z D)).card : ℝ) ≤
      ∑ i, ((T i).card : ℝ) := by exact_mod_cast b
  refine (div_le_div_of_nonneg_right br (Nat.cast_nonneg Q)).trans ?_
  rw [Finset.sum_div, Finset.sum_div]
  apply sum_le_sum
  intro i _
  refine (joint_bad (c i) K Q Y Z D hK hQ hd (hc i)).trans ?_
  rw [mul_div_assoc (2*((c i:ℝ)+1)) _ (Q:ℝ), add_div (2*((c i:ℝ)+1)*H),
    mul_div_assoc (2*((c i:ℝ)+1)) H (K:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*((c i:ℝ)+1) by positivity)) le_rfl

end Smith.J

