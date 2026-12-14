import Q474.Counter.TimeHeight
import Q474.Arithmetic.ExpandingProduct

/-! Forget the time exponent in the graph estimate. Several monomials
can project to the same element of the polynomial-coefficient support. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Arithmetic
open scoped NumberField Classical

namespace Q474.Counter
variable {K Γ α : Type} [Field K] [NumberField K] [CommGroup Γ] [Fintype α] {n : ℕ}

theorem supportPowers_time (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ)
    (g : α → K) (S : Finset (Option α → ℤ))
    (h : ∀ a ∈ P.coeff.support, ∃ u ∈ S, χ a = ∏ j, g j ^ u (some j))
    (m : ℕ) (hm : 0 < m) :
    absoluteHeight (supportPowers χ P m) ≤
      projectiveHeight (fun u : ↥S => (m : K) ^ u.val none * (∏ j, g j ^ u.val (some j)) ^ m) +
      (∑ u : ↥S, ((u.val none).natAbs : ℝ)) * Real.log m := by
  have hc := (abs_sub_le_iff.mp (remove_time_height
    (fun u : ↥S => u.val none) (fun u : ↥S => ∏ j, g j ^ u.val (some j)) m hm)).2
  have hp : projectiveHeight (fun u : ↥S => (∏ j, g j ^ u.val (some j)) ^ m) =
      (m : ℝ) * projectiveHeight (fun u : ↥S => ∏ j, g j ^ u.val (some j)) := by
    rw [projectiveHeight_eq (Set.finite_range _), projectiveHeight_eq (Set.finite_range _)]
    change Height.logHeight ((fun u : ↥S => ∏ j, g j ^ u.val (some j)) ^ m) / _ = _
    rw [Height.logHeight_pow, mul_div_assoc]
  have hi : projectiveHeight (supportPowers χ P m) ≤
      projectiveHeight (fun u : ↥S => (∏ j, g j ^ u.val (some j)) ^ m) := by
    apply projectiveHeight_mono (Set.finite_range _)
    rintro _ ⟨a,rfl⟩
    obtain ⟨u,hu,he⟩ := h a.val a.property
    exact ⟨⟨u,hu⟩,congrArg (fun x => x ^ m) he.symm⟩
  rw [projectiveHeight_eq (Set.finite_range (supportPowers χ P m)), hp] at hi
  unfold absoluteHeight
  linarith only [hi,hc]

theorem supportPowers_total (χ : Γ →* K) (P : Fin n → MonoidAlgebra (Polynomial K) Γ)
    (g : α → K) (S : Fin n → Finset (Option α → ℤ))
    (h : ∀ i, ∀ a ∈ (P i).coeff.support, ∃ u ∈ S i, χ a = ∏ j, g j ^ u (some j))
    (m : ℕ) (hm : 0 < m) (upper loss : ℝ)
    (hb : (∑ i, projectiveHeight (fun u : ↥(S i) =>
      (m : K) ^ u.val none * (∏ j, g j ^ u.val (some j)) ^ m)) ≤ upper + loss) :
    (∑ i, absoluteHeight (supportPowers χ (P i) m)) ≤
      upper + (loss + (∑ i, ∑ u : ↥(S i), ((u.val none).natAbs : ℝ)) * Real.log m) := by
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => supportPowers_time χ (P i) g (S i) (h i) m hm)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  rw [← add_assoc]
  exact hs.trans (add_le_add hb le_rfl)

end Q474.Counter
