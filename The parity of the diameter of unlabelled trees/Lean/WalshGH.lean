import WalshGrowth
import WalshWeak
import WalshEmpirical
import CodeAverage

open GromovHausdorff MeasureTheory Filter Topology
namespace Walsh
open Rose Code
noncomputable section
local instance : MeasurableSpace GHSpace := borel GHSpace
local instance : BorelSpace GHSpace := ⟨rfl⟩
local instance : Nonempty GHSpace := ⟨toGHSpace Unit⟩

/-- Uniform laws on free trees, and on each of the two centre classes.
For an empty finite set the fallback measure is supported by one point. -/
def treeLaw (n : ℕ) : ProbabilityMeasure GHSpace :=
  emp₂ (bicentralTrees n) (centralTrees n) (mapB edgeSpace)
    (mapC (toGHSpace Unit) vertexSpace) (toGHSpace Unit)

def oddLaw (n : ℕ) : ProbabilityMeasure GHSpace :=
  emp (bicentralTrees n) (mapB edgeSpace) (toGHSpace Unit)

def evenLaw (n : ℕ) : ProbabilityMeasure GHSpace :=
  emp (centralTrees n) (mapC (toGHSpace Unit) vertexSpace) (toGHSpace Unit)

/-- The two uniform samples are defined without a fallback for all sufficiently large n. -/
theorem eventual_nonempty : ∀ᶠ n : ℕ in atTop,
    (bicentralTrees n).Nonempty ∧ (centralTrees n).Nonempty := by
  obtain ⟨ρ,Cu,h⟩ := existence
  have hpos : 0 < Cu/2 := half_pos h.positive_constant
  filter_upwards [h.bicentral.eventually (lt_mem_nhds hpos),
    h.central.eventually (lt_mem_nhds hpos)] with n hb hc
  constructor
  · apply Finset.card_pos.mp
    rw [← Nat.cast_pos (α := ℝ), bicentralTrees_card]
    exact pos_of_mul_pos_right hb (mul_nonneg (by positivity) (pow_nonneg h.positive.le n))
  · apply Finset.card_pos.mp
    rw [← Nat.cast_pos (α := ℝ), centralTrees_card]
    exact pos_of_mul_pos_right hc (mul_nonneg (by positivity) (pow_nonneg h.positive.le n))

theorem transfer_test (μ : ProbabilityMeasure GHSpace)
    (hμ : Tendsto treeLaw atTop (𝓝 μ)) (f : GHSpace → ℝ)
    (hf : ∀ p, f p ∈ Set.Icc 0 1)
    (hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ p q, |f p-f q| ≤ L * dist p q) :
    Tendsto (fun n => ∫ p, f p ∂(oddLaw n)) atTop (𝓝 (∫ p, f p ∂μ)) ∧
    Tendsto (fun n => ∫ p, f p ∂(evenLaw n)) atTop (𝓝 (∫ p, f p ∂μ)) := by
  have hlim := weak_iff.mp hμ f hf hlip
  obtain ⟨L,hL,hfL⟩ := hlip
  let F := fun h p => f (edgeSpace h p)
  let G := fun h t => f (vertexSpace h t)
  have hmean : Tendsto (fun n => (sumB F n + sumC G n) / (b n+c n))
      atTop (𝓝 (∫ p, f p ∂μ)) := by
    apply hlim.congr'
    filter_upwards [eventual_nonempty, eventually_ge_atTop 2] with n hn h2
    rw [treeLaw, integral_emp₂ _ _ _ _ _ f hn.1, bicentralTrees_card,
      centralTrees_card,aggregateB, aggregateC _ _ _ _ h2]
  obtain ⟨ho,he⟩ := observable_transfer F G _ L hL (fun _ _ => hf _) (fun _ _ => hf _)
    (test_insertion f hL hf hfL) hmean
  constructor
  · apply ho.congr'
    filter_upwards [eventual_nonempty] with n hn
    rw [oddLaw, integral_emp _ _ _ f hn.1, bicentralTrees_card,aggregateB]
  · apply he.congr'
    filter_upwards [eventual_nonempty, eventually_ge_atTop 2] with n hn h2
    rw [evenLaw, integral_emp _ _ _ f hn.2, centralTrees_card,aggregateC _ _ _ _ h2]

/-- Every weak limit of the full sequence of scaled free trees is also
the weak limit of both parity-conditioned samples. The identification
of the unconditional limit uses Stufler, Theorem 1.1. -/
theorem scaling_transfer (μ : ProbabilityMeasure GHSpace)
    (hμ : Tendsto treeLaw atTop (𝓝 μ)) :
    Tendsto oddLaw atTop (𝓝 μ) ∧ Tendsto evenLaw atTop (𝓝 μ) :=
  ⟨weak_iff.mpr fun f hf hL => (transfer_test μ hμ f hf hL).1,
   weak_iff.mpr fun f hf hL => (transfer_test μ hμ f hf hL).2⟩

/-- Walsh's conjecture, with both counts taken on explicit free-tree codes. -/
theorem parity_ratio : Tendsto
    (fun n => ((centralTrees n).card : ℝ) / (bicentralTrees n).card)
      atTop (𝓝 1) := by
  simp only [centralTrees_card, bicentralTrees_card]
  exact walsh

end
end Walsh
