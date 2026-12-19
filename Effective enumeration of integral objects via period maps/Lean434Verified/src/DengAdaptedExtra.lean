import DengProlongProduct
import DengExtraBoundary

/-! # Adapted lengths after removing additional boundary components -/
noncomputable section
open Filter Topology AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry

namespace Positive.Active.Deng.MetricCocycle

/-- The inclusion of the full boundary complement into the selected one. -/
def forgetOff {Y : SchFT ℂ} {D E : Set Y.X} (i : D ⊆ E) (p : Off E) : Off D :=
  ⟨p.val, fun hd => p.property (i hd)⟩

/-- An adapted positive length stays adapted on the smaller complement. At a
new boundary point the original length is still defined and continuous. -/
theorem Adapted.extra {Y : SchFT ℂ} {D E : Set Y.X} {V : Set Y.ratPt} {l : Off D → ℝ}
    (i : D ⊆ E) (hE : SNC Y.π E) (hD : SNC Y.π D) (hl : ∀ p, 0 < l p)
    (hc : ∀ p : Off D, p.val ∈ V → ContinuousAt l p) (ha : Adapted D V l) :
    Adapted E V (l ∘ forgetOff i) := by
  intro y hy he b
  have small {F : Set Y.X} (hF : IsClosed F) (hf : y.val.support ∈ F) (a : Equation F y) :
      ∀ᶠ p in punct F y, a.radius p.val < 1 := by
    have ht := a.holAt_evalFn.continuousAt.tendsto.norm.comp (punct_nhds F y)
    rw [a.evalFn_zero hF hf, norm_zero] at ht
    exact ht.eventually_lt_const zero_lt_one
  have hpos : ∀ᶠ p in punct E y, 0 < b.radius p.val :=
    (punct_val E y).eventually (b.pos hE.isClosed)
  by_cases hd : y.val.support ∈ D
  · have ht : Tendsto (forgetOff i) (punct E y) (punct D y) := by
      apply tendsto_comap_iff.mpr
      exact (punct_val E y).mono_right (nhdsWithin_mono _ (fun _ hp h => hp (i h)))
    obtain ⟨a⟩ := equation_exists hD.isCartier y
    obtain ⟨hs, α, B, hα, hB, hb⟩ := ha y hy hd a
    obtain ⟨K, hK, hk⟩ := a.extra_bound b i
    have hbound := (punct_nhds E y).eventually hk
    constructor
    · refine hs.pullback_dvd ht hK (N := 1) one_pos hpos ?_
      filter_upwards [hbound] with p hp
      rw [pow_one]; exact hp
    · -- Normalize before using the order-reversing power of the radius.
      let β := max 0 α
      have hβ : 0 ≤ β := le_max_left _ _
      have hnorm : ∀ᶠ p in punct D y, (l p)⁻¹ ≤ B * a.radius p.val ^ (-β) := by
        filter_upwards [hb, (punct_val D y).eventually (a.pos hD.isClosed),
          small hD.isClosed hd a] with p hp h0 h1
        exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
          h0 h1.le (neg_le_neg (le_max_right 0 α))) hB.le)
      have hi := inv_pos.mpr hK
      refine ⟨β, B * (K⁻¹) ^ (-β), max_lt zero_lt_one hα,
        mul_pos hB (Real.rpow_pos_of_pos hi _), ?_⟩
      filter_upwards [ht.eventually hnorm, hbound, hpos] with p hp hk' h0
      rw [mul_assoc, ← Real.mul_rpow hi.le h0.le]
      exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hi h0)
        ((inv_mul_le_iff₀ hK).mpr hk') (neg_nonpos.mpr hβ)) hB.le)
  · let q : Off D := ⟨y, hd⟩
    have ht : Tendsto (forgetOff i) (punct E y) (𝓝 q) :=
      tendsto_subtype_rng.mpr (punct_nhds E y)
    have tl := (hc q hy).tendsto.comp ht
    constructor
    · intro ε hε
      have hB := add_pos (hl q) zero_lt_one
      refine ⟨l q + 1, hB, ?_⟩
      filter_upwards [tl.eventually_lt_const (lt_add_one _), hpos, small hE.isClosed he b]
        with p hp h0 h1
      have hu := Real.rpow_le_rpow_of_exponent_ge h0 h1.le (neg_nonpos.mpr hε.le)
      rw [Real.rpow_zero] at hu
      exact hp.le.trans (le_mul_of_one_le_right hB.le hu)
    · refine ⟨0, (l q)⁻¹ + 1, zero_lt_one, add_pos (inv_pos.mpr (hl q)) zero_lt_one, ?_⟩
      filter_upwards [(tl.inv₀ (hl q).ne').eventually_lt_const (lt_add_one _)] with p hp
      rw [neg_zero, Real.rpow_zero, mul_one]
      exact hp.le

end Positive.Active.Deng.MetricCocycle
end
