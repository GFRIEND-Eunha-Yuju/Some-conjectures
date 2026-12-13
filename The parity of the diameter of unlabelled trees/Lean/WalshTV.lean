import WalshFacts
import CodeTrees

namespace Walsh
open Filter Topology Finset
noncomputable section

abbrev RootCode := Σ k : ℕ, ↥((Code.layer k).full k)

def limitMass (ρ : ℝ) : Option RootCode → ℝ
  | none => 0
  | some t => ρ^t.1

def recoverMass (n : ℕ) : Option RootCode → ℝ
  | none => 0
  | some t => decor bHeight c n t.1

theorem mass_sum {ρ : ℝ} (hρ : 0 < ρ) (hs : HasSum (fun k => r k * ρ^k) 1) :
    HasSum (limitMass ρ) 1 := by
  apply ((Option.some_injective RootCode).hasSum_iff (f := limitMass ρ) ?_).mp
  · let f : RootCode → ℝ := fun t => ρ^t.1
    have hm (k : ℕ) : (∑' t : ↥((Code.layer k).full k), f ⟨k,t⟩) = r k * ρ^k := by
      rw [tsum_fintype]
      simp [f, Code.full_card, rLe_eq_r k k (by omega)]
    have hh : Summable f := by
      apply (summable_sigma_of_nonneg (f := f) (fun t => pow_nonneg hρ.le t.1)).mpr
      refine ⟨fun k => (hasSum_fintype _).summable, ?_⟩
      simp only [hm]
      exact hs.summable
    change HasSum f 1
    have he := hh.tsum_sigma
    simp only [hm, hs.tsum_eq] at he
    exact he ▸ hh.hasSum
  · rintro (_|t) h
    · rfl
    · exact (h ⟨t,rfl⟩).elim

theorem residual_tv :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasSum (limitMass ρ) 1 ∧
      Tendsto (fun n => ∑ k ∈ range (n+1), r k * decor bHeight c n k) atTop (𝓝 1) ∧
      ∀ p : ℕ → Option RootCode → ℝ,
        (∀ᶠ n in atTop, HasSum (p n) 1 ∧ 0 ≤ p n none ∧
          ∀ t : RootCode, decor bHeight c n t.1 ≤ p n (some t)) →
        Tendsto (fun n => ∑' t, |p n t - limitMass ρ t|) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hρ', hs, hq, ht⟩ := residual_law
  have hu := mass_sum hρ hs
  refine ⟨ρ, hρ, hρ', hu, ht, ?_⟩
  intro p hp
  let g := fun n t => min (recoverMass n t) (limitMass ρ t)
  have hnn (n t) : 0 ≤ g n t := by
    cases t with
    | none => simp [g, recoverMass, limitMass]
    | some t =>
      exact le_min (div_nonneg (bt_nonneg bHeight_nonneg _ _)
        (sum_nonneg fun i _ => cHeight_nonneg _ i)) (pow_nonneg hρ.le _)
  have hub (n t) : ‖g n t‖ ≤ limitMass ρ t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn n t)]
    exact min_le_right _ _
  have ht' : Tendsto (fun n => ∑' t, g n t) atTop (𝓝 (∑' t, limitMass ρ t)) := by
    apply tendsto_tsum_of_dominated_convergence hu.summable _ (Eventually.of_forall hub)
    rintro (_|t)
    · simp [g, recoverMass, limitMass]
    · simpa [g, recoverMass, limitMass] using ((hq t.1).min (tendsto_const_nhds (x := ρ^t.1)))
  rw [hu.tsum_eq] at ht'
  have hlim := (ht'.const_mul 2).const_sub (1+1)
  norm_num at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => tsum_nonneg (fun _ => abs_nonneg _)) ?_
  filter_upwards [hp] with n hn
  have hgl (t : Option RootCode) : g n t ≤ p n t := by
    refine (min_le_left _ _).trans ?_
    cases t with
    | none => exact hn.2.1
    | some t => exact hn.2.2 t
  have hsum := ((hn.1.add hu).sub
    ((Summable.of_norm_bounded hu.summable (hub n)).hasSum.mul_left 2))
  have hlt (t) : |p n t - limitMass ρ t| ≤ p n t + limitMass ρ t - 2*g n t := by
    have hgu : g n t ≤ limitMass ρ t := min_le_right _ _
    exact abs_sub_le_iff.mpr ⟨by linarith [hgl t], by linarith [hgl t]⟩
  have ha := Summable.of_nonneg_of_le (fun t => abs_nonneg _) hlt hsum.summable
  exact (ha.tsum_le_tsum hlt hsum.summable).trans_eq (by convert hsum.tsum_eq using 1; norm_num)
end
end Walsh

