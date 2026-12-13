import WalshGH
import WalshFrequency
import WalshTV
import CodeEvent
import CodeRecover
open Filter Topology Finset
namespace Walsh
open Code
open scoped Classical
noncomputable section

/-- A decoder is free to choose any labelling at a given height and size.
All labels must be attained once the height reaches the size. -/
def ReadsRemainder (R : (Σ h, CentralType h) → Option RootCode) : Prop :=
  ∀ t : RootCode, ∀ h, t.1 ≤ h → ∀ m,
    ∃ s ∈ root (layer h).low t.1, ∀ p ∈ bicentric h m,
      R ⟨h+1,p.toMultiset+s⟩ = some t

def remainderMass (R : (Σ h, CentralType h) → Option RootCode)
    (n : ℕ) := frequency (centralTrees n) R

theorem remainder_bound (R : (Σ h, CentralType h) → Option RootCode)
    (hR : ReadsRemainder R) (n : ℕ) (t : RootCode) :
    decor bHeight c n t.1 ≤ remainderMass R n (some t) := by
  have ht : 0 < t.1 := ((layer t.1).pos t.2.val).trans_eq (((layer t.1).mem t.1 _).mp t.2.property)
  unfold decor remainderMass frequency
  rw [centralTrees_card]
  refine div_le_div_of_nonneg_right ?_ (sum_nonneg fun h _ => cHeight_nonneg n h)
  by_cases hkn : t.1 ≤ n
  · exact event_count n t.1 ht hkn (fun x => R x = some t)
      (fun h hh => hR t h hh (n-t.1))
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hkn)]
    have hz : bt bHeight 0 t.1 = 0 :=
      sum_eq_zero (fun h _ => bHeight_eq_zero 0 h (Nat.zero_le _))
    rw [hz]
    positivity

/-- Total variation convergence, in the equivalent form that the sum
of all absolute atom errors vanishes, including the cemetery atom. -/
theorem remainder_law :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasSum (limitMass ρ) 1 ∧
      ∀ R, ReadsRemainder R →
        Tendsto (fun n => ∑' t, |remainderMass R n t - limitMass ρ t|) atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρ',hs,_,h⟩ := residual_tv
  refine ⟨ρ,hρ,hρ',hs,fun R hR => h (remainderMass R) ?_⟩
  filter_upwards [eventual_nonempty] with n hn
  exact ⟨frequency_mass _ _ hn.2,frequency_nonneg _ _ _,remainder_bound R hR n⟩
theorem recovered_remainder :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ HasSum (limitMass ρ) 1 ∧
      ∀ labels : Labelling, Tendsto
        (fun n => ∑' t, |remainderMass (recoverWith labels) n t - limitMass ρ t|)
          atTop (𝓝 0) := by
  obtain ⟨ρ,hρ,hρ',hs,h⟩ := remainder_law
  exact ⟨ρ,hρ,hρ',hs,fun labels => h _ (recoverWith_event labels)⟩

end
end Walsh
