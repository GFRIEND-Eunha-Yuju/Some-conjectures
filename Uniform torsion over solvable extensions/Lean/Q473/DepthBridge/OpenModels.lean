import Mathlib
import Q473.DepthBridge.FiniteModels
import Q473.DepthBridge.OpenIndex
import Q473.DepthBridge.BlockTopology
import Q473.DepthBridge.TrivialRanks
import Q473.DepthBridge.TrivialLevel

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank

variable {p : ℕ} [Fact p.Prime] {N σ : Type} [Fintype N] [DecidableEq N] [Fintype σ]

def OpenIsogenyBounds (A : σ → Matrix N N ℤ)
    (family : Set (Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))) : Prop :=
  ∀ r B : ℕ, 0 < r → 0 < B → letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r;
    ∃ C : ℕ, ∀ H ∈ family, ∀ U : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]), U ≤ H →
    0 < U.relIndex H → U.relIndex H ≤ B → IsOpen ((U.comap H.subtype : Subgroup H) : Set H) →
    ∀ (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) (k : ℕ), 0 < k →
    let S := thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k
    (∀ g ∈ U, Set.MapsTo (g • ·) S S) → HasIsogenyData A S k C

theorem isogenyData_mono {I : Type} [Fintype I] {A : σ → Matrix N N ℤ}
    {S : Set ↥(padicLattice p (I × N))} {k C D : ℕ}
    (h : HasIsogenyData A S k C) (hle : C ≤ D) : HasIsogenyData A S k D := by
  obtain ⟨q, q', α, a, c, hl, hr, hm, hb, hs, he⟩ := h
  exact ⟨q, q', α, a, c, hl, hr, hm, hb.trans hle, hs, he⟩

theorem isogenyBounds_of_open (A : σ → Matrix N N ℤ)
    (family : Set (Subgroup (Matrix.GeneralLinearGroup N ℤ_[p])))
    (hid : ∀ r : ℕ, 0 < r → ∃ c : Fin r → Fin r → σ → ℤ_[p],
      ∀ x, integralBlockAction A (RingHom.id ℤ_[p]) c x = x)
    (h : OpenIsogenyBounds A family) : IsogenyBounds A family := by
  intro r B
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, ?_⟩
    intro H _ U _ _ _ W k
    exact fun _ => isogenyData_zero_rank A W k
  letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
  obtain ⟨C, hC⟩ := h r (B+1) hr (Nat.succ_pos _)
  refine ⟨max C 1, ?_⟩
  intro H hH U hU hpos hindex W k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun _ => isogenyData_mono (isogenyData_zero_level A r W (hid r hr)) (le_max_right _ _)
  intro S hstable
  obtain ⟨V, hV, hvpos, hle, hopen, hvs⟩ := exists_open_stabilizer
    (block_continuous p N r) H U hU hpos S (thickening_closed p N r W k) hstable
  exact isogenyData_mono
    (hC H hH V hV hvpos (hle.trans (hindex.trans (Nat.le_succ B))) hopen W k hk hvs)
    (le_max_left _ _)

end Q473.DepthBridge
