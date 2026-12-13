import HamiltonAbsBuild
import HamiltonAbsCover
import HamiltonAbsFinish
import HamiltonAbsLadderFinal
import HamiltonAbsSizes
namespace Q404
open scoped Classical
theorem hamiltonAbs {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop)
    (ν τ γ : ℝ) (d : ℕ) (hν : 0 < ν) (hτ : ν ≤ τ) (hγ : τ ≤ γ / 16)
    (hg : γ < 1) (hd : 8 ≤ d)
    (hn : 10^8 * (d:ℝ)^2 * ν⁻¹^6 * Real.log (Fintype.card α)^2 ≤ Fintype.card α)
    (hn' : 3 ≤ Fintype.card α) (ho : Robust E ν τ) (hi : Robust (flip E) ν τ)
    (hdo : MinDegree E γ) (hdi : MinDegree (flip E) γ) :
    ∃ S : Finset α, (S.card:ℝ) ≤ ν * Fintype.card α / 2 ∧
      ∀ σ : Equiv.Perm {i // i ∉ S}, (∀ i : {j // j ∉ S}, E i (σ i)) →
      (∀ T : Finset {i // i ∉ S}, (∀ i ∈ T, ∀ j ∈ T, σ.SameCycle i j → i=j) → T.card ≤ d) →
      ∃ ρ : Equiv.Perm α, (∀ i, E i (ρ i)) ∧ ∀ i j, ρ.SameCycle i j := by
  obtain ⟨m,k,hm,hb,hk,hsize⟩ := hamiltonSizes _ d ν τ γ hν hτ hγ hg hd hn hn'
  obtain ⟨K,hK,hc⟩ := findCover E γ hdo hdi (by linarith) m d hm hb
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hnK : K.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le
    (show 0 < d by omega) ((hc.covers a a).trans (Finset.card_filter_le ..)))
  let c := 100*(k+2)^2
  have hck : k+3 ≤ c := by dsimp [c]; have he := Nat.le_self_pow (show 2 ≠ 0 by decide) (k+2); omega
  have bound : ((10*c*(K.card+1):ℕ):ℝ) < ν*Fintype.card α := by
    apply lt_of_le_of_lt _ hsize
    dsimp [c]
    push_cast
    rw [← mul_assoc, show (10:ℝ)*100 = 1000 by norm_num]
    gcongr
  have small : ∀ B : Finset α, B.card ≤ 3*c*(K.card+1) →
      (B.card:ℝ)+100*((k:ℝ)+2)^2 < ν*Fintype.card α := by
    intro B hb'
    apply lt_of_le_of_lt _ bound
    have he : B.card+c ≤ 10*c*(K.card+1) := by
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at hb' ⊢
      omega
    dsimp [c] at he ⊢
    exact_mod_cast he
  have con : ∀ x y, x ≠ y → ∀ B : Finset α, B.card ≤ 3*c*(K.card+1) →
      ∃ U, Chain E x y U ∧ U.card ≤ c ∧ Disjoint (U \ {x,y}) B := by
    intro x y hxy B hb'
    obtain ⟨U,hu,huc,hud⟩ := robustChain E x y B k ν τ γ hxy hν hτ (by linarith) hk
      (by nlinarith [small B hb', Nat.cast_nonneg (α:=ℝ) k]) ho hdo hdi
    exact ⟨U,hu,by omega,hud⟩
  obtain ⟨x,y,S,hs,hsc,_⟩ := buildFlexible hc (show 2 ≤ c by omega)
    (fun p hp B hb' => by
      obtain ⟨t,T,ht,g,_,htc,htd⟩ := robustGadget E p.1 p.2 B k ν τ γ
        (hc.distinct p hp) hν hτ (by linarith) hk (small B hb') ho hi hdo hdi
      exact ⟨t,T,g.flex ht,htc,htd⟩) con K (Finset.Subset.refl _) hnK
  rw [Nat.mul_assoc] at hsc
  obtain ⟨T,ht,htc,htd⟩ := con y x hs.2.1.symm S (by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    omega)
  refine ⟨S ∪ T, ?_, finishAbs hc hs ht htd⟩
  have le : 2*(S ∪ T).card ≤ 10*c*(K.card+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
    have := Finset.card_union_le S T
    omega
  have le' := lt_of_le_of_lt (Nat.cast_le.mpr le) bound
  push_cast at le'
  linarith
#print axioms hamiltonAbs
end Q404

