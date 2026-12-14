import Mathlib
import Q473.Limit.Isogeny
import Q473.Limit.Padic
import Q473.Rank.IntegralAction

/-! A single explicit isogeny input for each invariant open sublattice. -/

namespace Q473.Limit

open Q473.Rank

variable {p : ℕ} [Fact p.Prime] {I N σ : Type} [Fintype I] [Fintype N] [Fintype σ]

theorem padicLattice_preserved (A : σ → Matrix N N ℤ) (c : I → I → σ → ℤ_[p]) :
    Set.MapsTo (integralBlockAction A (algebraMap ℤ_[p] ℚ_[p]) c)
      (padicLattice p (I × N)) (padicLattice p (I × N)) := by
  intro x hx
  obtain ⟨v, hv⟩ := (padicLatticeEquiv p (I × N)).surjective ⟨x, hx⟩
  have he : (algebraMap ℤ_[p] ℚ_[p]) ∘ v = x :=
    congrArg (fun t : ↥(padicLattice p (I × N)) => t.val) hv
  rw [← he, integralBlockAction_map]
  exact (padicLatticeEquiv p (I × N) (integralBlockAction A (RingHom.id ℤ_[p]) c v)).property

/-- The quotient map and its reverse compose to multiplication by the depth.
The small isogeny has bounded cokernel, and its composite with the reverse
map is a block endomorphism in the chosen model. -/
def HasIsogenyData (A : σ → Matrix N N ℤ) (S : Set ↥(padicLattice p (I × N)))
    (k C : ℕ) : Prop :=
  ∃ (q q' α : Module.End ℤ_[p] (I × N → ℤ_[p])) (a : ℕ)
    (c : I → I → σ → ℤ_[p]),
    (∀ x, q' (q x) = (p ^ k) • x) ∧ (∀ y, q (q' y) = (p ^ k) • y) ∧
    Nat.card ((I × N → ℤ_[p]) ⧸ LinearMap.range α) = p ^ a ∧ p ^ a ≤ C ∧
    (∀ x, torsionReduction (p ^ k) q
      ((multipleLattice ℤ_[p] (I × N → ℤ_[p]) (p ^ k)).mkQ x) = 0 ↔
      padicLatticeEquiv p (I × N) x ∈ S) ∧
    (∀ x, integralBlockAction A (RingHom.id ℤ_[p]) c x = q' (α x))

theorem image_bounds_of_padic_isogeny (A : σ → Matrix N N ℤ)
    (S : Set ↥(padicLattice p (I × N))) (k C : ℕ) (h : HasIsogenyData A S k C) :
    ∃ c : I → I → σ → ℤ_[p],
      (∀ x ∈ S, ∃ y, (latticeBlockAction A (algebraMap ℤ_[p] ℚ_[p]) _
        (padicLattice_preserved A) c y : I × N → ℚ_[p]) =
        (p : ℚ_[p]) ^ Nat.log p C • (x : I × N → ℚ_[p])) ∧
      Set.range (latticeBlockAction A (algebraMap ℤ_[p] ℚ_[p]) _
        (padicLattice_preserved A) c) ⊆ S := by
  obtain ⟨q, q', α, a, c, hl, hr, hc, hb, hs, hm⟩ := h
  have hcancel : Function.Injective (fun x : I × N → ℤ_[p] => (p ^ k) • x) := by
    intro x y he
    funext j
    have hj : (p ^ k) • x j = (p ^ k) • y j := congrFun he j
    rw [nsmul_eq_mul, nsmul_eq_mul] at hj
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)) hj
  refine exists_image_bounds_of_isogeny (K := ℚ_[p]) (padicLattice p (I × N)) S
    (padicLatticeEquiv p (I × N)) (padicLatticeEquiv_nsmul p (I × N))
    q q' α (Fact.out : p.Prime).one_lt hcancel hl hr hc hb _ rfl hs
    (latticeBlockAction A (algebraMap ℤ_[p] ℚ_[p]) _ (padicLattice_preserved A)) ?_
  refine ⟨c, fun x => Subtype.ext ?_⟩
  change integralBlockAction A (algebraMap ℤ_[p] ℚ_[p]) c ((algebraMap ℤ_[p] ℚ_[p]) ∘ x) =
    (algebraMap ℤ_[p] ℚ_[p]) ∘ (q' (α x))
  rw [integralBlockAction_map, hm]

end Q473.Limit
