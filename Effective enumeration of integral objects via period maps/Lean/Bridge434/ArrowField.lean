import HermiteStabilizer
import ArrowRigidity
import HermiteUniform

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External

theorem finite_arrows_fixed (K : IntermediateField ℚ ℂ) [NumberField K]
    (b d : ℕ) (hb : (NumberField.discr K).natAbs ≤ b)
    {T : Type*} [Finite T] [MulAction (GK K) T] (ht : Nat.card T ≤ d)
    (t : T) (ho : IsOpen (MulAction.stabilizer (GK K) t : Set (GK K)))
    (hu : ∀ (p : Nat.Primes), b < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal K ι, g.val ∈ inertia p → resK K ι g • t = t)
    (σ : GK K) (hσ : σ.val ∈ GK (commonField b (d * Module.finrank ℚ K))) :
    σ • t = t := by
  have hi : (MulAction.stabilizer (GK K) t).index ≤ d := by
    rw [MulAction.index_stabilizer]
    exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ht
  obtain ⟨τ, hτ, he⟩ := common_fixes_relative K b d hb
    (MulAction.stabilizer (GK K) t) ho hi hu hσ
  have h : τ = σ := Subtype.ext he
  subst τ
  exact hτ

#print axioms finite_arrows_fixed
end Q478.External
