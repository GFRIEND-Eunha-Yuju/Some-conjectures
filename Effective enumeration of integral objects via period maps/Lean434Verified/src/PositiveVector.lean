import HermiteStabilizer
import CechGK
import IntAffineFixed

open Filter OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External
open scoped Topology

namespace Bridge434.Cech
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

noncomputable def positiveVectorAction (E : IntermediateField ℚ ℂ) [NumberField E]
    (r : ℕ) : MulAction (GK E) (Fin r → qbar) where
  smul σ w := fun i => σ.val (w i)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem positive_vector (E : IntermediateField ℚ ℂ) [NumberField E]
    (B n : ℕ) (hB : (NumberField.discr E).natAbs ≤ B)
    {r : ℕ} (w : Fin r → qbar) (T : Set (Fin r → qbar))
    (ht : T.Finite) (hn : Nat.card T ≤ n)
    (hw : ∀ σ : GK E, (fun i => σ.val (w i)) ∈ T)
    (hu : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal E ι, g.val ∈ inertia p → ∀ i, (resK E ι g).val (w i) = w i) :
    ∀ i, (w i : ℂ) ∈ commonField B (n * Module.finrank ℚ E) := by
  letI := positiveVectorAction E r
  have hi : (MulAction.stabilizer (GK E) w).index ≤ n := by
    rw [MulAction.index_stabilizer]
    have hs : MulAction.orbit (GK E) w ⊆ T := by
      rintro _ ⟨σ, rfl⟩
      exact hw σ
    letI := ht.fintype
    exact (Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)).trans hn
  have hall : ∀ᶠ σ : GK E in 𝓝 1, ∀ i ∈ (Set.univ : Set (Fin r)), σ.val (w i) = w i := by
    apply (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set (Fin r)).Finite)).mpr
    exact fun i _ => eventually_fix E (w i)
  have hopen : IsOpen (MulAction.stabilizer (GK E) w : Set (GK E)) := by
    apply Subgroup.isOpen_of_mem_nhds
    exact hall.mono fun σ hσ => show (fun i => σ.val (w i)) = w from
      funext fun i => hσ i (Set.mem_univ i)
  have hlocal : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal E ι, g.val ∈ inertia p → resK E ι g ∈ MulAction.stabilizer (GK E) w :=
    fun p hp ι g hg => funext (hu p hp ι g hg)
  intro i
  rw [← forall_GK_apply_eq_iff]
  intro σ hσ
  obtain ⟨τ, hτ, he⟩ := common_fixes_relative E B n hB
    (MulAction.stabilizer (GK E) w) hopen hi hlocal hσ
  change τ.val = σ at he
  subst σ
  change (fun j => τ.val (w j)) = w at hτ
  exact congrFun hτ i

#print axioms positive_vector
end Bridge434.Cech
