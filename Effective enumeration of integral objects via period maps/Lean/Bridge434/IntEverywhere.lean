import IntAway
import IntBadInput

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith NumberField Bridge434.Inertia

namespace Q478.External

set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

theorem can_int_everywhere :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)), INPUT s : List (𝓞 K),
      INPUT m : ℕ, ALL (L : Fin (m + 1) → IntermediateField K E), INPUT b : Fin (m + 1) → List E,
      ALL (_ : ∀ j, IntermediateField.adjoin K {x | x ∈ b j} = L j)
        (A : Fin (m + 1) → Type) (R : Type) [∀ j, CommRing (A j)] [CommRing R]
        [∀ j, Algebra R (A j)] [∀ j, Algebra R (L j)]
        (_ : ∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
          ∀ j, ∀ q : Ideal (𝓞 (L j)), q.IsPrime → q.LiesOver v.asIdeal →
          ∀ r : R, integralAt q (algebraMap R (L j) r))
        (φ : ∀ j, A j →ₐ[R] (L j)) (S : ∀ j, List (A j))
        (_ : ∀ j, Algebra.adjoin R {z | z ∈ S j} = ⊤),
      getE (fun j => (S j).map (fun z => algebraMap (L j) E (φ j z))) ⟶ₑ
      getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
        ∃ j : Fin (m + 1), ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
          q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
          ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q),
            ∀ z, (ψ z : L j) = φ j z)) := by
  eff_intro K E _ _ _ _ hK hE hi s m L b hb A R _ _ _ _ base φ S hS hx
  let xs := (S 0).map (fun z => algebraMap (L 0) E (φ 0 z))
  eff_obtain d hd := can_int_away K E hi (L 0) (b 0) (hb 0) xs
  · eff
  · eff
  · eff
  · unfold xs
    eff
  let good := fun v : FinPlace K =>
    ∃ j : Fin (m + 1), ∃ (q : Ideal (𝓞 (L j))) (_ : q.IsPrime),
      q.LiesOver v.asIdeal ∧ q.ramificationIdx (𝓞 K) = 1 ∧
      ∃! ψ : A j →+* (localAlgebra (F := L j) ℤ q), ∀ z, (ψ z : L j) = φ j z
  have he : (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) → good v) ↔
      ∀ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal → (¬ ∀ a ∈ s, a ∈ v.asIdeal) → good v := by
    constructor
    · exact fun h v _ => h v
    · intro h v hv
      by_cases hmem : (d : 𝓞 K) ∈ v.asIdeal
      · exact h v hmem hv
      · exact ⟨0, (int_extension_iff (L 0) v.asIdeal v.ne_bot (base v hv 0)
          (φ 0) (S 0) (hS 0)).mpr (hd.2 v hmem)⟩
  eff_change getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) → good v)
  rw [he]
  unfold good
  eff_apply can_int_bad_input K E hi d hd.1 s (m + 1) L b hb A R
    (fun v _ => base v) φ S hS
  all_goals eff

#print axioms can_int_everywhere

end Q478.External
