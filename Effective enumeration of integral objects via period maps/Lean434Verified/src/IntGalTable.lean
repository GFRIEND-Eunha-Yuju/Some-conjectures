import IntGalIndex

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000

theorem can_int_gal_table :
    Can (ALL (K E : IntermediateField ℚ ℂ) [NumberField K] [NumberField E]
      [Algebra K E] [IsGalois K E], nfData K ⟶ₑ nfData E ⟶ₑ
      ALL (_ : ∀ x : K, (algebraMap K E x : ℂ) = (x : ℂ)),
      SOME (n : ℕ) (e : Fin n ≃ Gal(E/K)),
        getE n ∧ₑ (getE (fun i => ⇑(e i)) ∧ₑ
          (getE (e.symm 1) ∧ₑ getE (fun i j => e.symm (e i * e j))))) := by
  eff_intro K E _ _ _ _ hK hE hi
  eff_have hι : getE (⇑(algebraMap K E))
  · eff_intro x
    eff_change exactC (algebraMap K E x)
    rw [hi]
    eff
  eff_obtain k hk := can_int_base_generators K
  · eff
  eff_obtain n σ hs (ha) := can_int_gal_bijective K E k hk
  · eff
  · eff
  let e := Equiv.ofBijective σ hs
  eff_have he : getE (fun i => ⇑(e i))
  · eff_change getE (fun i => ⇑(σ i))
    eff
  eff_use n
  eff_use e
  eff_split
  · eff
  eff_split
  · eff
  eff_split
  · eff_apply can_int_gal_index K E n e 1
    · eff
    · eff
    · eff
    · eff_intro x
      eff_change getE x
      eff
  · eff_intro i j
    eff_apply can_int_gal_index K E n e (e i * e j)
    · eff
    · eff
    · eff
    · eff_intro x
      eff_change getE ((fun a => ⇑(e a)) i ((fun a => ⇑(e a)) j x))
      eff

#print axioms can_int_gal_table
end Q478.External
