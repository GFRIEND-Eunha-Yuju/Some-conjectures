import IntGalBijective
import IntBaseGenerators

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1600

theorem int_gal_eq_iff {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] (l : List E) (hl : IntermediateField.adjoin ℚ {x | x ∈ l} = ⊤)
    (g h : Gal(E/K)) : g = h ↔ l.map g = l.map h := by
  rw [List.map_eq_map_iff]
  constructor
  · rintro rfl x _
    rfl
  intro he
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ IntermediateField.adjoin ℚ {z | z ∈ l} := by rw [hl]; trivial
  induction hx using adjoin_induction with
  | mem => exact he _ ‹_›
  | algebraMap r =>
    exact ((g.restrictScalars ℚ).commutes r).trans
      ((h.restrictScalars ℚ).commutes r).symm
  | add _ _ _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | mul _ _ _ _ ih ih' => rw [map_mul, map_mul, ih, ih']
  | inv _ _ ih => rw [map_inv₀, map_inv₀, ih]

theorem can_int_gal_index :
    Can (ALL (K : Type) [Field K] [NumberField K] (E : IntermediateField ℚ ℂ)
      [NumberField E] [Algebra K E], nfData E ⟶ₑ INPUT n : ℕ,
      ALL (e : Fin n ≃ Gal(E/K)), getE (fun i => ⇑(e i)) ⟶ₑ
      ALL (g : Gal(E/K)), getE (⇑g) ⟶ₑ getE (e.symm g)) := by
  eff_intro K _ _ E _ _ hE n e he g hg
  eff_obtain l hl := can_int_base_generators E
  · eff
  eff_obtain i hi : FIND i : Fin n, l.map ((fun j => ⇑(e j)) i) = l.map g
  · eff_search
    · exact ⟨e.symm g, (int_gal_eq_iff l hl _ _).mp (e.apply_symm_apply g)⟩
    · eff
    · eff
  have hi' : e i = g := (int_gal_eq_iff l hl _ _).mpr hi
  rw [← hi', e.symm_apply_apply]
  eff

#print axioms int_gal_eq_iff
#print axioms can_int_gal_index
end Q478.External

