import Q472Search.Request
import OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness
import OAI.NumberTheory.EffectiveVojta.Extraction.Dictionary

/-!
# A total uniform search for the height bound

The input consists of the list length and an upper bound for the field
degree. A successful candidate excludes failure in every context at once.
-/

namespace Q472Search

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.EffectiveVojta.ManySortedModel

/-- The finite first-order search data, expanded into constructors and numerals. -/
noncomputable def config : Config := explicit_value% request.cfg

theorem config_eq : config = request.cfg := by explicit_rfl

/-- All occurrences of each symbol key agree on its interpretation. -/
theorem dictionary : Traceable request.trail := by agree_dict

theorem bound_halts (i : ℕ × ℕ) : (config.solve (O := ℕ) i).Dom := by
  rw [config_eq]
  exact request.halts i trivial

/-- Return the candidate at the first successful certification stage. -/
noncomputable def bound (i : ℕ × ℕ) : ℕ :=
  (config.solve (O := ℕ) i).get (bound_halts i)

theorem bound_mem (i : ℕ × ℕ) : bound i ∈ config.solve (O := ℕ) i :=
  Part.get_mem (bound_halts i)

theorem bound_computable : Computable bound :=
  Partrec.of_eq_tot config.solve_partrec bound_mem

theorem bound_sound (c : Context) (i : ℕ × ℕ) : ¬ Bad c i (bound i) := by
  have h := bound_mem i
  rw [config_eq] at h
  exact request.sound dictionary i (bound i) h c

end Q472Search
