import Q472Search.Config
import OAI.NumberTheory.EffectiveVojta.Extraction.ConstructorTree

/-!
The compiler receives the closed constructor expansion of the clock, theory
and query. The equality proof compares this expansion with the configuration
already checked against the symbol dictionary.
-/

namespace Q472Search.Executable

open OAI.NumberTheory.EffectiveVojta.ManySortedModel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
def search : Config := explicit_value% Q472Search.config

theorem search_eq : search = Q472Search.config := by explicit_rfl

def step (i : ℕ × ℕ) (stage : ℕ) : Option ℕ :=
  search.step i stage

theorem halts (i : ℕ × ℕ) : (search.solve (O := ℕ) i).Dom := by
  rw [search_eq]
  exact bound_halts i

/-- The proof of termination is erased. The numerical value is found
by the successive tests in Nat.rfindX. -/
def run (i : ℕ × ℕ) : ℕ :=
  (search.solve (O := ℕ) i).get (halts i)

theorem run_eq (i : ℕ × ℕ) : run i = bound i := by
  have h : run i ∈ search.solve (O := ℕ) i := Part.get_mem (halts i)
  rw [search_eq] at h
  exact Part.mem_unique h (bound_mem i)

theorem run_sound (c : Context) (i : ℕ × ℕ) : ¬ Bad c i (run i) := by
  rw [run_eq]
  exact bound_sound c i

end Q472Search.Executable
