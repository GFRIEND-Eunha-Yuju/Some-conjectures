import Q472Search.Executable
import Q472Search.Uniform

namespace Q472Search.Executable

open Q472.Height.Blocks Q472.Arithmetic.FinitePlaces

theorem le_envelope (n d D : ℕ) :
    Q472Search.envelope n d D ≤ envelope n d D :=
  (envelope_eq n d D).ge

theorem uniform_block {K ι : Type} [Field K] [NumberField K] {n d D : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (hD : (NumberField.discr K).natAbs ≤ D)
    (t : ι → Kˣ) (b : Finset ι) (hs : b.card ≤ n) (hb : IsMinimal t b) :
    blockHeight t b ≤ (envelope n d D : ℝ) * (1 + (standard K).count t b) := by
  rw [envelope_eq]
  exact Q472Search.uniform_block hd hD t b hs hb

end Q472Search.Executable

#print axioms Q472Search.Executable.uniform_block
