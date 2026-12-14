import Q472Search.ToCore

namespace Q472Search

open Q472.Height.Blocks Q472.Arithmetic.FinitePlaces

theorem envelope_mono {n d D E : ℕ} (h : D ≤ E) :
    envelope n d D ≤ envelope n d E :=
  Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left h _) _)

theorem uniform_block {K ι : Type} [Field K] [NumberField K] {n d D : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (hD : (NumberField.discr K).natAbs ≤ D)
    (t : ι → Kˣ) (b : Finset ι) (hs : b.card ≤ n) (hb : IsMinimal t b) :
    blockHeight t b ≤ (envelope n d D : ℝ) * (1 + (standard K).count t b) :=
  (block_estimate hd t b hs hb).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (envelope_mono hD))
      (add_nonneg zero_le_one (count_nonneg t b)))

end Q472Search

#print axioms Q472Search.uniform_block
