import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Estimate.Coefficient
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Estimate.SourceSummable
import BombieriVinogradov.Proof.SiegelWalfisz.ExplicitFormula.PerronError.Main

/-!
# Source form of the Perron error bound

This module replaces the character-dependent coefficient norms by the source
von Mangoldt weights in the complete Lemma 13.4 bound.
-/

set_option autoImplicit false

noncomputable section

namespace BombieriVinogradov.SiegelWalfisz
local instance compatSet5914dc9475f91395 {α : Type*} : CoeFun (Set α) (fun _ => α → Prop) := ⟨fun s x => x ∈ s⟩

/-- The finite explicit-formula integral differs from the half-weighted
character Chebyshev sum by at most the source von Mangoldt Perron series. -/
theorem norm_explicitFormulaVerticalIntegral_sub_halfSum_le_source
    {N : Nat} [NeZero N] (chi : DirichletCharacter Complex N)
    {x : Nat} (hx : 0 < x) {c T : Real} (hc : 1 < c) (hT : 0 < T) :
    norm (explicitFormulaVerticalIntegral chi x c T -
      characterChebyshevHalfSum x chi) <=
      tsum (sourcePerronErrorMajorantTerm x c T) := by
  exact (norm_explicitFormulaVerticalIntegral_sub_halfSum_le chi hx hc hT).trans
    ((summable_scalarPerronErrorMajorantTerm chi hx hc hT).tsum_le_tsum
      (fun n => scalarPerronErrorMajorantTerm_le_source chi hx
        (lt_trans zero_lt_one hc) hT n)
      (summable_sourcePerronErrorMajorantTerm hx hc hT))

end BombieriVinogradov.SiegelWalfisz
