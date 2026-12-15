import HermiteCover
import OAI.NumberTheory.Transcendence.Eff.Galois
import OAI.NumberTheory.Transcendence.Eff.PolyDiv

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local OAI.NumberTheory.Transcendence.Effective
open Polynomial

namespace Q478.External
noncomputable section
open scoped Classical

def commonField (b d : ℕ) := genField (liftRoots b d).toList

instance commonNumberField (b d : ℕ) : NumberField (commonField b d) :=
  numberField_genField _

theorem lift_le_common (K L : IntermediateField ℚ ℂ) [NumberField K] [NumberField L]
    (incl : K ≤ L) (b d : ℕ) (hd : Module.finrank ℚ L ≤ d)
    (hb : (NumberField.discr K).natAbs ≤ b)
    (he : ∀ (p : Nat.Primes), b < p.val → ∀ ι : qbar →+* Qpbar p,
      (finPlace L ι).e = (finPlace K ι).e) : L ≤ commonField b d :=
  lift_le K L _ incl b d hd hb he (fun _ hx => mem_genField _ (Finset.mem_toList.mpr hx))

#print axioms lift_le_common
end
end Q478.External

