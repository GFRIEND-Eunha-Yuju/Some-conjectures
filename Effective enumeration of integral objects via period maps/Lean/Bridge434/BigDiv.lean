import OAI.NumberTheory.Vojta.Geometry.Comparison.VolumeGrowth
import OAI.NumberTheory.Vojta.Geometry.LineBundle.Big
import OAI.NumberTheory.Vojta.Comparison.Variety

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta

namespace Q478.External

variable {X : Scheme.{0}} [IsIntegral X] {K H : X.Line} {m : ℕ}

theorem big_of_eff_div (hH : H.IsAmple) (hm : 0 < m)
    (hs : Geometry.Eff (K ^ m / H)) : Geometry.Big K := by
  apply (Geometry.big_pow_iff hm).mp
  simpa using hH.big.mul_eff hs

variable {k : Type} [Field k] [CharZero k] (π : X ⟶ sp k) [IsProper π]

theorem represented_big_of_eff_div {M : X.Modules} (rep : Comparison.Represents K M)
    (hH : H.IsAmple) (hm : 0 < m) (hs : Geometry.Eff (K ^ m / H)) :
    Big π M :=
  (Comparison.Represents.big_iff π rep).mpr (big_of_eff_div hH hm hs)

end Q478.External
