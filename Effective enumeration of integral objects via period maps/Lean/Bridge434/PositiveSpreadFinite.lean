import OAI.NumberTheory.Transcendence.Geo.RET.Spread

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Spread

namespace Positive

instance spreads_finite : Spreads @IsFinite.{0} :=
  OAI.NumberTheory.Transcendence.Spread.spreads_finite

#print axioms spreads_finite
end Positive
