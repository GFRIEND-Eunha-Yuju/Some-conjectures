import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
import OAI.NumberTheory.Transcendence.Geo.Proj.Vector

open AlgebraicGeometry CategoryTheory Limits
namespace Positive

theorem ambient_proper (K : Type) [Field K] (ι : Type) [Finite ι] :
    IsProper (prod.fst : Sp K ⨯ PSpace ι ⟶ Sp K) := by
  infer_instance

end Positive
