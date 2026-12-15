import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.SA.EffBaseStep
import OAI.NumberTheory.Transcendence.Eff.Exact
import OAI.NumberTheory.Transcendence.Eff.Algebraic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

theorem enum_algebraic : EnumQbar := by
  letI : EffQE := EffQE.assemblyStep
  letI : ESABase := EffBaseStep.assemblyStep
  letI : Geo.SA.QE := DNF.assemblyStepQE
  letI : ESATheory := ESATheory.assemblyStep
  exact EnumQbar.assemblyStep

theorem orbit_algebraic : GQOrbit := by
  letI := enum_algebraic
  exact GQOrbit.assemblyStep

#print axioms enum_algebraic
#print axioms orbit_algebraic
end Q478.External

