import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityProof
import OAI.NumberTheory.Transcendence.Deep.Et.Coherence
import OAI.NumberTheory.Transcendence.Deep.Et.LocalBC
import OAI.NumberTheory.Transcendence.Deep.Et.IntegralBC
import OAI.NumberTheory.Transcendence.Deep.PBC.PointNorm
import OAI.NumberTheory.Transcendence.Deep.PBC.Devissage
import OAI.NumberTheory.Transcendence.Deep.PBC.SpecialVanishing
import OAI.NumberTheory.Transcendence.Deep.PBC.ProperBC

-- Proper base change dependency chain from OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields.
theorem OAI.NumberTheory.Transcendence.EtCoherence.assembledQ478 :
    OAI.NumberTheory.Transcendence.EtCoherence :=
  @OAI.NumberTheory.Transcendence.EtCoherence.assemblyStep
    (inferInstance : OAI.NumberTheory.Transcendence.Spread.BasicFacts.{0})

theorem OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{«u», «v», «w», «a», «b»} :
    OAI.NumberTheory.Transcendence.SiteTower.Continuity.{«u», «v», «w», «a», «b»} :=
  @OAI.NumberTheory.Transcendence.SiteTower.Continuity.assemblyStep.{«u», «v», «w», «a», «b»}

theorem OAI.NumberTheory.Transcendence.EtLocalBC.assembledQ478.{«u»} :
    OAI.NumberTheory.Transcendence.EtLocalBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtLocalBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCoherence.assembledQ478)
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), 0, «u», «u»})

theorem OAI.NumberTheory.Transcendence.EtIntegralBC.assembledQ478.{«u»} :
    OAI.NumberTheory.Transcendence.EtIntegralBC.{«u»} :=
  @OAI.NumberTheory.Transcendence.EtIntegralBC.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembledQ478.{«u»})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembledQ478.{(max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtRpushContinuous.assembledQ478.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtRpushContinuous.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtRpushContinuous.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembledQ478.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), «v», «u», «u»})

theorem OAI.NumberTheory.Transcendence.EtCompareDevissage.assembledQ478.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareDevissage.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareDevissage.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembledQ478.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.assembledQ478.{(max (0+1) «u»), (max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtCompareChow.assembledQ478.{«u», «v»} :
    OAI.NumberTheory.Transcendence.EtCompareChow.{«u», «v»} :=
  @OAI.NumberTheory.Transcendence.EtCompareChow.assemblyStep.{«u», «v»}
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtRpushContinuous.assembledQ478.{(max (0+1) «u»), (max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembledQ478.{(max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.StrictIntegral.assembledQ478 :
    OAI.NumberTheory.Transcendence.StrictIntegral :=
  @OAI.NumberTheory.Transcendence.StrictIntegral.assemblyStep

theorem OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assembledQ478.{«u»} :
    OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assemblyStep.{«u»}
    (@OAI.NumberTheory.Transcendence.StrictIntegral.assembledQ478)
    (@OAI.NumberTheory.Transcendence.EtCoherence.assembledQ478)
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembledQ478.{0})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembledQ478.{«u»})
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.assembledQ478.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), 0, 0, 0})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})

theorem OAI.NumberTheory.Transcendence.EtProperBaseChange.assembledQ478.{«u»} :
    OAI.NumberTheory.Transcendence.EtProperBaseChange.{«u»} :=
  @OAI.NumberTheory.Transcendence.Deep.PBC.assemblyStepPBC.{«u»}
    (@OAI.NumberTheory.Transcendence.EtCompareDevissage.assembledQ478.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtCompareChow.assembledQ478.{«u», (0+1)})
    (@OAI.NumberTheory.Transcendence.EtIntegralBC.assembledQ478.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.Deep.PBC.LineSpecialization.assembledQ478.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembledQ478.{(max (0+1) «u»)})
    (@OAI.NumberTheory.Transcendence.EtLocalBC.assembledQ478.{«u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), 0, «u», «u»})
    (@OAI.NumberTheory.Transcendence.SiteTower.Continuity.assembledQ478.{(0+1), (0+1), (max (0+1) «u»), (max (0+1) «u»), (max (0+1) «u»)})


#print axioms OAI.NumberTheory.Transcendence.EtProperBaseChange.assembledQ478
