import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CategoryProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.FinsetPrereq
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.DiagramProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SchemeProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsReg
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SetsProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Poly
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.ViewProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GeomProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AtlasProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.LineProof
import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.PointProof

open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry

theorem effective_geometry : AG := by
  letI : CatAPI := CatProof.assemblyStep FinsetPrereq.assemblyStep
  letI : SchAPI := SchProof.assemblyStep
  letI : AGBasic := DiagramProof.assemblyStep
  letI : FullMapAPI := FullMapAPI.assemblyStep
  letI : SubAPI := SubProof.assemblyStep
  letI : PointAPI := PointProof.assemblyStep
  letI : RegAPI := RegProof.assemblyStep
  letI : EqnsAPI := EqnsAPI.assemblyStep
  letI : ViewAPI := ViewProof.assemblyStep
  letI : AffineAPI := AffineProof.assemblyStep
  letI : GeomTest.Formal := GeomTest.Formal.assemblyStep
  letI : GeomAPI := GeomTest.assemblyStep
  letI : LineAPI := LineProof.assemblyStep
  letI : AtlasBridge := AtlasProof.assemblyStep
  exact AG.assemblyStep ‹AGBasic› ‹FullMapAPI› ‹SubAPI› ‹RegAPI› ‹PointAPI›
    ‹EqnsAPI› ‹ViewAPI› ‹AffineAPI› ‹GeomAPI› ‹LineAPI› ‹AtlasBridge›

end Q474.Geometry
