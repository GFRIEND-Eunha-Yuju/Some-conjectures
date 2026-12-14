import Q474.GraphBound
import OAI.NumberTheory.Vojta.Geometry.Birational.BigPullback

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith

namespace Q474
variable {K : Type} [Field K] [NumberField K] {X Y : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] {ι : Type} [Fintype ι]
attribute [local instance] IsProjective.isProper

theorem pull_error (π : X ⟶ sp K) [IsProjective π]
    (p : Y ⟶ X) [IsSeparated p] [IsProjective (p ≫ π)] (hp : OAI.NumberTheory.Vojta.Geometry.Birat p)
    (L : X.Line) (hb : OAI.NumberTheory.Vojta.Geometry.Big L)
    (t : ι → X.Raw) (ht : L.Generates t) :
    ∃ (A : Y.Modules) (G : Presentation A), IsLine A ∧ Big (p ≫ π) A ∧
      ∀ y : Y.pt K, G.height y = projectiveHeight (fun j => (p.pt y).eval (t j)) := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  have := QuasiCompact.compactSpace_of_compactSpace (p ≫ π)
  have := quasiSeparatedSpace_of_quasiSeparated (p ≫ π)
  have hrep := represents_sheaf (p.lineMap L)
  have hs : (1 : Y.Line).Generates (fun _ : Unit => (1 : Y.Raw)) :=
    ⟨fun _ => reg_one _, fun x => ⟨(),isUnit_one⟩⟩
  have ht' : (p.lineMap L * 1).Generates (fun i => p.rawMap (t i)) := by
    rw [mul_one]
    exact ht.pull p
  obtain ⟨G,hG⟩ := exact_presentation hrep _ _ ht' hs
  refine ⟨_,G,hrep.line,(hrep.big_iff _).mpr (hb.pull_birat hp),?_⟩
  intro y
  rw [hG K y, projectiveHeight_const, sub_zero]
  simp only [Scheme.pt.eval_pt]

end Q474
