import TestSurface44
import TestPicOne44

/-!
# From curve evaluations to numerical divisor classes

On a smooth projective scheme, the evaluations span the algebraic dual by finite
dimensionality and separation of numerical classes. On an integral surface the
Cartier cuts turn this into a linear map, with no choice of intersection form.

Check: `bash work/bridge42/test.sh TestDualCurve45 .3`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Scheme.IdealSheafData
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.DualCurve45
open Surface44

variable {X : Scheme.{0}}

/-- Numerical classes are functions on the actual integral curve tests. -/
theorem ext_ev {z w : NOne X} (h : ∀ t : Numerical.Test X, ev t z = ev t w) : z = w :=
  Subtype.ext (funext h)

variable (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π]
include π

/-- Finite dimensionality upgrades separation by curve evaluations to algebraic spanning. -/
theorem span_ev_eq_top : Submodule.span ℝ (Set.range (ev (X := X))) = ⊤ := by
  have := PicOne44Finite.nOne_finite π
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  by_contra! h
  apply hz
  refine ext_ev fun t ↦ ?_
  rw [map_zero]
  exact h (ev t) ⟨t, rfl⟩

/-- Every functional is a finite real linear combination of curve evaluations. -/
theorem exists_sum_ev (F : NOne X →ₗ[ℝ] ℝ) :
    ∃ c : Numerical.Test X →₀ ℝ, F = ∑ t ∈ c.support, c t • ev t := by
  have hF : F ∈ Submodule.span ℝ (Set.range (ev (X := X))) := by
    rw [span_ev_eq_top π]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hF
  exact ⟨c, hc.symm⟩

variable [IsIntegral X] (hd : topologicalKrullDim X = 2)
include hd

/-- The line bundle of an actual Cartier cut, chosen using smoothness of the surface. -/
def cutLine (t : Numerical.Test X) : X.Line :=
  (cut_of_cartier (t := t) (surface_cartier π hd t)).choose

theorem cutLine_spec (t : Numerical.Test X) : ∃ s : X.Raw, Cut t.i (cutLine π hd t) s :=
  (cut_of_cartier (t := t) (surface_cartier π hd t)).choose_spec

/-- First construct the coordinates in the ambient function space. -/
private def onCuts : (NOne X →ₗ[ℝ] ℝ) →ₗ[ℝ] (Numerical.Test X → ℝ) :=
  LinearMap.pi fun t ↦ Module.Dual.eval ℝ (NOne X) (numClass (cutLine π hd t))

/-- Symmetry identifies the coordinates of each generator, for *any* cut of it. -/
private theorem onCuts_ev_of_cut {t : Numerical.Test X} {B : X.Line} {s : X.Raw}
    (hc : Cut t.i B s) : onCuts π hd (ev t) = (numClass B).val := by
  funext u
  obtain ⟨a, hu⟩ := cutLine_spec π hd u
  exact symmetric π hc hu

/-- The finite expansion is used only to prove membership, never to define the map. -/
private theorem onCuts_mem (F : NOne X →ₗ[ℝ] ℝ) : onCuts π hd F ∈ NOne X := by
  obtain ⟨c, hF⟩ := exists_sum_ev π F
  rw [hF, map_sum]
  refine Submodule.sum_mem _ fun t _ ↦ ?_
  obtain ⟨s, hc⟩ := cutLine_spec π hd t
  rw [map_smul, onCuts_ev_of_cut π hd hc]
  exact (NOne X).smul_mem _ (numClass _).property

/-- The numerical class representing the functional on the Cartier cuts of test curves. -/
def dualClass : (NOne X →ₗ[ℝ] ℝ) →ₗ[ℝ] NOne X :=
  (onCuts π hd).codRestrict (NOne X) (onCuts_mem π hd)

/-- Pairing against the chosen cut is the defining coordinate. -/
theorem ev_dualClass (F : NOne X →ₗ[ℝ] ℝ) (t : Numerical.Test X) :
    ev t (dualClass π hd F) = F (numClass (cutLine π hd t)) := rfl

/-- The image of an evaluation is the numerical class of every Cartier cut for that test. -/
theorem dualClass_ev_of_cut {t : Numerical.Test X} {B : X.Line} {s : X.Raw}
    (hc : Cut t.i B s) : dualClass π hd (ev t) = numClass B :=
  Subtype.ext (onCuts_ev_of_cut π hd hc)

theorem dualClass_ev (t : Numerical.Test X) :
    dualClass π hd (ev t) = numClass (cutLine π hd t) := by
  obtain ⟨s, hc⟩ := cutLine_spec π hd t
  exact dualClass_ev_of_cut π hd hc

/-- Changing either the cut line or its equation does not change the numerical class. -/
theorem numClass_eq_of_cut {t : Numerical.Test X} {B L : X.Line} {s a : X.Raw}
    (hc : Cut t.i B s) (hc' : Cut t.i L a) : numClass B = numClass L :=
  (dualClass_ev_of_cut π hd hc).symm.trans (dualClass_ev_of_cut π hd hc')

/-- The pairing identity does not require the chosen cut or a chosen expansion of `F`. -/
theorem ev_dualClass_of_cut (F : NOne X →ₗ[ℝ] ℝ) {t : Numerical.Test X} {B : X.Line}
    {s : X.Raw} (hc : Cut t.i B s) : ev t (dualClass π hd F) = F (numClass B) := by
  rw [ev_dualClass, ← dualClass_ev π hd t, dualClass_ev_of_cut π hd hc]

/-- Even one matching cut per test suffices for uniqueness; the cuts may vary with `t`. -/
theorem dualClass_unique (F : NOne X →ₗ[ℝ] ℝ) {z : NOne X}
    (hz : ∀ t : Numerical.Test X, ∃ (B : X.Line) (s : X.Raw),
      Cut t.i B s ∧ ev t z = F (numClass B)) : z = dualClass π hd F := by
  refine ext_ev fun t ↦ ?_
  obtain ⟨B, s, hc, he⟩ := hz t
  exact he.trans (ev_dualClass_of_cut π hd F hc).symm

/-- Any finite presentation works, including repeated tests with different equations. -/
theorem dualClass_sum_ev_of_cut {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (t : ι → Numerical.Test X) (B : ι → X.Line)
    (hB : ∀ i ∈ S, ∃ s : X.Raw, Cut (t i).i (B i) s) :
    dualClass π hd (∑ i ∈ S, c i • ev (t i)) = ∑ i ∈ S, c i • numClass (B i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨s, hc⟩ := hB i hi
  rw [map_smul, dualClass_ev_of_cut π hd hc]

/-- Symmetry extends from curve evaluations to arbitrary numerical functionals. -/
theorem dualClass_symmetric (F G : NOne X →ₗ[ℝ] ℝ) :
    F (dualClass π hd G) = G (dualClass π hd F) := by
  obtain ⟨c, rfl⟩ := exists_sum_ev π F
  rw [LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [LinearMap.smul_apply, ev_dualClass, map_smul, dualClass_ev, map_smul]

#check exists_sum_ev
#check cutLine
#check cutLine_spec
#check dualClass
#check dualClass_ev
#check ev_dualClass
#check dualClass_ev_of_cut
#check ev_dualClass_of_cut
#check dualClass_unique
#check dualClass_sum_ev_of_cut
#check dualClass_symmetric
#print axioms exists_sum_ev
#print axioms dualClass
#print axioms ev_dualClass
#print axioms dualClass_ev_of_cut
#print axioms ev_dualClass_of_cut
#print axioms numClass_eq_of_cut
#print axioms dualClass_unique
#print axioms dualClass_sum_ev_of_cut
#print axioms dualClass_symmetric
end Positive.Active.Deng.SatSingular.DualCurve45
end
