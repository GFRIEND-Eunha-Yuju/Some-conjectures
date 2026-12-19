import DengWeightArrow
import HiggsGeneralGlue

/-! # Logarithmic differential in the descended frames

Use the actual regular sections of the glued stalks. Restriction of a patch
retains both the zero-weight estimate and generation of the whole lattice,
including at intersections of the boundary. The two systems need not have
the same rank. This does not identify the total flat bundle with a grade.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active
open HodgeAdapter Higgs.Plucker.GeneralSNC.Descent Deng Deng.BlockRead
variable {Y : SchFT ℂ} {D : Set Y.X} {r t n : ℕ} {U : Set Y.ratPt} {x : Y.ratPt}
local notation "𝓐" => HolSheaf Y.ratPt
namespace Higgs.Plucker.GeneralSNC.Descent
namespace Patch
variable (A : Patch D r) (o : IsOpen U) (h : U ⊆ A.U)

include o in
theorem cols_on (j : Fin r) : ZeroWeight (restrictMetric h A.metric) (flatColumn j) := by
  apply zeroWeight_of_near
  intro y hy
  exact ((A.cols j).near (A.op.mem_nhds (h hy))).restrict (o.mem_nhds hy) h

theorem free_on (y : Y.ratPt) (hy : y ∈ U) :
    Function.Bijective (weightMap (fun i => (A.cols_on o h i).near (o.mem_nhds hy))) := by
  let v (i : Fin r) := (A.cols i).near (A.op.mem_nhds (h hy))
  let e := (flatWeightEquiv v (A.free y (h hy))).trans
    (weightRestrictEquiv A.metric (o.mem_nhds hy) h)
  have he : ⇑(weightMap (fun i => (A.cols_on o h i).near (o.mem_nhds hy))) = ⇑e :=
    funext fun u => (weightRestrictEquiv_weightMap (o.mem_nhds hy) h v u).symm
  rw [he]; exact e.bijective
end Patch
namespace System
variable (S : System D r) (T : System D t) (i : Y.ratPt)

def column (j : Fin r) : S.bundle.Raw := fun y => S.frame i y (Finsupp.single j 1)

theorem column_reg (j : Fin r) : S.bundle.RegOn (S.chart i).U (S.column i j) :=
  fun y hy => S.frame_reg i hy ((𝓐).free_regAt_single_one y j)

def columnBasis (y : Y.ratPt) : Basis (Fin r) (𝓐 y) (S.bundle y) :=
  (Finsupp.basisSingleOne : Basis (Fin r) (𝓐 y) (Fin r →₀ 𝓐 y)).map (S.frame i y)

theorem columnBasis_apply (y : Y.ratPt) (j : Fin r) :
    S.columnBasis i y j = S.column i j y := by
  rw [columnBasis, Basis.map_apply]; rfl

/-- Coefficients in these sections are literally the coordinates of the
punctured germ in the corrected frame, not an arbitrary local trivialization. -/
theorem column_read (hy : x ∈ (S.chart i).U) (j : Fin r) :
    (show S.lattice x from S.column i j x).val =
      (S.chart i).read x (fun b => Finsupp.single j (1 : HolOs x) b) :=
  S.frame_val i hy (Finsupp.single j 1)

def domain (w : Fin n → Y.X.Raw) : Set Y.ratPt :=
  (S.chart i).U ∩ (T.chart i).U ∩ logFrameLocus D w

theorem domain_open (w : Fin n → Y.X.Raw) : IsOpen (S.domain T i w) :=
  ((S.chart i).op.inter (T.chart i).op).inter (isOpen_logFrameLocus S.snc w)

theorem domain_center : ∃ w : Fin (Y.π.rdim i.val.support) → Y.X.Raw, i ∈ S.domain T i w := by
  obtain ⟨z, c⟩ := S.snc.exists_logChart i.val.support rfl
  choose w hw he using fun j => Y.X.exists_regAt (z j)
  exact ⟨w, ⟨S.center i, T.center i⟩, hw, by simp_rw [he]; exact c⟩

variable (w : Fin n → Y.X.Raw)
    (A : Fin n → OffOn D (S.domain T i w) → Cn r →ₗ[ℂ] Cn t)
    (hg : ∀ k, ∀ y ∈ S.domain T i w, HiggsNear (fun p => (S.chart i).meter p.val.val)
      (fun p => (T.chart i).meter p.val.val) y (A k))

def weightChart : WeightChart D S.bundle T.bundle (EuclideanSpace ℂ (Fin r))
    (EuclideanSpace ℂ (Fin t)) where
  U := S.domain T i w
  op := S.domain_open T i w
  r := r
  t := t
  n := n
  w := w
  locus := fun _ h => h.2
  u := S.column i
  v := T.column i
  ru := fun j => (S.column_reg i j).mono (fun _ h => h.1.1)
  rv := fun j => (T.column_reg i j).mono (fun _ h => h.1.2)
  bu := fun y _ => ⟨S.columnBasis i y, S.columnBasis_apply i y⟩
  bv := fun y _ => ⟨T.columnBasis i y, T.columnBasis_apply i y⟩
  m := fun p => (S.chart i).meter p.val.val
  l := fun p => (T.chart i).meter p.val.val
  hm := (S.chart i).cols_on (S.domain_open T i w) fun _ h => h.1.1
  hl := (T.chart i).cols_on (S.domain_open T i w) fun _ h => h.1.2
  hb := (T.chart i).free_on (S.domain_open T i w) fun _ h => h.1.2
  A := A
  growth := hg

#print axioms column_read
#print axioms columnBasis_apply
#print axioms domain_center
#print axioms Patch.free_on
#print axioms weightChart
end System
end Higgs.Plucker.GeneralSNC.Descent
end Positive.Active
end
