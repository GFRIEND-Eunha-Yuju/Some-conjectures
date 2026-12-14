import Q476.GeomPossible
import Q476.ClosureInput
import Q476.GeomCoverAssembly
import Q476.GeomInverseCover
import Q476.GeomSectionCover
import Q476.GeomTargetUpper

/-! Reduce a geometric return graph to the infinite components of a
pure section containing its source. No step or slope is adjusted after
the inverse locus is formed. -/

namespace Q476.GeomCoverCore

open Algo GeomInverse GeomReturnGraph GeomReturnLocus GeomCoverAssembly MvPolynomial
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra
universe u

variable {K : Type u} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    {d : ℕ} (a : Instance K d)

abbrev surface := geometricSurface (algebraMap K (Closure.F K)) a.surface

theorem inverse_description (agree : a.chartAgreement) (stable : a.chartStability)
    (N : ℕ) (F : MvPolynomial (Fin d) K) (x y : NormalPoint (Closure.F K) d) :
    (x,y) ∈ pairs a N F ↔
      x ∈ GeomInverseCover.locus (GeomPossible.loci a agree stable) N
        {z | eval z.val (MvPolynomial.map (algebraMap K (Closure.F K)) F) = 0} ∧
      (definedValue a.geometricCharts)^[N] x = y := by
  let g := GeomPossible.loci a agree stable
  have graph (hx : x ∈ g.surface) := iteratedDomain_graph g.surface (atlasDomain a.geometricCharts)
    (definedValue a.geometricCharts) (projectiveStep a.geometricCharts)
    (fun p _ q => projectiveStep_graph a.geometricCharts p q) g.maps N x hx y
  constructor
  · rintro ⟨hs,step,hit⟩
    obtain ⟨dom,eq⟩ := (graph hs).mp step
    refine ⟨⟨dom,?_⟩,eq⟩
    change eval ((definedValue a.geometricCharts)^[N] x).val _ = 0
    rw [eq]
    exact hit
  · rintro ⟨hx,he⟩
    have hs := GeomInverseCover.locus_subset_surface g N _ hx
    refine ⟨hs,(graph hs).mpr ⟨hx.1,he⟩,?_⟩
    change eval y.val _ = 0
    rw [← he]
    exact hx.2

def curve (J : Ideal (MvPolynomial (Fin d) (Closure.F K))) :
    Set (NormalPoint (Closure.F K) d) :=
  {x | x.val ∈ zeroLocus (Closure.F K) J}

def Curves (k b : ℕ) : Prop :=
  ∀ (I : Ideal (MvPolynomial (Fin d) (Closure.F K))), I.IsPrime →
    I.IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) →
    Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ I) = 3 →
    (∀ x : NormalPoint (Closure.F K) d, x ∈ surface a ↔ x.val ∈ zeroLocus (Closure.F K) I) →
    ∀ (F : MvPolynomial (Fin d) K) (m : ℕ), F.IsHomogeneous m →
    ∀ Δ : ℕ, 0 < Δ →
    (∀ n : ℕ, (Module.finrank (Closure.F K)
      (GeomPencilSpace.piece (I ⊔ Ideal.span {MvPolynomial.map (algebraMap K (Closure.F K)) F}).radical n)
      : ℝ) ≤ (Δ : ℝ) * n + Δ) →
    ∀ (J : Ideal (MvPolynomial (Fin d) (Closure.F K))), J.IsPrime →
    J.IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) →
    Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ J) = 2 →
    curve J ⊆ surface a → IsClosed (curve J) → IsIrreducible (curve J) →
    (∀ D : Set (NormalPoint (Closure.F K) d), D ⊆ curve J → IsClosed D →
      D ≠ curve J → D.Finite) →
    active (pairs a (k * length d Δ) F) (curve J) →
    ∃ G : Component.{u,u,u} d Δ b (Closure.F K), covers (pairs a (k * length d Δ) F) (curve J) G

theorem graph_cover (geom : a.GeometricInput)
    (agree : a.chartAgreement) (stable : a.chartStability)
    (dom : surface a ⊆ closure (definedValue a.geometricCharts ''
      (surface a ∩ atlasDomain a.geometricCharts)))
    (k b : ℕ) (h : Curves a k b) : GraphCover a k b := by
  intro F m hm outside
  let g := GeomPossible.loci a agree stable
  let f := MvPolynomial.map (algebraMap K (Closure.F K)) F
  have hf : f.IsHomogeneous m := by
    intro i hi
    rw [show f = MvPolynomial.map (algebraMap K (Closure.F K)) F from rfl, coeff_map] at hi
    exact hm (fun hz => hi (by rw [hz,map_zero]))
  obtain ⟨I,hI,hg,tr,eq⟩ := geom.cone
  letI : I.IsPrime := hI
  obtain ⟨p,hp,hne⟩ := outside
  have miss : f ∉ I := fun hmem => hne ((eq p).mp hp _ hmem)
  obtain ⟨Δ,hΔ,upper⟩ := GeomTargetUpper.target_upper I hg tr f hf miss
  let N := k * length d Δ
  let T := {z : NormalPoint (Closure.F K) d | eval z.val f = 0}
  obtain ⟨hclosed,strict⟩ := GeomInverseCover.proper_closed g N T geom.closed dom
    (isClosed_homogeneous_zero hf) (fun sub => hne (sub hp))
  letI : IrreducibleSpace (surface a) := geom.irreducible
  obtain ⟨n,J,prime,hom,deg,sub,closed,irr,_,_,finite,cover,minimal⟩ :=
    GeomSectionCover.section_cover (surface a) geom.closed geom.dim geom.cone
      (closure (GeomInverseCover.locus g N T)) hclosed strict
  have desc := inverse_description a agree stable N F
  have hits : ∀ x y, (x,y) ∈ pairs a N F → ∃ i, x ∈ GeomSectionCover.part J i := by
    intro x y hxy
    exact Set.mem_iUnion.mp (cover (subset_closure ((desc x y).mp hxy).1))
  obtain ⟨t,C,isolated,hfin,all,sep⟩ :=
    assemble (Δ := Δ) (b := b) (pairs a N F) ((definedValue a.geometricCharts)^[N])
      (fun x y hxy => ((desc x y).mp hxy).2) (GeomSectionCover.part J) closed
      finite minimal hits (fun i hi => h I hI hg tr eq F m hm Δ hΔ upper
        (J i) (prime i) (hom i) (deg i) (sub i) (closed i) (irr i) (finite i) hi)
  exact ⟨Δ,t,C,isolated,hΔ,hfin,all,sep⟩

end Q476.GeomCoverCore
