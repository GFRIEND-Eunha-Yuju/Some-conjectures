import Q476.ClosureInput
import Q476.ClosureAssembly
import Q476.SurfaceDimension

namespace Q476.Algo
open MvPolynomial TopologicalSpace
open scoped Q476.Algo.Zariski
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] {d : ℕ}

theorem section_dimension (S : Set (NormalPoint K d)) [IrreducibleSpace S]
    (dim : topologicalKrullDim S ≤ 2) (f : MvPolynomial (Fin d) K)
    {m : ℕ} (hf : f.IsHomogeneous m) (outside : ∃ x ∈ S, eval x.val f ≠ 0) :
    topologicalKrullDim (S ∩ {x | eval x.val f = 0} : Set (NormalPoint K d)) ≤ 1 := by
  let T := {x : S | eval x.val.val f = 0}
  have closedT : IsClosed T :=
    (isClosed_homogeneous_zero hf).preimage continuous_subtype_val
  have properT : T ≠ Set.univ := by
    intro he
    obtain ⟨x, hx, hn⟩ := outside
    exact hn (show (⟨x,hx⟩ : S) ∈ T by rw [he]; exact Set.mem_univ _)
  let e : ↥(S ∩ {x | eval x.val f = 0} : Set (NormalPoint K d)) → T :=
    fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  have ind : Topology.IsInducing e := by
    have it : Topology.IsInducing (Subtype.val : T → S) := .subtypeVal
    have is : Topology.IsInducing (Subtype.val : S → NormalPoint K d) := .subtypeVal
    apply (is.comp it).of_comp_iff.mp
    exact Topology.IsInducing.subtypeVal
  exact ind.topologicalKrullDim_le.trans (proper_dimension dim T closedT properT)

theorem section_zeroLocus (I : Ideal (MvPolynomial (Fin d) K))
    (f : MvPolynomial (Fin d) K) (x : Fin d → K) :
    x ∈ zeroLocus K (I ⊔ Ideal.span {f}) ↔ x ∈ zeroLocus K I ∧ eval x f = 0 := by
  change I ⊔ Ideal.span {f} ≤ RingHom.ker (eval x) ↔ I ≤ RingHom.ker (eval x) ∧ _
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]

namespace Instance
variable [NumberField K] [DecidableEq K] [Encodable K]
  (a : Instance K d) (p : Proposal K d)

theorem exceptional_normal (x : Fin d → Closure.F K) (h : DNF.Holds (a.exceptionalOver p) x) :
    ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0 :=
  intersection_normal _ _ _ x h

theorem cut_description (x : NormalPoint (Closure.F K) d) :
    DNF.Holds (a.exceptionalOver p) x.val ↔
      x ∈ geometricSurface (algebraMap K (Closure.F K)) a.surface ∧
      eval x.val ((a.cutEquation p).mapCoeffs (algebraMap K (Closure.F K))).toMv = 0 := by
  rw [exceptionalOver, geometricIntersection_iff, ← PolyExpr.value_eq_eval]
  simp [cutFormula, DNF.baseChange, Clause.baseChange, DNF.Holds, Clause.Holds]
theorem section_data (ha : a.GeometricInput) (hp : a.accept p = true) :
    let Z := {x : NormalPoint (Closure.F K) d | DNF.Holds (a.exceptionalOver p) x.val}
    IsClosed Z ∧ topologicalKrullDim Z ≤ 1 ∧
    ∃ (I : Ideal (MvPolynomial (Fin d) (Closure.F K))) (f : MvPolynomial (Fin d) (Closure.F K)),
      I.IsPrime ∧ Algebra.trdeg (Closure.F K) (MvPolynomial (Fin d) (Closure.F K) ⧸ I) = 3 ∧
      f ∉ I ∧ (I ⊔ Ideal.span {f}).IsHomogeneous (homogeneousSubmodule (Fin d) (Closure.F K)) ∧
      ∀ x : NormalPoint (Closure.F K) d, x ∈ Z ↔
        x.val ∈ zeroLocus (Closure.F K) (I ⊔ Ideal.span {f}) := by
  let S := geometricSurface (algebraMap K (Closure.F K)) a.surface
  let f := ((a.cutEquation p).mapCoeffs (algebraMap K (Closure.F K))).toMv
  obtain ⟨m, hm⟩ := a.cut_homogeneous p hp ha.target
  have hf : f.IsHomogeneous m := by
    unfold f
    rw [PolyExpr.toMv_mapCoeffs]
    intro i hi
    rw [coeff_map] at hi
    exact hm (fun hz => hi (by rw [hz, map_zero]))
  have hx := (a.outsidePoint_spec p hp).1
  let x : NormalPoint (Closure.F K) d := ⟨_, ha.normal _ hx⟩
  have hn : eval x.val f ≠ 0 := by
    unfold f
    rw [← PolyExpr.value_eq_eval, PolyExpr.value_baseChange]
    exact a.cut_nonzero p hp
  letI : IrreducibleSpace S := ha.irreducible
  have eq : {z : NormalPoint (Closure.F K) d | DNF.Holds (a.exceptionalOver p) z.val} =
      S ∩ {z | eval z.val f = 0} := Set.ext (a.cut_description p)
  dsimp only
  rw [eq]
  obtain ⟨I,hI,hi,tr,locus⟩ := ha.cone
  refine ⟨ha.closed.inter (isClosed_homogeneous_zero hf),
    section_dimension S ha.dim f hf ⟨x,hx,hn⟩, I, f, hI, tr, ?_, hi.sup ?_, ?_⟩
  · intro mem
    exact hn ((locus x).mp hx f mem)
  · apply Ideal.homogeneous_span
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact ⟨m,hf⟩
  · intro z
    rw [section_zeroLocus, ← locus]
    exact Iff.rfl

end Instance
end Q476.Algo
