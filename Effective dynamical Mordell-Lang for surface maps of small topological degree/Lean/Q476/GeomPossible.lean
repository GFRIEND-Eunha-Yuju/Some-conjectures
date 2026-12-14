import Q476.GeomCut
import Q476.GeomReturnLocus
import Q476.GeomGenericAssembly
import Q476.GeomFunctionField

/-! Assemble finite search witnesses from the geometric data. The
Galois projections and interpolation occur before the algorithm takes
the first accepted code. -/

namespace Q476.GeomPossible

open Algo GeomLegalGraph GeomLegalChart GeomKernelHeight GeomGenericGraph
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K] {d : ℕ}

noncomputable def monomialOrder (σ : Type*) [Fintype σ] : MonomialOrder σ := by
  let index := Fintype.equivFin σ
  letI : LinearOrder σ := LinearOrder.lift' index index.injective
  letI : WellFoundedGT σ := InvImage.wf index wellFounded_gt
  exact MonomialOrder.lex

def loci (a : Instance K d) (agree : a.chartAgreement) (stable : a.chartStability) :
    ProjectiveLoci a.geometricCharts (fun _ : Fin 0 => ([] : DNF (Fin d) (Closure.F K))) where
  surface := geometricSurface (algebraMap K (Closure.F K)) a.surface
  homogeneous := homogeneous_over _ a.charts a.homogeneous
  agree := agree
  stable := stable
  inside := fun i => Fin.elim0 i
  closed := fun i => Fin.elim0 i
  irreducible := fun i => Fin.elim0 i
  noetherian := fun i => Fin.elim0 i
  dim := fun i => Fin.elim0 i

theorem possible_of_section (a : Instance K d)
    {t : ℕ} {components : Fin t → DNF (Fin d) (Closure.F K)}
    (g : ProjectiveLoci a.geometricCharts components)
    (eq : g.surface = geometricSurface (algebraMap K (Closure.F K)) a.surface)
    (irr : IsPreirreducible g.surface)
    (target : ∀ p ∈ a.target, ∃ n, p.toMv.IsHomogeneous n)
    (k b : ℕ) (hk : 0 < k) (hb : 1 ≤ b)
    (cover : GeomReturnLocus.GraphCover a k b)
    (m : ℕ) (hm : 0 < m)
    (P : GeomArithmeticBridge.Vector (Closure.F K) d 2)
    (degree : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b,1])
    (u : legal g k) (j₀ : Fin d)
    (hu : vector P (ends g k u) (middle g k u) j₀ ≠ 0)
    (cross : ∀ z : legal g k, ∀ i j,
      vector P (ends g k z) (middle g k z) i * middle g k z j ^ (m * (4*b+2+1)) =
      vector P (ends g k z) (middle g k z) j * middle g k z i ^ (m * (4*b+2+1))) :
    a.ProperTarget → ∃ p, a.accept p = true := by
  intro prop
  have hs (p : NormalPoint (Closure.F K) d) : p ∈ g.surface ↔
      DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K)) a.surface) p.val := by
    rw [eq]
    rfl
  have hp : ∃ x ∈ g.surface, ¬ DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K))
      (exceptionFormula a.target [])) x.val := by rw [eq]; exact prop
  obtain ⟨Q,q,n,hQ,hn,proper,eqn,triple⟩ := GeomCut.triple (charts := a.charts)
    g a.surface hs irr a.target target hp k m b P degree u j₀ hu cross
  rw [eq] at proper
  obtain ⟨D,l,r,R,hl,hR,pairs⟩ := GeomReturnLocus.family a k b hb cover q.toMv n hn proper
  refine Instance.possible_of_families (L := Closure.F K) a k b D m l [[q]]
    (fun _ : Unit => Q) R hk hb hm hl ?_ (fun _ => hQ) hR ?_ ?_ ?_
  · intro f hf p hpf
    obtain rfl := List.mem_singleton.mp hf
    obtain rfl := List.mem_singleton.mp hpf
    exact ⟨n,hn⟩
  · obtain ⟨x,hx,hout⟩ := proper
    exact ⟨x,hx,fun ht => hout ((eqn _).mp ht)⟩
  · intro x y z hx hxy hyz hout
    exact ⟨(),triple x y z ((hs x).mpr hx) hxy hyz (fun h => hout ((eqn _).mpr h))⟩
  · intro x y hx hxy hin
    exact pairs x y ⟨hx,hxy,(eqn _).mp hin⟩

theorem possible {E : Type*} [Field E] [Algebra (Closure.F K) E]
    (a : Instance K d) (agree : a.chartAgreement) (stable : a.chartStability)
    (target : ∀ p ∈ a.target, ∃ n, p.toMv.IsHomogeneous n)
    (irr : IsIrreducible (loci a agree stable).surface)
    (dom : (loci a agree stable).surface ⊆ closure (definedValue a.geometricCharts ''
      ((loci a agree stable).surface ∩ atlasDomain a.geometricCharts)))
    (s : DegreeInput) (hJ : s.J = d)
    (cover : GeomReturnLocus.GraphCover a s.step.val (s.δ ^ s.step.val))
    (j₀ : Fin d) (least : IsLeast {i : Fin d | ∃ x ∈ (loci a agree stable).surface,
      x.val i ≠ 0} j₀)
    (f : Fin d → E) (φ : E →ₐ[Closure.F K] E)
    (source : GeomGenericSource.Generic (loci a agree stable) j₀ f)
    (c : Fin d → PolyExpr (Fin d) (Closure.F K)) (hc : c ∈ a.geometricCharts)
    (r : E) (hr : r ≠ 0) (pull : ∀ j, MvPolynomial.aeval f (c j).toMv = r * φ (f j))
    (generates : IntermediateField.adjoin (Closure.F K) (Set.range f) = ⊤)
    (hE : Algebra.trdeg (Closure.F K) E = 2)
    (degree : GeomSelected.DegreeData s (Submodule.span (Closure.F K) (Set.range f)) φ) :
    a.ProperTarget → ∃ p, a.accept p = true := by
  let g := loci a agree stable
  obtain ⟨ne,op,den⟩ := chart_of_least g s.step.val irr dom j₀ least
  letI : Nonempty (chart g s.step.val j₀) := ne.to_subtype
  have generic := GeomGenericAssembly.generic g s.step.val j₀ irr dom least f source φ c hc r hr pull
  obtain ⟨η,hη,h0,h1,h2⟩ := exists_embedding g s.step.val j₀ f φ generic
  have tr := trdeg_two g s.step.val j₀ η hη f h0 generates hE
  have field : GeomProjection.functionField (Submodule.span (Closure.F K) (Set.range f)) = ⊤ := by
    apply top_le_iff.mp
    rw [← generates]
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    exact (GeomFunctionField.functionField_le_iff.mp (le_refl _)) (Submodule.subset_span hz)
  let ι : chart g s.step.val j₀ → legal g s.step.val := Subtype.val
  have dense : DenseRange ι := by
    intro z
    have sub : chart g s.step.val j₀ ⊆ Set.range ι := fun w hw => ⟨⟨w,hw⟩,rfl⟩
    exact closure_mono sub (den z)
  obtain ⟨m,P,hm,hP,⟨u,hu⟩,cross⟩ := GeomChartClosed.certificate_at_step
    g s hJ ι continuous_subtype_val dense j₀ (fun z => z.property.1)
    (fun z => z.property.2) (monomialOrder _)
    (GeomGenericSource.chart_irreducible g _ j₀ irr.2 op)
    tr η hη φ f h0 h1 h2 _ rfl field degree _ rfl
  exact possible_of_section a g rfl irr.2 target s.step.val (s.δ ^ s.step.val)
    s.step.property.1 (one_le_pow₀ s.hδ) cover m hm P hP u j₀ hu cross

end Q476.GeomPossible
