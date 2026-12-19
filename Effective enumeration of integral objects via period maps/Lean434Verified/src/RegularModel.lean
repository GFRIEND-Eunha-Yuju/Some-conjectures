import ArcRegularLift

/-! # The model of a single component in §4.3

The construction allows a prescribed point in the finite cover. The active
boundary on its component is selected by actual frame transport. Its ideal
bound is proved before asking for any logarithmic positivity.
-/
noncomputable section
open Set Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec
open TransverseOrders BoundaryDetection
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {m l s : ℕ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}

/-- The component and its compactification are chosen together. The ideal
bound concerns just the selected components, including at intersections. -/
structure SheetModel (π : A ⟶ O) (j : O ⟶ Y)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop) (m : ℕ) where
  C : SchFT ℂ
  v : C ⟶ A
  Z : SchFT ℂ
  w : C ⟶ Z
  μ : Z ⟶ Y
  irr : IrreducibleSpace C.X
  op : IsOpenImmersion v.hom
  cl : IsClosedImmersion v.hom
  fin : IsFinite (v ≫ π).hom
  et : Etale (v ≫ π).hom
  inc : IsOpenImmersion w.hom
  dense : DenseRange w.hom
  integral : IsIntegral Z.X
  smooth : Smooth Z.π
  proj : IsProjective Z.π
  rel : IsProjective μ.hom
  square : IsPullback (v ≫ π).hom w.hom j.hom μ.hom
  snc : SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' (Set.range j.hom)ᶜ)
  point : ∃ x, μ.hom.EtaleAt x
  boundary : Split μ (Set.range j.hom)ᶜ test
  ram : (boundaryIdeal (Set.range j.hom)ᶜ).comap μ.hom ≤ boundaryIdeal boundary.divisor ^ m

namespace SheetModel
variable {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}

/-- The window need not meet just one orbit of the restricted action. -/
theorem component [Smooth O.π] [IsFinite π.hom] [Etale π.hom] (x : A.X) :
    ∃ (C : SchFT ℂ) (v : C ⟶ A), IrreducibleSpace C.X ∧ IsOpenImmersion v.hom ∧
      IsClosedImmersion v.hom ∧ IsFinite (v ≫ π).hom ∧ Etale (v ≫ π).hom ∧ x ∈ range v.hom := by
  have smooth : Smooth A.π := by rw [← π.over]; infer_instance
  have hh := A.π.isClopen_component_of_smooth (irreducibleComponent_mem_irreducibleComponents x)
  let T : A.X.Opens := ⟨irreducibleComponent x,hh.isOpen⟩
  have ht : IsClosedImmersion T.ι := .of_isPreimmersion _ (T.range_ι.symm ▸ hh.isClosed)
  have hi : IrreducibleSpace T :=
    isIrreducible_iff_irreducibleSpace.mp isIrreducible_irreducibleComponent
  have hTC : IsSFT (T.ι ≫ A.π) := by constructor
  let C : SchFT ℂ := ⟨_,T.ι ≫ A.π⟩
  let v : C ⟶ A := ⟨T.ι,rfl⟩
  refine ⟨C,v,hi,?_,ht,?_,?_,?_⟩
  · change IsOpenImmersion T.ι; infer_instance
  · change IsFinite (T.ι ≫ π.hom); infer_instance
  · change Etale (T.ι ≫ π.hom); infer_instance
  · change x ∈ Set.range T.ι; rw [T.range_ι]; exact mem_irreducibleComponent

/-- The only line estimate used below is on the selected divisor of this model. -/
def Comparison (B : SheetModel π j test m) (D : Y.X.Line) (l : ℕ) : Prop :=
  Approximable ((logCanonical (B.μ.hom ≫ Y.π) B.boundary.divisor) ^ l / B.μ.hom.lineMap D)

variable [IsIntegral Y.X]

theorem sheet (B : SheetModel π j test (l * s)) (h : NC Y.π (Set.range j.hom)ᶜ)
    {D : Y.X.Line} (hl : 0 < l) (hpos : 0 < s)
    (hD : Big (D ^ s / boundaryLine (Set.range j.hom)ᶜ))
    (hlog : B.Comparison D l) : GeneralTypeSheet A := by
  have := B.integral
  have := B.smooth
  have := B.proj
  have := B.rel
  have hram := effective_of_ideal B.μ.hom h B.boundary.crossings (exists_off_snc B.snc) B.ram
  have := dominant_of_etale_point B.point
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  have := QuasiCompact.compactSpace_of_compactSpace B.Z.π
  have := quasiSeparatedSpace_of_quasiSeparated B.Z.π
  have halg : letI := B.μ.hom.mapFn.toAlgebra; Algebra.IsAlgebraic Y.X.Fn B.Z.X.Fn := by
    let := B.μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point B.point
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb : Big (canonical (B.μ.hom ≫ Y.π)) :=
    big_of_approximation B.μ.hom halg hl hpos hD hram hlog
  refine ⟨B.C,B.Z,B.irr,B.smooth,B.integral,B.proj,B.v,B.w,B.op,B.inc,B.dense,?_⟩
  rw [← B.μ.over]; exact hb
end SheetModel

attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
namespace SelectedFrame.Restriction
variable {F : SelectedFrame G H L f P} (r : F.Restriction)
    {j : P.O ⟶ Y} [IsOpenImmersion j.hom] [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    {ι : Type} {I : ι → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    {π : A ⟶ P.O} {q : FiniteImage (F.C.loopGroup r.b)}

/-- The exponent box, the torsion-free kernel and the algebraic realization
provide all the hypotheses needed for the splitting on any component. -/
theorem model_at (real : Realizes r.monodromy q π) (free : TorsionFreeKernel q)
    (sep : PreservesInertia (matrices hs he r.monodromy) m q) (x : A.X) :
    ∃ B : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m,
      x ∈ range B.v.hom ∧ TorsionFreeOn r.monodromy (B.v ≫ π) := by
  have := real.1
  have := real.2.1
  obtain ⟨C,v,hirr,hv,hc,hf,het,hx⟩ := SheetModel.component (π := π) x
  obtain ⟨Z,w,μ,_,hw,hd,hi,hsm,hp,hμ,hsq,_,hsnc,_,he₀⟩ := covering_pair (v ≫ π) j
  have h := SNC.nc (show SNC Y.π (Set.range j.hom)ᶜ from ⟨ι,I,hs,he⟩)
  obtain ⟨D,hle⟩ := split_of_low (μ := μ) (m := m) h hsnc
    (AtlasArc F.B F.C.covering F.C.laws j)
    (fun _ _ => r.atlasArc_of_low hs he real free v rfl hsq sep)
  exact ⟨⟨C,v,Z,w,μ,hirr,hv,hc,hf,het,hw,hd,hi,hsm,hp,hμ,hsq,hsnc,he₀,D,hle⟩,
    hx,torsionFreeOn_of_realizes real free v rfl⟩

/-- The component containing the identity in a based marking always exists. -/
theorem deep_model (m : ℕ) (start : FiniteImage (F.C.loopGroup r.b)) :
    ∃ (q : FiniteImage (F.C.loopGroup r.b)) (A : SchFT ℂ) (π : A ⟶ P.O)
      (B : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m),
      q.map.ker ≤ start.map.ker ∧ PreservesInertia (matrices hs he r.monodromy) m q ∧
      TorsionFreeKernel q ∧ Realizes r.monodromy q π ∧ TorsionFreeOn r.monodromy (B.v ≫ π) := by
  obtain ⟨q,A,π,le,hq,free,real,_⟩ := r.deep hs he m start
  obtain ⟨hp,⟨K⟩⟩ := real.2.2.2
  obtain ⟨B,_,tf⟩ := r.model_at hs he real free hq (K.coord 1).val.val.support
  exact ⟨q,A,π,B,le,hq,free,real,tf⟩

#print axioms SheetModel.component
#print axioms SheetModel.sheet
#print axioms model_at
#print axioms deep_model
end SelectedFrame.Restriction
end Positive.Active
end
