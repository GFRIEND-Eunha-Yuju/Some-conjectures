import ActiveSplit
import ActivePositivity

/-! # General type on the open cover via the active boundary

The geometry enters via a comparison on a smooth compactification with the
reduced divisor of nontrivial meridians. The comparison exponent and the big
line on the base are fixed before the finite image is chosen. The construction
does not require a lower bound on ramification above omitted components.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped ENat
open Filter Topology OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O A : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G} {Q : FiniteImage G}
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {l s : ℕ} {H : Y.X.Line}

/-- The additional positivity requirement on the actual cover. In particular,
there is no effectivity or ramification assumption on the omitted part. -/
def ComparisonFor (j : O ⟶ Y) (ρ : A ⟶ O)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop)
    (H : Y.X.Line) (l : ℕ) : Prop :=
  ∀ (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
    DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
      ∀ P : Split μ (Set.range j.hom)ᶜ test,
        Approximable ((logCanonical (μ.hom ≫ Y.π) P.divisor) ^ l / μ.hom.lineMap H)

def Comparison (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (ρ : A ⟶ O) (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G) (H : Y.X.Line) (l : ℕ) : Prop :=
  ComparisonFor j ρ (Trivial hs he ρ T Q) H l

omit [Fintype ι] in
theorem comparison_of_forms (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) {ρ : A ⟶ O}
    (h : ∀ (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
      (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
      DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
        ∀ P : Split μ (Set.range j.hom)ᶜ (Trivial hs he ρ T Q),
          Forms (μ.hom ≫ Y.π) P.divisor (μ.hom.lineMap H) l) : Comparison hs he ρ T Q H l := by
  intro Z hz hsm hp w hw μ hμ hd hc hb P
  exact (h Z w μ hd hc hb P).determinant P.crossings

variable [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

/-- Construct the smooth relative model, the transverse arcs and the active
boundary. Apply positivity only after the splitting has been performed. -/
theorem local_cover_of_test (hdim : 0 < topologicalKrullDim Y.X)
    (h : NC Y.π (Set.range j.hom)ᶜ)
    (hl : 0 < l) (hpos : 0 < s) (hH : Big (H ^ s / boundaryLine (Set.range j.hom)ᶜ))
    (d : Diagram D p a U O)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop)
    (low : ∀ (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
      (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom] (e : M.A ⟶ d.A), e ≫ d.ρ = ρ →
      M.v ≫ ρ ≫ j = M.w ≫ M.μ →
      M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ →
      ∀ b : Arc M.μ (Set.range j.hom)ᶜ, ∀ t : ℕ,
        analyticOrderAt b.trace 0 = (t : ℕ∞) → t < l * s → test b)
    (comp : ComparisonFor j d.ρ test H l) : CoverOnNormal (D := D) W N p a U := by
  have := d.fρ
  have := d.eρ
  have := d.irred
  obtain ⟨Z,w,μ,hc,hw,hd,hi,hsm,hp,hμ,hsq,hb,hsnc,hz,het⟩ := covering_pair d.ρ j
  let M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ :=
    ⟨d.V,d.B,d.A,d.A,Z,d.q,d.i,d.f,𝟙 _,w,μ,hi,d.finite,d.etale,d.openB,d.overU,
      d.surj,d.action,by change IsOpenImmersion (𝟙 d.A.X); infer_instance,hw,inferInstance,
      hp,hdim.trans_eq hz.symm,hsnc,het⟩
  have hc' : M.v ≫ d.ρ ≫ j = M.w ≫ M.μ := (Category.id_comp _).trans hc.symm
  obtain ⟨P,hle⟩ := split_of_low (μ := μ) (m := l * s) h hsnc test
    (low M d.ρ (𝟙 _) (Category.id_comp _) hc' hb)
  have hram := effective_of_ideal μ.hom h P.crossings (exists_off_snc hsnc) hle
  have hlog := comp Z w μ hd hc hsq P
  have := dominant_of_etale_point het
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := quasiSeparatedSpace_of_quasiSeparated Z.π
  have halg : letI := μ.hom.mapFn.toAlgebra; Algebra.IsAlgebraic Y.X.Fn Z.X.Fn := by
    let := μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point het
    exact Algebra.IsAlgebraic.of_finite _ _
  have hbig : Big (canonical (μ.hom ≫ Y.π)) :=
    big_of_approximation μ.hom halg hl hpos hH hram hlog
  have hbZ : Big (canonical Z.π) := by rw [← μ.over]; exact hbig
  have := d.finite
  have := d.etale
  have := d.openB
  have := d.surj
  have : IsDominant w.hom := ⟨hd⟩
  let v : d.A ⟶ d.A := 𝟙 d.A
  have : IsOpenImmersion v.hom := M.openA
  exact common_open (D := D) p a U d.q d.i d.overU d.f d.action v w (hdim.trans_eq hz.symm) hbZ

theorem local_cover (hdim : 0 < topologicalKrullDim Y.X) (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (hl : 0 < l) (hpos : 0 < s) (hH : Big (H ^ s / boundaryLine (Set.range j.hom)ᶜ))
    (d : Diagram D p a U O) (sep : AvoidsLightWords T (l * s) Q)
    (labels : Markings hs he d.ρ T Q) (comp : Comparison hs he d.ρ T Q H l) :
    CoverOnNormal (D := D) W N p a U := by
  refine local_cover_of_test hdim (SNC.nc ⟨ι,I,hs,he⟩) hl hpos hH d
    (Trivial hs he d.ρ T Q) ?_ comp
  intro M ρ _ _ e eq hc hb b t ho ht
  obtain ⟨c,ec,hm⟩ := labels _ b
  refine ⟨c,ec,hm,low_at hs he M ρ hc hb sep b ho ht ?_⟩
  obtain ⟨v,hv,g,F,act⟩ := hm
  refine ⟨v,hv,g,fun z => F ⟨e.pt z.val,?_⟩,?_⟩
  · subst ρ; exact z.property
  · intro i u v l hl
    apply act i _ _ (l.map (e.continuous_pt _))
    subst ρ; exact hl

#print axioms local_cover_of_test
#print axioms comparison_of_forms
#print axioms local_cover
end
end Positive.Active
