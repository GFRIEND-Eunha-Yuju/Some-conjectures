import AtlasArcInfinite

/-! # The §4.3 cover using only models with torsion-free monodromy

The comparison exponent is fixed before choosing the finite quotient. The
active logarithmic divisor can be tested by infinite image on punctured discs.
The global comparison of line bundles remains a geometric input. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved PathGeneration
open PathGeneration.LocalSystem TransportAdapter
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O A Z : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {o : O.ratPt}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

omit [Fintype ι] in
/-- Both requirements hold for a single quotient of the whole chain group. -/
theorem reduce_light_torsionFree (Γ : Subgroup (M ≃ₗ[ℝ] M)) (fg : Γ.FG)
    (σ : FundamentalGroup O.ratPt o →* Γ) (m : ℕ) :
    ∃ q : FiniteImage Γ, AvoidsLightWords (matrices hs he σ) m q ∧ TorsionFreeKernel q := by
  obtain ⟨q₀,hq₀⟩ := reduce_classes Γ fg (matrices hs he σ) m
    (matrices_finite hs he σ _) ∅ Set.finite_empty
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).mpr fg
  obtain ⟨q,hle,hfree⟩ := torsionFree_refinement ((complexMatrix M).comp Γ.subtype)
    ((complexMatrix_injective M).comp Subtype.coe_injective) q₀
  refine ⟨q,?_,hfree⟩
  intro c t ht hq
  exact SeparatesShortWords.light hq₀.separates c t ht (hle hq)

variable [Smooth O.π] [ConnectedSpace O.X] [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

include hs he in
/-- Comparison is needed only for covers where finite original monodromy is
trivial, and the divisor is selected using infinite monodromy. -/
theorem cover_of_infinite_arcs
    (hd : 0 < topologicalKrullDim Y.X) (H : Y.X.Line) (big : Big H)
    (l : ℕ) (hl : 0 < l)
    (Γ : Subgroup (M ≃ₗ[ℝ] M)) (fg : Γ.FG) (σ : FundamentalGroup O.ratPt o →* Γ)
    (ext : Compatible D p a U σ ∨ ExtendsOver D p a U σ)
    (positive : ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
      [IsFinite ρ.hom] [Etale ρ.hom], TorsionFreeOn σ ρ → ComparisonFor j ρ (ArcFinite j σ) H l) :
    CoverOnNormal (D := D) W N p a U := by
  have := IsProjective.isProper Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨s,hs',hb,_⟩ := (eventually_big_log big (boundaryLine (Set.range j.hom)ᶜ)).exists
  obtain ⟨q,hq,free⟩ := reduce_light_torsionFree hs he Γ fg σ (l * s)
  have exists_cover : ∃ (A : SchFT ℂ) (π : A ⟶ O), Realizes σ q π ∧
      ∃ (d : Diagram D p a U O) (f : d.A ⟶ A), f ≫ π = d.ρ := by
    rcases ext with ext | ext
    · obtain ⟨A,π,h,⟨w⟩⟩ := ext q
      exact ⟨A,π,h,w.branch h⟩
    · obtain ⟨A,π,h⟩ := realization σ q
      exact ⟨A,π,h,ext q A π h⟩
  obtain ⟨A,π,hreal,d,f,hf⟩ := exists_cover
  have := d.irred
  have := d.fρ
  have := d.eρ
  refine local_cover_of_test hd (SNC.nc ⟨ι,I,hs,he⟩) hl hs' hb d
    (ArcFinite j σ) ?_ (positive d.A d.ρ (torsionFreeOn_of_realizes hreal free f hf))
  intro B ρ _ _ e eq hc hB b t ht hlt
  have hclean := clean_of_low hs he B ρ (e ≫ f) (by rw [Category.assoc,hf,eq])
    hc hB hq hreal b t ht hlt
  obtain ⟨R,u,v,hu,hv,hvR,r,hp,h1⟩ := (clean_iff_arcTrivial hs he).mp hclean
  refine ⟨R,u,v,hu,hv,hvR,r,hp,?_⟩
  rw [Disc.finite_iff_circle, (Disc.monodromy_eq_one_iff _ hu hv hvR r).mp h1]
  exact IsOfFinOrder.one

#print axioms reduce_light_torsionFree
#print axioms cover_of_infinite_arcs
end
end Positive.Active
