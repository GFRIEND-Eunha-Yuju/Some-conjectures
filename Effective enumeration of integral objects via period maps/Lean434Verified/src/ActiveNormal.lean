import ActiveWindow
import SNCFinite

/-! # Genuine normal tori in the finite reduction and the cover criterion

We select the inverse charts together with a germ at their centre. Finiteness
of the set of classes now follows from the geometry of the SNC strata. The
finite quotient is chosen after the line and its comparison exponent.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter Topology OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved PathGeneration
open PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O A Z : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {l s m : ℕ} {H : Y.X.Line}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    {G : Type} [Group G] {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G}
    {π : A ⟶ O} {Q : FiniteImage G} {μ : Z ⟶ Y}

def matrices (σ : FundamentalGroup O.ratPt o →* G)
    (d : SliceTuples j I o (normalSlice hs he)) (i : Fin d.val.1) := σ (d.val.2 i)

omit [Fintype ι] in
theorem matrices_finite (σ : FundamentalGroup O.ratPt o →* G) (m : ℕ) :
    (classes (matrices hs he σ) m).Finite :=
  classes_map σ (classes_normalSlice hs he o m)

/-- Test the original monodromy for all the choices of ordering and paths. -/
def Clean (σ : FundamentalGroup O.ratPt o →* G) (b : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∀ (n : ℕ) (e : Fin n ≃ Scheme.Hom.active b.center I),
    let F := normalSlice hs he b e
    ∀ (v : ℂ × (Fin n → ℂ)) (hv : v ∈ domain n F.R)
      (r : Path o (normalTorus F.cont hv 1)),
      word (fun i => σ (basedAxes (normalTorus F.cont hv) r i))
        (fun i => analyticOrderNatAt (F.φ i) 0) = 1

theorem clean_of_low (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
    (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom] (f : M.A ⟶ A) (hf : f ≫ π = ρ)
    (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    (sep : AvoidsLightWords (matrices hs he σ) m Q) (real : Realizes σ Q π)
    (b : Arc M.μ (Set.range j.hom)ᶜ) (t : ℕ)
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m) : Clean hs he σ b := by
  obtain ⟨_,_,_,hp,⟨B⟩⟩ := real
  intro n e F v hv r
  let d := normalTorus F.cont hv
  let c : SliceTuples j I o (normalSlice hs he) := ⟨⟨n,basedAxes d r⟩,M.Z,M.μ,b,e,v,hv,r,rfl⟩
  have ax : AxisAction π.pt (matrices hs he σ c) Q d :=
    B.axisAction d r 1 (fun i => by simp [matrices,c])
  refine low_slice hs he M ρ hc hb sep b ho ht (c := c) F ⟨v,hv,?_⟩
  refine restrict_axis ax ⟨f.pt,f.continuous_pt _⟩ ?_
  subst ρ
  exact fun _ => rfl

/-- A representation and a single compatible realization for each quotient
suffice. One can alternatively start with the extension for every realization. -/
theorem cover_of_normal_tori [Smooth O.π] [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (hd : 0 < topologicalKrullDim Y.X) (H : Y.X.Line) (big : Big H)
    (l : ℕ) (hl : 0 < l) {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Γ : Subgroup (M ≃ₗ[ℝ] M)) (fg : Γ.FG) (σ : FundamentalGroup O.ratPt o →* Γ)
    (ext : Compatible D p a U σ ∨ ExtendsOver D p a U σ)
    (positive : ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
      [IsFinite ρ.hom] [Etale ρ.hom], ComparisonFor j ρ (Clean hs he σ) H l) :
    CoverOnNormal (D := D) W N p a U := by
  have := IsProjective.isProper Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨s,hs',hb,_⟩ := (eventually_big_log big (boundaryLine (Set.range j.hom)ᶜ)).exists
  obtain ⟨q,hq⟩ := reduce_classes Γ fg (matrices hs he σ) (l * s)
    (matrices_finite hs he σ _) ∅ Set.finite_empty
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
    (Clean hs he σ) ?_ (positive d.A d.ρ)
  intro B ρ _ _ e eq hc hB
  apply clean_of_low hs he B ρ (e ≫ f) _ hc hB (SeparatesShortWords.light hq.separates) hreal
  rw [Category.assoc,hf,eq]

#print axioms matrices_finite
#print axioms clean_of_low
#print axioms cover_of_normal_tori
end
end Positive.Active
