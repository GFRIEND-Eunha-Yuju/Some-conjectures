import ActiveCriterion
import PathLocalSystem

/-! # Testing the original representation on every based boundary torus

The test here mentions neither a finite quotient nor sheet labels. The proof
uses a based frame on the full cover and restricts it to any chosen branch.
The selected open may be only a component of the algebraic realization.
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
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {Y O A Z : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData} {l s m : ℕ} {H : Y.X.Line}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    {G : Type} [Group G] {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G}
    {π : A ⟶ O} {Q : FiniteImage G} {μ : Z ⟶ Y}

/-- For every ordering of the branches, every reference torus in the
SNC slice and every connecting path, the weighted product is trivial in
the original monodromy group. -/
def UnramifiedWord (σ : FundamentalGroup O.ratPt o →* G) (b : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∀ (n : ℕ) (e : Fin n ≃ Scheme.Hom.active b.center I),
    let F := slice hs he b e
    ∀ (v : ℂ × (Fin n → ℂ)) (hv : v ∈ domain n F.R)
      (r : Path o (normalTorus F.cont hv 1)),
      word (fun i => σ (basedAxes (normalTorus F.cont hv) r i))
        (fun i => analyticOrderNatAt (F.φ i) 0) = 1

/-- Single-valued punctured lifts force the actual based words to vanish. -/
theorem low_transport (M : BoundaryModel (D := D) p a U Y (Set.range j.hom)ᶜ)
    (ρ : M.A ⟶ O) [IsFinite ρ.hom] [Etale ρ.hom] (f : M.A ⟶ A) (hf : f ≫ π = ρ)
    (hc : M.v ≫ ρ ≫ j = M.w ≫ M.μ)
    (hb : M.μ.hom ⁻¹' (Set.range j.hom)ᶜ = (Set.range M.w.hom)ᶜ)
    (sep : AvoidsLightWords (generators hs he σ) m Q) (real : Realizes σ Q π)
    (b : Arc M.μ (Set.range j.hom)ᶜ) (t : ℕ)
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m) : UnramifiedWord hs he σ b := by
  obtain ⟨_,_,_,hp,⟨B⟩⟩ := real
  intro n e F v hv r
  let d := normalTorus F.cont hv
  let c : Tuples hs he o := ⟨⟨n,basedAxes d r⟩,M.Z,M.μ,b,e,v,hv,r,rfl⟩
  have ax : AxisAction π.pt (generators hs he σ c) Q d :=
    B.axisAction d r 1 (fun i => by simp [generators,c])
  refine low_at hs he M ρ hc hb sep b ho ht (c := c) (e := e) ⟨v,hv,?_⟩
  refine restrict_axis ax ⟨f.pt,f.continuous_pt _⟩ ?_
  subst ρ
  exact fun _ => rfl

variable [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

/-- Positivity is formulated relative to the original representation,
independently of the reduction used to obtain the cover. -/
theorem path_cover (hdim : 0 < topologicalKrullDim Y.X)
    (hl : 0 < l) (hpos : 0 < s) (hH : Big (H ^ s / boundaryLine (Set.range j.hom)ᶜ))
    (d : Diagram D p a U O) (f : d.A ⟶ A) (hf : f ≫ π = d.ρ)
    (sep : AvoidsLightWords (generators hs he σ) (l * s) Q) (real : Realizes σ Q π)
    (comp : ComparisonFor j d.ρ (UnramifiedWord hs he σ) H l) :
    CoverOnNormal (D := D) W N p a U := by
  refine local_cover_of_test hdim (SNC.nc ⟨ι,I,hs,he⟩) hl hpos hH d
    (UnramifiedWord hs he σ) ?_ comp
  intro M ρ _ _ e eq hc hb
  apply low_transport hs he M ρ (e ≫ f) _ hc hb sep real
  rw [Category.assoc,hf,eq]

#print axioms low_transport
#print axioms path_cover
end
end Positive.Active
