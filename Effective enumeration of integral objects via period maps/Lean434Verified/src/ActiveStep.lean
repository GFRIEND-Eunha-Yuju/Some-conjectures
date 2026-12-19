import ActiveTransport
import PathAlgebraic
import InteriorCriterion

/-! # A representation on the interior and the normalisation step

The ambient finitely generated group need not be the image of the fundamental
 group of the interior. This allows one reduction for the whole atlas. The
line, its sections and the comparison exponent are fixed before that reduction.
The relative extension to the normalisation is a remaining geometric input.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

section Local
variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {O Y : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    {G : Type} [Group G] {o : O.ratPt}

/-- Only compatibility with an extension to the normalisation is required of
an algebraic realization. There is no requirement on an upstairs boundary. -/
def ExtendsOver (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)
    (σ : FundamentalGroup O.ratPt o →* G) : Prop :=
  ∀ (q : FiniteImage G) (A : SchFT ℂ) (π : A ⟶ O), Realizes σ q π →
    ∃ (d : Diagram D p a U O) (f : d.A ⟶ A), f ≫ π = d.ρ

/-- Algebraize the regular action before looking for a compatible extension.
The cover need not be connected and the homomorphism need not be onto. -/
theorem realization [Smooth O.π] (σ : FundamentalGroup O.ratPt o →* G) (q : FiniteImage G) :
    ∃ (A : SchFT ℂ) (π : A ⟶ O), Realizes σ q π := by
  obtain ⟨A,π,hf,he,hsur,hfr⟩ := smooth_based_frame σ q
  exact ⟨A,π,hf,he,hsur,π.finCovering_pt.covering,hfr⟩

/-- Choose the depth, reduce the ambient group, algebraize the action, and
use the active components of a resolution of the resulting cover. -/
theorem cover_of_representation [Smooth O.π] [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (hd : 0 < topologicalKrullDim Y.X) (H : Y.X.Line) (sec : MixedSections Y H)
    (l : ℕ) (hl : 0 < l) {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (Γ : Subgroup (M ≃ₗ[ℝ] M)) (fg : Γ.FG) (σ : FundamentalGroup O.ratPt o →* Γ)
    (finite : ∀ m : ℕ, (classes (generators hs he σ) m).Finite)
    (extend : ExtendsOver D p a U σ)
    (positive : ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
      [IsFinite ρ.hom] [Etale ρ.hom], ComparisonFor j ρ (UnramifiedWord hs he σ) H l) :
    CoverOnNormal (D := D) W N p a U := by
  have := IsProjective.isProper Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨s,hs',hb,_⟩ := (eventually_big_log sec.big (boundaryLine (Set.range j.hom)ᶜ)).exists
  obtain ⟨q,hq⟩ := reduce_classes Γ fg (generators hs he σ) (l * s) (finite _) ∅ Set.finite_empty
  obtain ⟨A,π,real⟩ := realization σ q
  obtain ⟨d,f,hf⟩ := extend q A π real
  have := d.irred
  have := d.fρ
  have := d.eρ
  exact path_cover hs he hd hl hs' hb d f hf
    (SeparatesShortWords.light hq.separates) real (positive d.A d.ρ)

/-- The representation is fixed on the open. Neither the finite quotient
nor the algebraic cover nor its projective model is supplied here. -/
def OnOpen (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop :=
  ∃ (O : SchFT ℂ), IrreducibleSpace O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
    0 < topologicalKrullDim O.X ∧
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : FiniteDimensional ℝ M)
    (Γ : Subgroup (M ≃ₗ[ℝ] M)) (o : O.ratPt) (σ : FundamentalGroup O.ratPt o →* Γ),
    Γ.FG ∧ ExtendsOver D p a U σ ∧
    ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData) (hs : Y.π.SNC I)
      (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support),
      (∀ m : ℕ, (classes (generators hs he σ) m).Finite) ∧
      ∃ (H : Y.X.Line) (_ : MixedSections Y H) (l : ℕ), 0 < l ∧
        ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
          [IsFinite ρ.hom] [Etale ρ.hom], ComparisonFor j ρ (UnramifiedWord hs he σ) H l

theorem OnOpen.cover (h : OnOpen D p a U) : CoverOnNormal (D := D) W N p a U := by
  obtain ⟨O,hi,hsm,hq,hd,M,hadd,hmod,hdim,Γ,o,σ,fg,ext,good⟩ := h
  obtain ⟨Y,j,ho,hden,hsm',hp,hY,ι,I,hI,he⟩ := base_pair O
  have := hI.finite
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨fin,H,sec,l,hl,pos⟩ := good Y j hden ι I hI he
  exact cover_of_representation hI he (hd.trans_eq (etale_dim j)) H sec l hl Γ fg σ fin ext pos
end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Residual condition on positive-dimensional saturated nodes. -/
def ActiveStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
  ∀ (W : SchFT ℂ) (a : W.X ⟶ D.U),
    AlgebraicGeometry.IsReduced W.X → 0 < topologicalKrullDim W.X →
    HasAction D a W.π → IsClosedImmersion (prod.lift W.π a) →
    ∀ (U : W.X.Opens) [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization],
    U = W.π.smoothLocus → IsDominant U.ι → Smooth (U.ι ≫ W.π) →
    HasAction D (U.ι ≫ a) (U.ι ≫ W.π) →
    nnNormal U.ι.normalization →
    (∃ h : pullback D.t (U.ι.fromNormalization ≫ a) ⟶ U.ι.normalization, Etale h ∧
      h ≫ U.ι.fromNormalization ≫ W.π =
        pullback.snd D.t (U.ι.fromNormalization ≫ a) ≫ U.ι.fromNormalization ≫ W.π ∧
      h ≫ U.ι.fromNormalization ≫ a = pullback.fst D.t (U.ι.fromNormalization ≫ a) ≫ D.s) →
    OnOpen D (normMap W U) a U

theorem normal_of_active (step : ActiveStep D) : NormalStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  exact (step W a hred hd hx hc U hu hi hs hy hn he).cover

#print axioms realization
#print axioms cover_of_representation
#print axioms OnOpen.cover
#print axioms normal_of_active
end
end Positive.Active
