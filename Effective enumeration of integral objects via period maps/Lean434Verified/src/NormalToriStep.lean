import ActiveNormal

/-! # A geometric criterion using one good compactification

There are no finiteness assumptions on the monodromy words. It suffices to
supply the line on one compactification. The group and its representation
are fixed before passing to a finite quotient. A separate constructor obtains
the compactification from the smooth interior and uses section data.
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
    {U : W.X.Opens}

/-- Data over one SNC completion. The pullback bound must be uniform in the
finite cover and the active divisor. -/
def OnPair (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop :=
  ∃ (O : SchFT ℂ) (_ : Smooth O.π)
    (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : FiniteDimensional ℝ M)
    (Γ : Subgroup (M ≃ₗ[ℝ] M)) (o : O.ratPt) (σ : FundamentalGroup O.ratPt o →* Γ),
    Γ.FG ∧ (Compatible D p a U σ ∨ ExtendsOver D p a U σ) ∧
  ∃ (Y : SchFT ℂ) (_ : Smooth Y.π) (_ : IsProjective Y.π) (_ : IsIntegral Y.X)
    (j : O ⟶ Y) (_ : IsOpenImmersion j.hom) (ι : Type) (_ : Fintype ι)
    (I : ι → Y.X.IdealSheafData) (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support),
    0 < topologicalKrullDim Y.X ∧
    ∃ (H : Y.X.Line) (_ : Big H) (l : ℕ), 0 < l ∧
      ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
        [IsFinite ρ.hom] [Etale ρ.hom], ComparisonFor j ρ (Clean hs he σ) H l

theorem OnPair.cover (h : OnPair D p a U) : CoverOnNormal (D := D) W N p a U := by
  obtain ⟨O,hsm,M,hadd,hmod,hdim,Γ,o,σ,fg,ext,Y,hy,hp,hint,j,hj,ι,hι,I,hs,he,hd,H,big,l,hl,pos⟩ := h
  exact cover_of_normal_tori hs he hd H big l hl Γ fg σ ext pos

/-- When the section comparison is available on all compactifications,
construct a suitable one by embedded resolution. -/
def OnInterior (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop :=
  ∃ (O : SchFT ℂ), IrreducibleSpace O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
    0 < topologicalKrullDim O.X ∧
  ∃ (M : Type) (_ : AddCommGroup M) (_ : Module ℝ M) (_ : FiniteDimensional ℝ M)
    (Γ : Subgroup (M ≃ₗ[ℝ] M)) (o : O.ratPt) (σ : FundamentalGroup O.ratPt o →* Γ),
    Γ.FG ∧ (Compatible D p a U σ ∨ ExtendsOver D p a U σ) ∧
    ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData) (hs : Y.π.SNC I)
      (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support),
      ∃ (H : Y.X.Line) (_ : MixedSections Y H) (l : ℕ), 0 < l ∧
        ∀ (A : SchFT ℂ) [IrreducibleSpace A.X] (ρ : A ⟶ O)
          [IsFinite ρ.hom] [Etale ρ.hom], ComparisonFor j ρ (Clean hs he σ) H l

theorem OnInterior.pair (h : OnInterior D p a U) : OnPair D p a U := by
  obtain ⟨O,hi,hsm,hq,hd,M,hadd,hmod,hdim,Γ,o,σ,fg,ext,good⟩ := h
  obtain ⟨Y,j,ho,hden,hsm',hp,hY,ι,I,hI,he⟩ := base_pair O
  have := hI.finite
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H,sec,l,hl,pos⟩ := good Y j hden ι I hI he
  have := IsProjective.isProper Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  exact ⟨O,hsm,M,hadd,hmod,hdim,Γ,o,σ,fg,ext,Y,hsm',hp,hY,j,ho,ι,inferInstance,I,hI,he,
    hd.trans_eq (etale_dim j),H,sec.big,l,hl,pos⟩

end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Residual condition on positive-dimensional saturated nodes. -/
def NormalToriStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
    OnPair D (normMap W U) a U

theorem normal_of_normal_tori (step : NormalToriStep D) : NormalStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  exact (step W a hred hd hx hc U hu hi hs hy hn he).cover

#print axioms OnPair.cover
#print axioms OnInterior.pair
#print axioms normal_of_normal_tori
end
end Positive.Active
