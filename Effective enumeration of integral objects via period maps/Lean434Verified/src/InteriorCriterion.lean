import ResolvedStep

/-! # The normalisation criterion with both compactifications constructed

The algebraic input consists of a smooth quasi-projective open and the finite
cover diagram for one quotient. The logarithmic sections and boundary tests
are assumptions on the base. No compactification is a computational input.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Resolved
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

section Local
variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U}
    {U : W.X.Opens} {O Y : SchFT ℂ} {j : O ⟶ Y} {ι : Type} {I : ι → Y.X.IdealSheafData}

/-- Once the global logarithmic ratios on the base are known, it is enough
that the chosen quotient acts on an algebraic cover with the indicated local
behaviour. No projective model of the total space is part of this definition. -/
def LocalData (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)
    (j : O ⟶ Y) [Smooth Y.π] [IsIntegral Y.X] [IsProjective Y.π]
    (I : ι → Y.X.IdealSheafData) (h : NC Y.π (Set.range j.hom)ᶜ) : Prop := by
  have := IsProjective.isProper Y.π
  exact ∃ (H : MixedSections Y (logCanonical Y.π (Set.range j.hom)ᶜ))
      (l r d b : ℕ) (u : Fin r → ℕ) (k : Fin l → ℕ)
      (gen : ∀ i : Fin r, Fin (u i) → (Matrix (Fin d) (Fin d) ℂ)ˣ)
      (arrow : Fin b → (Matrix (Fin d) (Fin d) ℂ)ˣ)
      (T : (c : Fin l) → Fin (k c) → transportSubgroup gen arrow)
      (F : Diagram D p a U O),
      BaseTest F.ρ j I T (boundaryImage gen arrow T h H.big) (boundaryDepth h H.big)

/-- The selected finite image, its depth and the resulting general-type
model are obtained by the proof, before applying the arithmetic reduction. -/
theorem local_cover [IsOpenImmersion j.hom] [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (hd : 0 < topologicalKrullDim Y.X) (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support)
    (data : LocalData D p a U j I (SNC.nc ⟨ι,I,hs,he⟩)) :
    CoverOnNormal (D := D) W N p a U := by
  have h : NC Y.π (Set.range j.hom)ᶜ := SNC.nc ⟨ι,I,hs,he⟩
  have := IsProjective.isProper Y.π
  have := hs.finite
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨H,l,r,d,b,u,k,gen,arrow,T,F,test⟩ := data
  exact cover_at_boundaryDepth h H.big (F.ramified hd hs he
    (SeparatesShortWords.light (boundaryImage_preserves gen arrow T h H.big).separates) test)

/-- A formulation with no prior choice of a compactification. -/
def Interior (D : Atlas S) (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens) : Prop :=
  ∃ (O : SchFT ℂ), IrreducibleSpace O.X ∧ Smooth O.π ∧ IsQuasiProjective O.π ∧
    0 < topologicalKrullDim O.X ∧
    ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) (I : ι → Y.X.IdealSheafData) (hs : Y.π.SNC I)
      (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support),
      LocalData D p a U j I (SNC.nc ⟨ι,I,hs,he⟩)

theorem Interior.cover (data : Interior D p a U) : CoverOnNormal (D := D) W N p a U := by
  obtain ⟨O,hi,hs,hq,hd,good⟩ := data
  obtain ⟨Y,j,ho,hden,hsm,hp,hY,ι,I,hI,he⟩ := base_pair O
  exact local_cover (hd.trans_eq (etale_dim j)) hI he (good Y j hden ι I hI he)
end Local

variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme}

/-- Residual condition on positive-dimensional saturated nodes. -/
def InteriorStep (D : Atlas (placeOpen K s).toScheme) : Prop :=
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
    Interior D (normMap W U) a U

theorem normal_of_interior (step : InteriorStep D) : NormalStep D := by
  intro W a hred hd hx hc U hq hf hu hi hs hy hn he
  exact (step W a hred hd hx hc U hu hi hs hy hn he).cover

#print axioms local_cover
#print axioms Interior.cover
#print axioms normal_of_interior
end
end Positive.Resolved
