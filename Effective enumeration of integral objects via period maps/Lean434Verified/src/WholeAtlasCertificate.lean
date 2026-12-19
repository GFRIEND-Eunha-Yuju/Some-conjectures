import WholeAtlasAction
import WholeFieldCertificate
import PositiveSectionFixed

/-! # Definition 3.1 on a fixed atlas over one number field

All modifications, covers, opens, actions, sections and maps below live over
one and the same `F`.  In particular, no part of the finite étale cover is
restricted to the isomorphism locus.  The open is taken only after the cover.
The descent of each arrow is tested on arbitrary schemes, not just fields. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta Bridge434.Jac
open scoped TensorProduct
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} {D : Atlas S} {F : IntermediateField ℚ ℂ}
  {Z₀ : Scheme.{0}} {z : Z₀ ⟶ Sp F} {α : Z₀ ⟶ D.U}

/-- The actual hyperplane line of the given embedding, not an unspecified
ample bundle. The section is nonzero as a global section. -/
def HyperplaneSection {Y : Scheme.{0}} {ρ : Y ⟶ Sp F} [Smooth ρ] [IsIntegral Y]
    (e : ProjectiveEmbedding ρ) : Prop :=
  ∃ (m : ℕ) (_ : 0 < m) (σ : Γ(Geometry.Bridge.sheaf (Geometry.canonical ρ ^ m / pullLine e), ⊤)),
    σ ≠ 0

theorem HyperplaneSection.hasSection {Y : Scheme.{0}} {ρ : Y ⟶ Sp F} [Smooth ρ] [IsIntegral Y]
    {e : ProjectiveEmbedding ρ} (h : HyperplaneSection e) : HasSection ρ :=
  ⟨pullLine e, pullLine_ample e, h⟩

/-- Definition 3.1, with the atlas of `Z_F` and its action fixed. Positive rank
at all points of a finite étale map is expressed by surjectivity. -/
def AtlasCertificate (A₀ : AtlasAction D α z) : Prop :=
  ∃ (N : Scheme.{0}) (p : N ⟶ Z₀) (m : ℕ) (_ : 0 < m) (c : N ⟶ PSpace (Fin m))
    (_ : IsClosedImmersion (prod.lift p c)) (A₁ : AtlasAction D (p ≫ α) (p ≫ z))
    (_ : A₁.Equivariant A₀ p) (O : Z₀.Opens) (_ : A₀.Saturated O) (_ : Dense (O : Set Z₀))
    (_ : IsIso (p ∣_ O)) (V : Scheme.{0}) (q : V ⟶ N) (_ : IsFinite q)
    (_ : Etale q) (_ : Surjective q) (A₂ : AtlasAction D (q ≫ p ≫ α) (q ≫ p ≫ z))
    (_ : A₂.Equivariant A₁ q) (L : V.Opens) (_ : A₂.Saturated L) (_ : (L : Set V).Nonempty)
    (_ : Set.range (L.ι ≫ q ≫ p) ⊆ (O : Set Z₀))
    (Y : Scheme.{0}) (ρ : Y ⟶ Sp F) (_ : Smooth ρ) (_ : IsIntegral Y)
    (_ : GeometricallyIrreducible ρ) (e : ProjectiveEmbedding ρ) (_ : 0 < topologicalKrullDim Y)
    (_ : HyperplaneSection e) (g : L.toScheme ⟶ Y) (_ : IsDominant g),
    g ≫ ρ = (L.ι ≫ q ≫ p) ≫ z ∧ A₂.Invariant L g

section Search
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)} {D : Atlas (placeOpen K s).toScheme}
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k) {Z : Scheme.{0}} {ι : Z ⟶ Sp (qbar ⊗[ℤ] U)}
  {α : Z₀ ⟶ D.U}

/-- The search uses only the invariant part of the atlas data. Base change
constructs the entire tower over `qbar` and preserves the selected map. -/
theorem certificate_of_atlas [NumberField F] (hKF : K ≤ F)
    [AlgebraicGeometry.IsNoetherian Z₀] {f : Z ⟶ Z₀}
    (sq : IsPullback f (ι ≫ scalarProjection U) z
      (Sp.map (IntermediateField.inclusion (nf_le_qbar F)).toRingHom))
    (hα : f ≫ α = ι ≫ chartProjection T) {A₀ : AtlasAction D α z}
    (h : AtlasCertificate A₀) : Certificate T ι := by
  obtain ⟨N,p,m,hm,c,hc,A₁,_,O,_,hd,hi,V,q,hq,he,hs,A₂,_,L,hL,_,hr,
    Y,ρ,hsm,hY,hgi,e,hdim,hsec,g,hg,hbase,hInv⟩ := h
  obtain ⟨u,hu,_,hgu⟩ := A₂.invariant_lift L hL g hInv
  exact certificate_of_field T hKF z α f sq hα p hm c O hd q L.ι hr ρ e hdim
    hsec.hasSection g hbase (L.ι ≫ q ≫ p ≫ α) (by simp only [Category.assoc]) u hu hgu

end Search
#print axioms HyperplaneSection.hasSection
#print axioms certificate_of_atlas
end
end Positive.Whole
