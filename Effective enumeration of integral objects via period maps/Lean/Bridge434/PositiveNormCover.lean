import PositiveNormPatch
import PositivePeriodStep

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive
noncomputable section
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 3500
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}

def CoverOnNormal (W N : SchFT ℂ) (p : N ⟶ W) (a : W.X ⟶ D.U)
    (U : W.X.Opens) : Prop :=
  ∃ (X V Y : SchFT ℂ) (j : X ⟶ V) (q : V ⟶ N) (g : X ⟶ Y)
    (_ : Smooth Y.π) (_ : IsIntegral Y.X) (_ : IsDominant g.hom),
    IsOpenImmersion j.hom ∧ IsFinite q.hom ∧ Etale q.hom ∧
    Set.range (j ≫ q ≫ p).hom ⊆ Set.range U.ι ∧
    IsProjective Y.π ∧ 0 < topologicalKrullDim Y.X ∧ Big (canonical Y.π) ∧
    HasAction D ((j ≫ q ≫ p).hom ≫ a) g.hom

def normScheme (W : SchFT ℂ) (U : W.X.Opens) [QuasiCompact U.ι]
    [IsFinite U.ι.fromNormalization] : SchFT ℂ :=
  by
    have : IsSFT (U.ι.fromNormalization ≫ W.π) := by constructor <;> infer_instance
    exact ⟨U.ι.normalization, U.ι.fromNormalization ≫ W.π⟩

def normMap (W : SchFT ℂ) (U : W.X.Opens) [QuasiCompact U.ι]
    [IsFinite U.ι.fromNormalization] : normScheme W U ⟶ W :=
  ⟨U.ι.fromNormalization,rfl⟩

theorem complex_of_norm (Z : SchFT qbar) (a : Z.X ⟶ D.U)
    (U : (Z.baseChange (Sp.map (algebraMap qbar ℂ))).X.Opens)
    [QuasiCompact U.ι] [IsFinite U.ι.fromNormalization]
    (hc : CoverOnNormal (D := D) _ _ (normMap _ U)
      ((Z.cart (Sp.map (algebraMap qbar ℂ))).hom ≫ a) U) :
    ComplexNode (D := D) Z a := by
  obtain ⟨X,V,Y,j,q,g,hs,hi,hg,hj,hq,he,hr,hp,hd,hb,ha⟩ := hc
  have ht : Etale (j.hom ≫ q.hom) := by infer_instance
  obtain ⟨h₁,h₂⟩ := norm_patch U.ι (j.hom ≫ q.hom)
    (by rw [Category.assoc]; exact hr)
  rw [Category.assoc] at h₁ h₂
  exact ⟨X,V,_,Y,j,q,normMap _ U,g,hs,hi,hg,
    ⟨hj,hq,he,‹IsFinite U.ι.fromNormalization›,h₁,h₂,hs,hp⟩,hd,hb,ha⟩

#print axioms complex_of_norm
end
end Positive

