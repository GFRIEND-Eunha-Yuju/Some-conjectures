import TestOrbit49Refine
import TestHartogs49Reduced

/-! # Equivariant domination of an arbitrary projective modification

The modification is not required to be equipped with a linearisation or to
come from a specified ideal. The new source is not asserted to be smooth.
-/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.Whole.Prod49 Positive.TheoremSix Q478.Res.Glue
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced X] {O W : X.Opens}

variable {k : Type} [Field k] [IsAlgClosed k] {S : Scheme.{0}}
  {B : Atlas S} [GroupoidLaws B] [QuasiCompact B.t]
  {a : X ⟶ B.U} {π : X ⟶ Sp k} [LocallyOfFiniteType π] [IsSeparated π]
  (A : AtlasAction B a π) (b : Sp k ⟶ S) (e : a ≫ B.p = π ≫ b)
  (ho : A.Saturated O) (hd : Dense (O : Set X)) (he : (O : Set X)ᶜ.Finite)
  (hc : ∀ x ∉ O, IsClosed {x})

include b e ho hd he hc in
/-- The projective comparison is canonical over the base, including for
reducible reduced affine bases. No chart, denominators, or ideals are inputs. -/
theorem dominate_projective_of_closed [IsAffine X] (p : Y ⟶ X) [IsProjective p] [IsIso (p ∣_ O)] :
    ∃ K : X.IdealSheafData, (∀ x ∈ O, x ∉ K.support) ∧ A.StableCentre K ∧ IsProjective K.π ∧
      IsIso (K.π ∣_ O) ∧ (∃! r : K.blowup ⟶ Y, r ≫ p = K.π) ∧
      ∃ D : AtlasAction B (K.π ≫ a) (K.π ≫ π), D.Equivariant A K.π := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨σ,_,j,hj⟩ := IsProjective.embedding (f := p)
  let u := sectionOver p O
  have hu : u ≫ p = O.ι := (sectionOver_cartesian p O).w.trans (Category.id_comp _)
  obtain ⟨W,h,hw,s,hs,I,hI,hcoords⟩ := Hartogs49Reduced.exists_coords O hd (u ≫ j)
  obtain ⟨hdI,hi,g,hg⟩ := graph_ideal p j u hu h hw s hs I hI hcoords
  obtain ⟨C,hC,hCI⟩ := Dense49.exists_cartier_le I hdI
  exact refine_graph A b e ho hd he hc p I C hC hCI hi g hg

#check dominate_projective_of_closed
#print axioms dominate_projective_of_closed
end
end Positive.Whole.IsolatedCentre
