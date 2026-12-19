import TestComponent53Finite

/-! # Finite transformation groups on an arbitrary-dimensional arithmetic node

The group is used only locally over the bad locus. No action on any smooth
model, no chosen principalization and no rationality of arrows are inputs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.Whole Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre Q478.Cover OAI.NumberTheory.Vojta.Geometry
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split53
open AtlasAction AtlasAction.ArithmeticStage
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S}
    {a : Z ⟶ D.U} {z : Z ⟶ Sp K} [LocallyOfFiniteType z] {A : AtlasAction D a z}

theorem finiteBranches_of_group {G : Type} [Group G] [Finite G] (f : G → (Z ⟶ Z))
    (one : f 1 = 𝟙 Z) (mul : ∀ g h, f (g * h) = f g ≫ f h)
    (base : ∀ g, f g ≫ z = z)
    (localMatch : ∀ r : (pullback D.t a : Scheme.{0}), pullback.snd D.t a r ∉ z.smoothLocus →
      ∃ V : (pullback D.t a : Scheme.{0}).Opens, r ∈ V ∧ ∃ g : G,
        V.ι ≫ A.act = V.ι ≫ pullback.snd D.t a ≫ f g) : FiniteBranches A := by
  refine ⟨G,Fintype.ofFinite _,f,⟨1,one⟩,fun g ↦ ?_,base,fun r hr ↦ ?_⟩
  · exact ⟨f g⁻¹,by rw [← mul,mul_inv_cancel,one],by rw [← mul,inv_mul_cancel,one]⟩
  · obtain ⟨V,hV,g,e⟩ := localMatch r hr
    refine ⟨V,hV,Equiv.mulLeft g,fun i ↦ ?_⟩
    change V.ι ≫ A.act ≫ f i = V.ι ≫ pullback.snd D.t a ≫ f (g * i)
    rw [← Category.assoc,e,Category.assoc,Category.assoc,mul]

variable [GroupoidLaws D] [AlgebraicGeometry.IsReduced Z] [IsAffine Z]

theorem FiniteBranches.no_product (h : FiniteBranches A) : ¬ ProductObstruction A := by
  rintro ⟨⟨I,c,sm⟩,bad⟩
  obtain ⟨H,ch,ok⟩ := (comparison_iff_product A c I.isBlowup_π).mp (h.dominates c)
  obtain ⟨x,hx,out,fail⟩ := bad I H c sm ch
  obtain ⟨t,ht⟩ := ok x hx out
  exact fail t ht

/-- The comparison is constructed before passing to any complex embedding. -/
theorem FiniteBranches.comparison (h : FiniteBranches A) :
    ∃ (M : Scheme.{0}) (r : M ⟶ Z) (L : ArithmeticStage A) (m : L.X ⟶ M),
      IsProjective r ∧ Surjective r ∧ IsIso (r ∣_ z.smoothLocus) ∧
      Dense ((r ⁻¹ᵁ z.smoothLocus : M.Opens) : Set M) ∧ Smooth (r ≫ z) ∧
      nnNormal L.X ∧ m ≫ r = L.p :=
  (comparison_iff_no_obstruction A).mpr h.no_product

#print axioms finiteBranches_of_group
#print axioms FiniteBranches.comparison
end Positive.Whole.Split53
end
