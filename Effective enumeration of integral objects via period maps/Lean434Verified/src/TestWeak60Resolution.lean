import TestWeak60Chow
import TestWeak60Birational

/-! Projective strict SNC domination of a proper birational smooth source.
The target, not the given source, is required to be affine of finite type. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
namespace Q478.Weak60
variable {X Y : Scheme.{0}}

open private Q478.TheoremSeven.Seven54.common_open from TestSeven54Chow

theorem dominate [IsAffine X] (f : X ⟶ Sp ℂ) [LocallyOfFiniteType f]
    (p : Y ⟶ X) [IsProper p] (h : Scheme.BirationalOver p (𝟙 X)) (hs : Smooth (p ≫ f)) :
    ∃ (U : Scheme.{0}) (i : U ⟶ X), IsOpenImmersion i ∧ DenseRange i ∧
      ∃ (M : Resolution.Model (i ≫ f)) (a : M.Y ⟶ Y), M.Resolves i f (a ≫ p) := by
  have : IsQuasiProjective f := IsQuasiProjective.of_affine _
  have : CompactSpace Y := (quasiCompact_iff_compactSpace p).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian Y :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f) }
  obtain ⟨_,W,_,_,hd⟩ := iso_window p h
  obtain ⟨Z,z,V,g,hv,sq,hq⟩ := chow p
  let T := V ⊓ (p ⁻¹ᵁ W)
  have hV : T ≤ V := inf_le_left
  have hW : T ≤ p ⁻¹ᵁ W := inf_le_right
  obtain ⟨hop, hcomm, hpre⟩ := Q478.TheoremSeven.Seven54.common_open p W z V g sq T hV hW
  have hdT : DenseRange T.ι := by
    rw [DenseRange, T.range_ι]
    exact hv.inter_of_isOpen_left hd V.isOpen
  let i := T.ι ≫ p
  let q := z ≫ p
  let j := Y.homOfLE hV ≫ g
  have hdi : DenseRange i := p.denseRange.comp hdT p.continuous
  have hj : IsOpenImmersion g := MorphismProperty.of_isPullback sq.flip inferInstance
  have hj' : IsOpenImmersion j := by unfold j; infer_instance
  have := IsProjective.isQuasiProjective q
  have comm : j ≫ q = i := by
    unfold q i j
    rw [← Category.assoc, hcomm]
  have hu : Smooth (i ≫ f) := by
    unfold i
    rw [Category.assoc]
    infer_instance
  obtain ⟨_,_,M,c,_,_,hr⟩ := resolve_reduced_closure j (q ≫ f)
    (u := i ≫ f) (by rw [← Category.assoc, comm]) hu
  let b := c ≫ j.imageι
  have hb : IsProjective b := hr.projective
  have res : M.Resolves i f (b ≫ q) := by
    refine M.resolves_of ((Category.assoc b q f).trans hr.over)
      ((Category.assoc M.j b q).symm.trans ((congrArg (· ≫ q) hr.comm).trans comm)) ?_
    rw [← hr.preimage]
    exact fun _ hy => hpre hy
  refine ⟨_,i,hop,hdi,M,b ≫ z,?_⟩
  simpa only [q, Category.assoc] using res

#check @dominate
#print axioms dominate
end Q478.Weak60
end
