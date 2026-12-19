import TestEtale50Arrows

/-! # Resolved arrows without an assumed lift to the cover or the modification

The two projections of the smooth arrow model are maps to the very same
resolution.  Their being related upstairs follows from separatedness and
the dense comparison open, not from a functorial resolution hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49

variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {X P W Z : Scheme.{0}}
  {a : X ⟶ B.U} {π : X ⟶ Sp ℂ} {O : B.U.Opens} {j : O.toScheme ⟶ X}

/-- The endpoint equations suffice on a reduced comparison whose source
lies in `O` on a dominant test.  This does not require separatedness of
`B.U` over the ground field or a dense open on every arbitrary test. -/
theorem related (H : AtlasAction B a π) [IsSeparated a] (sq : IsPullback j (𝟙 _) a O.ι)
    [AlgebraicGeometry.IsReduced P] {r : P ⟶ B.R} {x y : P ⟶ X}
    (ht : x ≫ a = r ≫ B.t) (hs : y ≫ a = r ≫ B.s)
    (i : W ⟶ P) [IsDominant i] {o : W ⟶ O.toScheme} (ho : i ≫ r ≫ B.s = o ≫ O.ι) :
    Carries H.act r x y := by
  let z := pullback.lift r x ht.symm ≫ H.act
  have hz : z ≫ a = r ≫ B.s := by rw [Category.assoc,H.source,pullback.lift_fst_assoc]
  refine ⟨ht.symm,ext_of_isDominant_of_isSeparated a (hz.trans hs.symm) i ?_⟩
  exact unique_over_open sq (i := o) (by rw [Category.assoc,hz,ho]) (by rw [Category.assoc,hs,ho])

variable {k : Z ⟶ B.U} {σ : Z ⟶ Sp ℂ} {G : AtlasAction B k σ}
  {hO : (trivialAction I).Saturated O} {F : Common (trivialAction I) G k O hO}

abbrev arrowOpen (B : Atlas (Sp ℂ)) (O : B.U.Opens) := B.s ⁻¹ᵁ O ⊓ B.t ⁻¹ᵁ O

/-- Scheme-valued compatibility after passing to a single smooth resolution
of the atlas arrows. Neither a groupoid structure nor an action on a smooth
resolution is postulated. -/
structure Endpoints (T : F.SmoothModel) where
  dense : DenseRange (arrowOpen B O).ι
  P : Resolution.Model ((arrowOpen B O).ι ≫ B.s ≫ I.obj.π)
  d : P.Y ⟶ B.R
  source : P.Y ⟶ T.M.Y
  target : P.Y ⟶ T.M.Y
  res : P.Resolves (arrowOpen B O).ι (B.s ≫ I.obj.π) d
  onto : Surjective d
  left : source ≫ T.u ≫ F.n ≫ k = d ≫ B.s
  right : target ≫ T.u ≫ F.n ≫ k = d ≫ B.t
  carries : Carries F.H.act d (target ≫ T.u) (source ≫ T.u)

theorem endpoints [IsAffine B.U] [IsProjective k] (T : F.SmoothModel)
    (dense : Dense (O : Set B.U)) : Nonempty (Endpoints T) := by
  have hd : DenseRange O.ι := by rw [DenseRange,O.range_ι]; exact dense
  have : IsAffineHom B.p := inferInstance
  have := isAffine_of_isAffineHom (pullback.fst B.p B.p)
  have : IsAffine B.R := isAffine_of_isAffineHom (pullback.lift B.s B.t B.over)
  have : IsSFT (B.s ≫ I.obj.π) := I.arrFT
  have : IsQuasiProjective (B.s ≫ I.obj.π) := IsQuasiProjective.of_affine _
  obtain ⟨den,P,d,u,v,res,sur,left,right⟩ := Positive.ResolutionArrows.resolved_endpoints
    T.base T.base hd hd B.s B.t
  refine ⟨⟨den,P,d,u,v,res,sur,left,right,?_⟩⟩
  have := Smooth.isReduced P.π
  have : IsDominant P.j := ⟨P.dense⟩
  have := F.finite
  have := IsProjective.isProper k
  let b := (arrowOpen B O).ι ≫ B.s
  have h : range b ⊆ range O.ι := by
    rw [O.range_ι]; rintro _ ⟨z,rfl⟩; exact z.property.1
  apply related F.H F.cart (by rw [Category.assoc]; exact right)
    (by rw [Category.assoc]; exact left) P.j (o := IsOpenImmersion.lift O.ι b h)
  rw [← Category.assoc,res.comm,IsOpenImmersion.lift_fac]

#print axioms related
#print axioms endpoints
end Positive.TheoremSix.Isolated.Etale50
