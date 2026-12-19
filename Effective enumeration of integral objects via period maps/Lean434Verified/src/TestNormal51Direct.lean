import TestNormal51Node
import TestEtale50Resolution

/-! # Direct comparison on reduced closed nodes of a normal surface

The action is the action of the original atlas, not the unit action on a
chosen component. The comparison maps to the specified resolution itself.
No resolution, punctured neighbourhood or cover is chosen by an arithmetic
caller of `node_direct`. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal51
open Strict46 Strict49
variable {S X Y : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}

/-- The old model need not carry any action. Both projections are projective
surjections. The isomorphism open has its actual inverse in both models. -/
structure Direct (A : AtlasAction D a π) (O : X.Opens) (p : Y ⟶ X) (j : O.toScheme ⟶ Y) where
  N : Scheme.{0}
  q : N ⟶ X
  m : N ⟶ Y
  t : O.toScheme ⟶ N
  normal : nnNormal N
  red : AlgebraicGeometry.IsReduced N
  proj : IsProjective q
  onto : Surjective q
  oldProj : IsProjective m
  oldOnto : Surjective m
  comm : m ≫ p = q
  old : t ≫ m = j
  cart : IsPullback t (𝟙 _) q O.ι
  dense : IsDominant t
  llp : IntegralLLP t
  iso : IsIso (q ∣_ O)
  stable : A.Saturated O
  H : AtlasAction D (q ≫ a) (q ≫ π)
  down : H.Equivariant A q
  up : (A.restrict stable).Equivariant H t
  joint : ∃ (M : Resolution.Model (O.ι ≫ π)) (u : M.Y ⟶ N),
    Common O.ι π p q j t M (u ≫ m) u ∧ IntegralLLP u

private theorem reassoc {Z T : Scheme.{0}} (n : Z ⟶ T) (k : T ⟶ X)
    {A : AtlasAction D a π} {O : X.Opens} {t : O.toScheme ⟶ Z} (hO : A.Saturated O)
    (H : AtlasAction D (n ≫ k ≫ a) (n ≫ k ≫ π)) (hd : H.Equivariant A (n ≫ k))
    (hu : (A.restrict hO).Equivariant H t) :
    ∃ B : AtlasAction D ((n ≫ k) ≫ a) ((n ≫ k) ≫ π), B.Equivariant A (n ≫ k) ∧
      (A.restrict hO).Equivariant B t := by
  rw [Category.assoc n k a,Category.assoc n k π]
  exact ⟨H,hd,hu⟩

variable [GroupoidLaws D] [QuasiCompact D.t] [IsSFT π] [IsAffine X] [AlgebraicGeometry.IsReduced X]

/-- Full smooth open, even for a node that is neither normal nor pure dimensional. -/
theorem direct_of_resolution (A : AtlasAction D a π) (e : π ≫ b = a ≫ D.p)
    (dim : topologicalKrullDim ↥((π.smoothLocus : Set X)ᶜ) ≤ 0)
    {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ X}
    (hp : P.Resolves π.smoothLocus.ι π p) : Nonempty (Direct A π.smoothLocus p P.j) := by
  let O := π.smoothLocus
  have := hp.projective
  have ip : IsIso (p ∣_ O) := by
    have k := (isIso_iff_range_subset_isoLocus hp.isPullback).mp (by infer_instance)
    rw [O.range_ι] at k
    exact isIso_restrict_iff.mpr k
  obtain ⟨K,_,_,proj,iso,_,dense,sur,⟨G,hG⟩,r,hr,_,pr,im,_⟩ :=
    IsolatedCentre.compare_isolated A b e.symm dim p
  have sr : Surjective r := by
    constructor
    intro y
    change y ∈ range r
    rw [im,← O.range_ι,hp.preimage]
    exact P.dense y
  have := IsProjective.isProper K.π
  have hs : Smooth (O.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have hO := IsolatedCentre.smooth_open A
  obtain ⟨F⟩ := Etale50.common hO hG hs dense
  obtain ⟨T⟩ := F.resolution hs
  have hj : sectionOver p O = P.j := by
    apply unique_over_open hp.isPullback (i := 𝟙 _)
    · exact (sectionOver_cartesian p O).w
    · rw [Category.id_comp,hp.comm]
  have hq : IsIso ((F.n ≫ K.π) ∣_ O) := by
    have k := (isIso_iff_range_subset_isoLocus F.cart).mp (by infer_instance)
    rw [O.range_ι] at k
    exact isIso_restrict_iff.mpr k
  obtain ⟨H,hH,hu⟩ := reassoc F.n K.π hO F.H (by
    intro W s x y z
    rw [← Category.assoc,← Category.assoc]
    exact hG (F.down z)) F.up
  have := F.surj
  have := T.proj
  have hc := T.joint hr
  rw [hj] at hc
  exact ⟨⟨F.N,F.n ≫ K.π,F.n ≫ r,F.t,F.normal,F.red,IsProjective.comp ..,by infer_instance,
    IsProjective.comp ..,by infer_instance,by rw [Category.assoc,hr],(F.old_square hr).trans hj,
    F.cart,F.dom,F.llp,hq,hO,H,hH,hu,T.M,T.u,hc,T.llp⟩⟩

omit [GroupoidLaws D] [QuasiCompact D.t] [IsAffine X] in
theorem node_locus [IsSFT (pullback.fst b D.p)] (e : π ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift π a e)] (hn : nnNormal (pullback b D.p))
    (hd : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 2) :
    ((π.smoothLocus : Set X)ᶜ).Finite ∧ topologicalKrullDim ↥((π.smoothLocus : Set X)ᶜ) ≤ 0 := by
  have h := node_isolated (pullback.fst b D.p) (pullback.lift π a e) hn hd
  have same {u v : X ⟶ Sp ℂ} [LocallyOfFinitePresentation u] [LocallyOfFinitePresentation v]
      (w : u = v) : u.smoothLocus = v.smoothLocus := by subst v; rfl
  rwa [same (pullback.lift_fst π a e)] at h

/-- The given node and its actual action. No `CurveTests` or smoothness of
its normalization, or of the new comparison scheme, is required. -/
theorem node_direct [IsSFT (pullback.fst b D.p)] (A : AtlasAction D a π) (e : π ≫ b = a ≫ D.p)
    [IsClosedImmersion (pullback.lift π a e)] (hn : nnNormal (pullback b D.p))
    (hd : topologicalKrullDim (pullback b D.p : Scheme.{0}) ≤ 2) :
    ((π.smoothLocus : Set X)ᶜ).Finite ∧
    (∃ (P : Resolution.Model (π.smoothLocus.ι ≫ π)) (p : P.Y ⟶ X),
      P.Resolves π.smoothLocus.ι π p ∧ Surjective p) ∧
    ∀ {P : Resolution.Model (π.smoothLocus.ι ≫ π)} {p : P.Y ⟶ X},
      P.Resolves π.smoothLocus.ι π p → Nonempty (Direct A π.smoothLocus p P.j) := by
  have dim := node_locus e hn hd
  have : IsQuasiProjective π := IsQuasiProjective.of_affine _
  have hs : Smooth (π.smoothLocus.ι ≫ π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property
  have dj : DenseRange π.smoothLocus.ι := by
    rw [DenseRange,π.smoothLocus.range_ι]; exact π.dense_smoothLocus_of_perfectField
  exact ⟨dim.1,resolve_open _ _ hs dj,fun hp ↦ direct_of_resolution A e dim.2 hp⟩
end Positive.TheoremSix.Isolated.Normal51
