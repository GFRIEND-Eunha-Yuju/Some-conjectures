import TestComponent51Pull
import TestNormal51Window

/-! # A plain morphism over the node suffices for transfer

It need not be an isomorphism of the two models, and no arrow-map equations
are inputs. Over the smooth locus the target is an isomorphism; density and
separatedness force the action on the whole reduced arrow scheme. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Normal51.Direct
open Strict46
variable {S X Y M : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {A : AtlasAction D a π} {O : X.Opens} {p : Y ⟶ X} {j : O.toScheme ⟶ Y}
  (F : Direct A O p j) {r : M ⟶ X} {B : AtlasAction D (r ≫ a) (r ≫ π)}

/-- Dominance follows from the two cartesian opens. -/
theorem map_dominant [IsIso (r ∣_ O)] {f : M ⟶ F.N} (comm : f ≫ F.q = r) : IsDominant f := by
  have eq : sectionOver r O ≫ f = F.t := by
    apply unique_over_open F.cart (i := 𝟙 _)
    · rw [Category.assoc,comm]; exact (sectionOver_cartesian r O).w
    · exact F.cart.w
  constructor
  apply F.dense.denseRange.mono
  rintro _ ⟨x,rfl⟩
  exact ⟨sectionOver r O x,congrArg (fun g : O.toScheme ⟶ F.N => g x) eq⟩

theorem map_equivariant [AlgebraicGeometry.IsReduced M] (hb : B.Equivariant A r)
    (hd : Dense ((r ⁻¹ᵁ O : M.Opens) : Set M)) {f : M ⟶ F.N} (comm : f ≫ F.q = r) :
    B.Equivariant F.H f := by
  have ha : f ≫ F.q ≫ a = r ≫ a := by rw [← Category.assoc,comm]
  let v := pullback.snd D.t (r ≫ a)
  let u := actionPullbackMap D.t (F.q ≫ a) f ha
  let L := (B.act ≫ r) ⁻¹ᵁ O
  have eq : L = v ⁻¹ᵁ (r ⁻¹ᵁ O) := F.stable.preimage_eq (hb B.universal_carries)
  have : IsDominant L.ι := by
    constructor
    rw [DenseRange,L.range_ι,eq]
    exact hd.preimage v.isOpenMap
  have h : (u ≫ F.H.act) ≫ F.q = B.act ≫ r := by
    have k := F.down (F.H.on_arrows u)
    dsimp only [u] at k
    rw [actionPullbackMap_fst,actionPullbackMap_snd,Category.assoc _ f,comm] at k
    exact A.unique k (hb B.universal_carries)
  have h' : (B.act ≫ f) ≫ F.q = B.act ≫ r := by rw [Category.assoc,comm]
  have := Smooth.isReduced v
  have := F.proj
  have := IsProjective.isProper F.q
  intro P g x y hxy
  refine B.projects ha ?_ hxy
  apply ext_of_isDominant_of_isSeparated F.q (h.trans h'.symm) L.ι
  apply unique_over_open F.cart (i := (B.act ≫ r) ∣_ O)
  · rw [Category.assoc,h]; exact (isPullback_morphismRestrict (B.act ≫ r) O).w.symm
  · rw [Category.assoc,h']; exact (isPullback_morphismRestrict (B.act ≫ r) O).w.symm

theorem refine_window [AlgebraicGeometry.IsReduced M] [IsIso (r ∣_ O)]
    (hb : B.Equivariant A r) (hd : Dense ((r ⁻¹ᵁ O : M.Opens) : Set M))
    {f : M ⟶ F.N} (comm : f ≫ F.q = r) (hw : ComplexWindow F.H (F.q ⁻¹ᵁ O)) :
    ComplexWindow B (r ⁻¹ᵁ O) := by
  have := F.map_dominant comm
  have h := Component51.pull_window (F.map_equivariant hb hd comm)
    (by rw [← Category.assoc,comm]) hw
  rwa [← Scheme.Hom.comp_preimage,comm] at h

#print axioms map_dominant
#print axioms map_equivariant
#print axioms refine_window
end Positive.TheoremSix.Isolated.Normal51.Direct
end
