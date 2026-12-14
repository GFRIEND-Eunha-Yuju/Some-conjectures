import Q473.Division.IsogenyClosedPoints
import Q473.DepthBridge.GroundRepresented
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! Effective descent of a homomorphism along a surjective smooth map.
The two pullbacks can be compared on closed points because the
self-fibre product is smooth over the algebraically closed base. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {k : Type} [Field k] [IsAlgClosed k] {B C D : AbelianVariety k}

private theorem closed_point_comparison {T : Over (Spec (.of k))} [Smooth T.hom]
    (a b : T ⟶ D.obj) (h : ∀ x : CMBasePoint k ⟶ T, x ≫ a = x ≫ b) :
    a.left = b.left := by
  let : IsProper D.obj.hom := D.proper
  let : AlgebraicGeometry.IsReduced T.left := Q473.CountBridge.reduced_smooth_over_field T.hom
  have : LocallyOfFiniteType (a.left ≫ D.obj.hom) := by rw [a.w]; infer_instance
  refine AlgebraicGeometry.ext_of_apply_eq (f := a.left) (g := b.left) D.obj.hom
    Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ (a.w.trans b.w.symm)
  intro z _ hz
  let p := pointOfClosedPoint T.hom z hz
  let x : CMBasePoint k ⟶ T := Over.homMk p (pointOfClosedPoint_comp T.hom z hz)
  have hp : p ≫ a.left = p ≫ b.left :=
    congrArg (fun t : CMBasePoint k ⟶ D.obj => t.left) (h x)
  have hpz : p (IsLocalRing.closedPoint k) = z := pointOfClosedPoint_apply T.hom z hz _
  have e := congrArg (fun u : Spec (.of k) ⟶ D.obj.left =>
    u (IsLocalRing.closedPoint k)) hp
  exact (congrArg a.left hpz.symm).trans (e.trans (congrArg b.left hpz))

private theorem kernel_pair_eq (f : GroundMap B C) (g : GroundMap B D)
    [Smooth (isogenyMap f).left]
    (h : ∀ x y, f.app (CMBasePoint k) x = f.app (CMBasePoint k) y →
      g.app (CMBasePoint k) x = g.app (CMBasePoint k) y) :
    pullback.fst (isogenyMap f).left (isogenyMap f).left ≫ (isogenyMap g).left =
      pullback.snd (isogenyMap f).left (isogenyMap f).left ≫ (isogenyMap g).left := by
  let a := isogenyMap f
  let T := Over.mk (pullback.fst a.left a.left ≫ B.obj.hom)
  let p : T ⟶ B.obj := Over.homMk (pullback.fst a.left a.left) rfl
  let q : T ⟶ B.obj := Over.homMk (pullback.snd a.left a.left) (by
    change pullback.snd a.left a.left ≫ B.obj.hom = pullback.fst a.left a.left ≫ B.obj.hom
    exact (by simpa only [Category.assoc, a.w] using
      congrArg (fun v => v ≫ C.obj.hom) (pullback.condition (f := a.left) (g := a.left)).symm))
  have eq : p ≫ a = q ≫ a := by
    ext1
    exact pullback.condition
  let : Smooth B.obj.hom := B.smooth
  let : Smooth a.left := inferInstanceAs (Smooth (isogenyMap f).left)
  let : Smooth T.hom := by
    change Smooth (pullback.fst a.left a.left ≫ B.obj.hom)
    infer_instance
  refine closed_point_comparison (D := D) (p ≫ isogenyMap g) (q ≫ isogenyMap g) ?_
  intro x
  have hxy : f.app (CMBasePoint k) (x ≫ p) = f.app (CMBasePoint k) (x ≫ q) := by
    exact (isogenyMap_app f _ (x ≫ p)).trans ((Category.assoc x p a).trans
      ((congrArg (fun r => x ≫ r) eq).trans ((Category.assoc x q a).symm.trans
        (isogenyMap_app f _ (x ≫ q)).symm)))
  have e := h _ _ hxy
  exact (Category.assoc x p (isogenyMap g)).symm.trans
    ((isogenyMap_app g _ (x ≫ p)).symm.trans (e.trans
      ((isogenyMap_app g _ (x ≫ q)).trans (Category.assoc x q (isogenyMap g)))))

theorem descend_isogeny (f : GroundMap B C) (g : GroundMap B D)
    [Smooth (isogenyMap f).left] [Surjective (isogenyMap f).left]
    (hs : Function.Surjective (f.app (CMBasePoint k)))
    (r : C.sections (CMBasePoint k) →+ D.sections (CMBasePoint k))
    (h : ∀ x, r (f.app (CMBasePoint k) x) = g.app (CMBasePoint k) x) :
    ∃ u : GroundMap C D, u.comp f = g := by
  have eq := kernel_pair_eq f g (fun x y e =>
    (h x).symm.trans ((congrArg r e).trans (h y)))
  obtain ⟨v,hv⟩ := IsRegularEpi.exists_of_isKernelPair
    (isogenyMap f).left (IsPullback.of_hasPullback _ _) (isogenyMap g).left eq
  have hrep : RepresentedHom C D (𝟙 _) r := by
    refine ⟨v, ?_, ?_⟩
    · rw [Category.comp_id]
      apply (cancel_epi (isogenyMap f).left).mp
      rw [← Category.assoc, hv, (isogenyMap g).w, (isogenyMap f).w]
    · intro z
      obtain ⟨x,rfl⟩ := hs z
      rw [h, isogenyMap_app, isogenyMap_app]
      change (show CMBasePoint k ⟶ B.obj from x).left ≫ (isogenyMap g).left =
        ((show CMBasePoint k ⟶ B.obj from x).left ≫ (isogenyMap f).left) ≫ v
      rw [Category.assoc, hv]
  obtain ⟨u,hu⟩ := exists_groundMap r hrep
  refine ⟨u, groundMap_ext _ _ ?_⟩
  apply AddMonoidHom.ext
  intro x
  change u.app (CMBasePoint k) (f.app (CMBasePoint k) x) = _
  rw [hu, h]

end Q473.Division
