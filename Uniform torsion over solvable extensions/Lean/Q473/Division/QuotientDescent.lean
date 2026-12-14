import Q473.Division.GeometricQuotientLift

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {K : Type} [Field K] {A B D : AbelianVariety K}

private theorem geometric_kernel_pair_eq (f : GroundMap A B) (g : GroundMap A D)
    [Smooth (isogenyMap f).left] (h : f.pts.ker ≤ g.pts.ker) :
    pullback.fst (isogenyMap f).left (isogenyMap f).left ≫ (isogenyMap g).left =
      pullback.snd (isogenyMap f).left (isogenyMap f).left ≫ (isogenyMap g).left := by
  let a := isogenyMap f
  let T := Over.mk (pullback.fst a.left a.left ≫ A.obj.hom)
  let p : T ⟶ A.obj := Over.homMk (pullback.fst a.left a.left) rfl
  let q : T ⟶ A.obj := Over.homMk (pullback.snd a.left a.left) (by
    change pullback.snd a.left a.left ≫ A.obj.hom = pullback.fst a.left a.left ≫ A.obj.hom
    simpa only [Category.assoc, a.w] using
      congrArg (fun v => v ≫ B.obj.hom) (pullback.condition (f := a.left) (g := a.left)).symm)
  have eq : p ≫ a = q ≫ a := by
    ext1
    exact pullback.condition
  let : Smooth A.obj.hom := A.smooth
  let : Smooth a.left := inferInstanceAs (Smooth (isogenyMap f).left)
  let : Smooth T.hom := by
    change Smooth (pullback.fst a.left a.left ≫ A.obj.hom)
    infer_instance
  let x₁ : A.sections T := p
  let x₂ : A.sections T := q
  have ef : f.app T x₁ = f.app T x₂ :=
    (isogenyMap_app f T x₁).trans (eq.trans (isogenyMap_app f T x₂).symm)
  have e : g.app T x₁ = g.app T x₂ := by
    apply geometric_test
    intro x
    rw [← g.natural, ← g.natural]
    apply sub_eq_zero.mp
    rw [← map_sub]
    refine h ?_
    change f.app (geometricSpec K) (A.restrict x x₁ - A.restrict x x₂) = 0
    rw [map_sub, f.natural, f.natural, ef, sub_self]
  rw [isogenyMap_app, isogenyMap_app] at e
  exact congrArg (fun z : T ⟶ D.obj => z.left) e

theorem factor_quotient (f : GroundMap A B) (g : GroundMap A D)
    [Smooth (isogenyMap f).left] [Surjective (isogenyMap f).left] (h : f.pts.ker ≤ g.pts.ker) :
    ∃ u : GroundMap B D, ∀ x, u.pts (f.pts x) = g.pts x := by
  obtain ⟨v,hv⟩ := IsRegularEpi.exists_of_isKernelPair (isogenyMap f).left
    (IsPullback.of_hasPullback _ _) (isogenyMap g).left (geometric_kernel_pair_eq f g h)
  have hw : v ≫ D.obj.hom = B.obj.hom := by
    apply (cancel_epi (isogenyMap f).left).mp
    rw [← Category.assoc, hv, (isogenyMap g).w, (isogenyMap f).w]
  let u : B.obj ⟶ D.obj := Over.homMk v hw
  have he : isogenyMap f ≫ u = isogenyMap g := by ext1; exact hv
  have lift (x : A.Points) : quotientSection u (geometricSpec K) (f.pts x) = g.pts x := by
    change quotientSection u (geometricSpec K) (f.app _ x) = g.app _ x
    rw [isogenyMap_app, isogenyMap_app]
    exact (Category.assoc (show geometricSpec K ⟶ A.obj from x) (isogenyMap f) u).trans
      (congrArg (fun b => (show geometricSpec K ⟶ A.obj from x) ≫ b) he)
  have hadd (x y : B.Points) : quotientSection u (geometricSpec K) (x+y) =
      quotientSection u (geometricSpec K) x + quotientSection u (geometricSpec K) y := by
    obtain ⟨a,rfl⟩ := surjective_geometric f x
    obtain ⟨b,rfl⟩ := surjective_geometric f y
    rw [← map_add, lift, lift, lift, map_add]
  exact ⟨{
    app T := AddMonoidHom.mk' (quotientSection u T) (quotientSection_add u hadd T)
    natural v x := (quotientSection_natural u v x).symm }, lift⟩

end Q473.Division
