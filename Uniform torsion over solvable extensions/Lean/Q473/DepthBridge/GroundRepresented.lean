import Q473.DepthBridge.BinaryScheme
import Q473.CountBridge.SmoothReduced

/-! Represented additive maps on closed points and natural additive maps
on all schemes coincide over an algebraically closed field. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.DepthBridge
open Q473.Variety Q473.CountBridge

variable {L : Type} [Field L] [IsAlgClosed L] {X Y : AbelianVariety L}

/-- Compare sections only on smooth sources. The ultimate test scheme
in the functorial statement below may have nilpotents. -/
private theorem sections_ext_of_closed {T : Over (Spec (.of L))} [Smooth T.hom]
    (x y : Y.sections T)
    (h : ∀ t : CMBasePoint L ⟶ T, Y.restrict t x = Y.restrict t y) : x = y := by
  let f : T ⟶ Y.obj := x
  let g : T ⟶ Y.obj := y
  let : IsProper Y.obj.hom := Y.proper
  let : AlgebraicGeometry.IsReduced T.left := reduced_smooth_over_field T.hom
  have : LocallyOfFiniteType (f.left ≫ Y.obj.hom) := by rw [f.w]; infer_instance
  change f = g
  ext1
  refine AlgebraicGeometry.ext_of_apply_eq (f := f.left) (g := g.left) Y.obj.hom
    Set.univ isOpen_univ.isLocallyClosed dense_univ ?_ (f.w.trans g.w.symm)
  intro z _ hz
  let p := pointOfClosedPoint T.hom z hz
  let t : CMBasePoint L ⟶ T := Over.homMk p (pointOfClosedPoint_comp T.hom z hz)
  have hp : p ≫ f.left = p ≫ g.left :=
    congrArg (fun a : CMBasePoint L ⟶ Y.obj => a.left) (h t)
  have hpz : p (IsLocalRing.closedPoint L) = z :=
    pointOfClosedPoint_apply T.hom z hz _
  have e := congrArg (fun a : Spec (.of L) ⟶ Y.obj.left =>
    a (IsLocalRing.closedPoint L)) hp
  exact (congrArg f.left hpz.symm).trans (e.trans (congrArg g.left hpz))

omit [IsAlgClosed L] in
/-- The universal element determines the natural transformation. -/
private theorem ground_eval (f : GroundMap X Y) (T : Over (Spec (.of L)))
    (x : X.sections T) : f.app T x =
      Y.restrict (show T ⟶ X.obj from x) (f.app X.obj (𝟙 X.obj)) := by
  let v : T ⟶ X.obj := x
  have e := f.natural v (𝟙 X.obj)
  have hx : X.restrict v (𝟙 X.obj) = x := Category.comp_id v
  rw [hx] at e
  exact e

theorem groundMap_ext (f g : GroundMap X Y)
    (h : f.app (CMBasePoint L) = g.app (CMBasePoint L)) : f = g := by
  let : Smooth X.obj.hom := X.smooth
  have hid : f.app X.obj (𝟙 X.obj) = g.app X.obj (𝟙 X.obj) := by
    apply sections_ext_of_closed
    intro z
    exact (f.natural z (𝟙 X.obj)).symm.trans
      ((DFunLike.congr_fun h (X.restrict z (𝟙 X.obj))).trans (g.natural z (𝟙 X.obj)))
  have ha : f.app = g.app := by
    funext T
    apply AddMonoidHom.ext
    intro x
    exact (ground_eval f T x).trans
      ((congrArg (Y.restrict (show T ⟶ X.obj from x)) hid).trans (ground_eval g T x).symm)
  cases f with
  | mk a ha' =>
    cases g with
    | mk b hb' =>
      change a = b at ha
      subst b
      rfl

private def inducedSection (X Y : AbelianVariety L) (u : X.obj ⟶ Y.obj)
    (T : Over (Spec (.of L))) (x : X.sections T) : Y.sections T :=
  (show T ⟶ X.obj from x) ≫ u

omit [IsAlgClosed L] in
private theorem inducedSection_natural (u : X.obj ⟶ Y.obj)
    {S T : Over (Spec (.of L))} (v : S ⟶ T) (x : X.sections T) :
    Y.restrict v (inducedSection X Y u T x) =
      inducedSection X Y u S (X.restrict v x) :=
  (Category.assoc v (show T ⟶ X.obj from x) u).symm

/-- Additivity is an equality of maps from the product. Checking the two
universal projections suffices for arbitrary pairs on any test scheme. -/
private theorem inducedSection_add (u : X.obj ⟶ Y.obj)
    (a : X.sections (CMBasePoint L) →+ Y.sections (CMBasePoint L))
    (ha : ∀ x, inducedSection X Y u (CMBasePoint L) x = a x)
    (T : Over (Spec (.of L))) (x y : X.sections T) :
    inducedSection X Y u T (x + y) =
      inducedSection X Y u T x + inducedSection X Y u T y := by
  let : Smooth X.obj.hom := X.smooth
  let : Smooth (productObject X X).hom := by
    change Smooth (pullback.fst X.obj.hom X.obj.hom ≫ X.obj.hom)
    infer_instance
  let p : X.sections (productObject X X) := productFirst X X
  let q : X.sections (productObject X X) := productSecond X X
  have he : inducedSection X Y u (productObject X X) (p + q) =
      inducedSection X Y u (productObject X X) p + inducedSection X Y u (productObject X X) q := by
    apply sections_ext_of_closed
    intro z
    simp only [inducedSection_natural, map_add, ha]
  obtain ⟨v, hv⟩ := (productEquiv X X T).surjective (x, y)
  have hv₁ : X.restrict v p = x := congrArg Prod.fst hv
  have hv₂ : X.restrict v q = y := congrArg Prod.snd hv
  have h := congrArg (Y.restrict v) he
  simpa only [inducedSection_natural, map_add, hv₁, hv₂] using h

theorem exists_groundMap
    (a : X.sections (CMBasePoint L) →+ Y.sections (CMBasePoint L))
    (h : RepresentedHom X Y (𝟙 _) a) :
    ∃ f : GroundMap X Y, f.app (CMBasePoint L) = a := by
  obtain ⟨u, hu, hpoint⟩ := h
  let v : X.obj ⟶ Y.obj := Over.homMk u (hu.trans (Category.comp_id _))
  have ha (x) : inducedSection X Y v (CMBasePoint L) x = a x := by
    change ((show CMBasePoint L ⟶ X.obj from x) ≫ v) =
      (show CMBasePoint L ⟶ Y.obj from a x)
    ext1
    exact (hpoint x).symm
  let f : GroundMap X Y := {
    app := fun T => AddMonoidHom.mk' (inducedSection X Y v T) (inducedSection_add v a ha T)
    natural := fun t x => (inducedSection_natural (X := X) (Y := Y) v t x).symm }
  exact ⟨f, AddMonoidHom.ext ha⟩

/-- Evaluation at the base point identifies morphisms with their represented
homomorphisms of groups of rational points. -/
def groundMapRepresentedEquiv (X Y : AbelianVariety L) :
    GroundMap X Y ≃ {a : X.sections (CMBasePoint L) →+ Y.sections (CMBasePoint L) //
      RepresentedHom X Y (𝟙 _) a} := by
  have rep (f : GroundMap X Y) : RepresentedHom X Y (𝟙 _) (f.app (CMBasePoint L)) := by
    let v : X.obj ⟶ Y.obj := f.app X.obj (𝟙 X.obj)
    refine ⟨v.left, v.w.trans (Category.comp_id _).symm, ?_⟩
    intro x
    exact congrArg (fun t : CMBasePoint L ⟶ Y.obj => t.left) (ground_eval f _ x)
  refine Equiv.ofBijective (fun f => ⟨f.app (CMBasePoint L), rep f⟩) ⟨?_, ?_⟩
  · intro f g h
    exact groundMap_ext f g (congrArg Subtype.val h)
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf⟩ := exists_groundMap a ha
    exact ⟨f, Subtype.ext hf⟩

end Q473.DepthBridge

