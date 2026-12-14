import Q473.Division.Retraction
import Q473.DepthBridge.ChangeEnds
import Q473.DepthBridge.GroundRepresented

/-! Reindexing a pullback model by a geometric structure map on a
test scheme over the original field. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division.SplittingChange

variable {K : Type} [Field K] {A : AbelianVariety K}
    {B : AbelianVariety (AlgebraicClosure K)}
    (P : PullbackModel A (geometricSpec K).hom)
    {S T : Over (Spec (.of K))}

def baseIso (p : T ⟶ geometricSpec K) :
    T ≅ (Over.map (geometricSpec K).hom).obj (splittingTest p) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 T.left ≫ p.left ≫ (geometricSpec K).hom = T.hom
    rw [Category.id_comp, p.w])

def sections (p : T ⟶ geometricSpec K) :
    P.variety.sections (splittingTest p) ≃+ A.sections T :=
  (P.eval _).trans (PullbackModel.alongIso A (baseIso p))

theorem natural (u : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : P.variety.sections (splittingTest p)) :
    sections P (u ≫ p) (P.variety.restrict (splittingPullback u p) x) =
      A.restrict u (sections P p x) := by
  change A.restrict (baseIso (u ≫ p)).hom (P.eval _ _) =
    A.restrict u (A.restrict (baseIso p).hom (P.eval _ x))
  erw [P.natural, ← A.restrict_comp, ← A.restrict_comp]

def maps (f : GroundMap B P.variety) (r : GroundMap P.variety B) :
    GeometricSplittingMaps A B where
  forward _ p := (sections P p).toAddMonoidHom.comp (f.app _)
  backward _ p := (r.app _).comp (sections P p).symm.toAddMonoidHom
  forward_natural := by
    intro S T v p x
    change sections P (v ≫ p) (f.app _ (B.restrict (splittingPullback v p) x)) =
      A.restrict v (sections P p (f.app _ x))
    rw [f.natural, natural]
  backward_natural := by
    intro S T v p x
    obtain ⟨y,rfl⟩ := (sections P p).surjective x
    change r.app _ ((sections P (v ≫ p)).symm (A.restrict v (sections P p y))) =
      B.restrict (splittingPullback v p) (r.app _ ((sections P p).symm (sections P p y)))
    rw [← natural, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, r.natural]

/-- Yoneda turns the representing morphism into an actual map to the
chosen pullback model. Its value on the base point recovers the given map. -/
theorem represent
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points)
    (hf : RepresentedHom B A (geometricSpec K).hom f) :
    ∃ g : GroundMap B P.variety, ∀ x,
      sections P (𝟙 (geometricSpec K)) (g.app (CMBasePoint _) x) = f x := by
  obtain ⟨u,hu,hpt⟩ := hf
  let U : A.sections ((Over.map (geometricSpec K).hom).obj B.obj) := Over.homMk u hu
  let v : B.obj ⟶ P.variety.obj := (P.eval B.obj).symm U
  let e := sections P (𝟙 (geometricSpec K))
  let a : B.sections (CMBasePoint (AlgebraicClosure K)) →+
      P.variety.sections (CMBasePoint (AlgebraicClosure K)) :=
    e.symm.toAddMonoidHom.comp f
  have hax (x : B.sections (CMBasePoint (AlgebraicClosure K))) :
      a x = (show CMBasePoint _ ⟶ B.obj from x) ≫ v := by
    apply e.injective
    change e (e.symm (f x)) =
      A.restrict (baseIso (𝟙 (geometricSpec K))).hom
        (P.eval _ (P.variety.restrict (show CMBasePoint _ ⟶ B.obj from x)
          ((P.eval B.obj).symm U)))
    erw [AddEquiv.apply_symm_apply, P.natural, AddEquiv.apply_symm_apply]
    change (show geometricSpec K ⟶ A.obj from f x) = (show geometricSpec K ⟶ A.obj from _)
    ext1
    exact (hpt x).trans (Category.id_comp _).symm
  have ha : RepresentedHom B P.variety (𝟙 _) a := by
    refine ⟨v.left, v.w.trans (Category.comp_id _).symm, ?_⟩
    intro x
    exact congrArg (fun y : CMBasePoint _ ⟶ P.variety.obj => y.left) (hax x)
  obtain ⟨g,hg⟩ := exists_groundMap a ha
  refine ⟨g, fun x => ?_⟩
  rw [hg]
  exact e.apply_symm_apply (f x)

end Q473.Division.SplittingChange

