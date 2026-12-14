import Q473.ModelBridge.Actual

/-! Morphisms of representable commutative group functors over K. -/
noncomputable section
namespace Q473.DepthBridge
open Q473.Variety Q473.ModelBridge CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {A B C : AbelianVariety K}

structure GroundMap (A B : AbelianVariety K) where
  app : ∀ T : Over (Spec (.of K)), A.sections T →+ B.sections T
  natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (x : A.sections T),
    app S (A.restrict v x) = B.restrict v (app T x)

namespace GroundMap

abbrev pts (f : GroundMap A B) : A.Points →+ B.Points := f.app (geometricSpec K)

def comp (g : GroundMap B C) (f : GroundMap A B) : GroundMap A C where
  app T := (g.app T).comp (f.app T)
  natural v x := by
    simp only [AddMonoidHom.comp_apply, f.natural, g.natural]

@[simp] theorem comp_pts (g : GroundMap B C) (f : GroundMap A B) (x : A.Points) :
    (g.comp f).pts x = g.pts (f.pts x) := rfl

theorem equivariant (f : GroundMap A B) (σ : Field.absoluteGaloisGroup K) (x : A.Points) :
    f.pts (σ • x) = σ • f.pts x :=
  f.natural (specAction σ) x

def times (A : AbelianVariety K) (n : ℕ) : GroundMap A A where
  app T :=
    { toFun := fun x => n • x
      map_zero' := smul_zero _
      map_add' := fun x y => smul_add n x y }
  natural v x := (map_nsmul (A.restrict v) n x).symm

@[simp] theorem times_pts (A : AbelianVariety K) (n : ℕ) (x : A.Points) :
    (times A n).pts x = n • x := rfl

def asEnd (f : GroundMap A A) : ↥(fixedEndRing A ⊥) := by
  refine ⟨f.pts, ⟨⟨fun T _ => f.app T, ?_⟩, rfl⟩, ?_⟩
  · intro S T v _ x
    exact f.natural v x
  · intro σ _ x
    exact f.equivariant (show Field.absoluteGaloisGroup K from σ) x

@[simp] theorem asEnd_apply (f : GroundMap A A) (x : A.Points) :
    f.asEnd.val x = f.pts x := rfl

/-- Composing an arbitrary geometric endomorphism with maps over the
base field produces a geometric endomorphism of the source. -/
def corner (i : GroundMap A B) (j : GroundMap B A) (t : ↥(geometricEndRing B)) :
    ↥(geometricEndRing A) := by
  refine ⟨j.pts.comp (t.val.comp i.pts), ?_⟩
  obtain ⟨F, hF⟩ := (show IsGeometricEnd B t.val from t.property)
  refine ⟨⟨fun T p => (j.app T).comp ((F.app T p).comp (i.app T)), ?_⟩, ?_⟩
  · intro S T v p x
    change j.app S (F.app S (v ≫ p) (i.app S (A.restrict v x))) =
      A.restrict v (j.app T (F.app T p (i.app T x)))
    rw [i.natural, F.natural, j.natural]
  · change j.pts.comp ((F.app (geometricSpec K) (𝟙 _)).comp i.pts) = _
    rw [hF]

@[simp] theorem corner_apply (i : GroundMap A B) (j : GroundMap B A)
    (t : ↥(geometricEndRing B)) (x : A.Points) :
    (i.corner j t).val x = j.pts (t.val (i.pts x)) := rfl

end GroundMap
end Q473.DepthBridge
