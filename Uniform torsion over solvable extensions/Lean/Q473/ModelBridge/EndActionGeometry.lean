import Q473.ModelBridge.EndAction

/-! Geometric endomorphisms via the functor of points over the geometric base. -/
noncomputable section
namespace Q473.ModelBridge

open Q473.Variety CategoryTheory AlgebraicGeometry

variable {K R : Type} [Field K] [Ring R]

/-- A test scheme over the geometric point is a scheme over the ground
field together with a structure map to the geometric point. The sections
of the base change over that scheme are precisely the sections below. -/
structure GeometricEndFamily (A : AbelianVariety K) where
  app : ∀ (T : Over (Spec (.of K))), (T ⟶ geometricSpec K) → AddMonoid.End (A.sections T)
  natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ geometricSpec K)
    (x : A.sections T), app S (v ≫ p) (A.restrict v x) = A.restrict v (app T p x)

/-- The restriction of a geometric group endomorphism to geometric points. -/
def IsGeometricEnd (A : AbelianVariety K) (f : AddMonoid.End A.Points) : Prop :=
  ∃ F : GeometricEndFamily A, F.app (geometricSpec K) (𝟙 _) = f

variable {A : AbelianVariety K}

/-- Twist the structure map of every test scheme. -/
def GeometricEndFamily.conjugate (F : GeometricEndFamily A)
    (σ : Field.absoluteGaloisGroup K) : GeometricEndFamily A where
  app T p := F.app T (p ≫ specAction σ)
  natural v p x := by
    rw [Category.assoc]
    exact F.natural v (p ≫ specAction σ) x

theorem GeometricEndFamily.conjugate_apply (F : GeometricEndFamily A)
    (σ : Field.absoluteGaloisGroup K) (x : A.Points) :
    (F.conjugate σ).app (geometricSpec K) (𝟙 _) (σ • x) =
      σ • F.app (geometricSpec K) (𝟙 _) x := by
  change F.app (geometricSpec K) (𝟙 _ ≫ specAction σ) (A.restrict (specAction σ) x) =
    A.restrict (specAction σ) (F.app _ (𝟙 _) x)
  simpa only [Category.id_comp, Category.comp_id] using F.natural (specAction σ) (𝟙 _) x

def RealizesGeometricEnds (act : R →+* AddMonoid.End A.Points) : Prop :=
  ∀ f, (∃ r, act r = f) ↔ IsGeometricEnd A f

theorem RealizesGeometricEnds.stable {act : R →+* AddMonoid.End A.Points}
    (h : RealizesGeometricEnds act) (σ : Field.absoluteGaloisGroup K) (r : R) :
    ∃ s : R, ∀ x : A.Points, act s (σ • x) = σ • act r x := by
  obtain ⟨F, hF⟩ := (h (act r)).mp ⟨r, rfl⟩
  obtain ⟨s, hs⟩ := (h ((F.conjugate σ).app (geometricSpec K) (𝟙 _))).mpr
    ⟨F.conjugate σ, rfl⟩
  refine ⟨s, fun x => ?_⟩
  rw [hs, ← hF]
  exact F.conjugate_apply σ x

/-- The actual subring of endomorphisms of geometric points induced by
natural transformations of the base-changed abelian variety. -/
def geometricEndRing (A : AbelianVariety K) : Subring (AddMonoid.End A.Points) where
  carrier := {f | IsGeometricEnd A f}
  zero_mem' := by
    refine ⟨⟨fun _ _ => 0, ?_⟩, rfl⟩
    intro S T v p x
    exact (A.restrict v).map_zero.symm
  one_mem' := by
    refine ⟨⟨fun _ _ => 1, ?_⟩, rfl⟩
    intro S T v p x
    rfl
  add_mem' := by
    rintro f g ⟨F, rfl⟩ ⟨G, rfl⟩
    refine ⟨⟨fun T p => F.app T p + G.app T p, ?_⟩, rfl⟩
    intro S T v p x
    change F.app S (v ≫ p) (A.restrict v x) + G.app S (v ≫ p) (A.restrict v x) =
      A.restrict v (F.app T p x + G.app T p x)
    rw [F.natural, G.natural, map_add]
  neg_mem' := by
    rintro f ⟨F, rfl⟩
    refine ⟨⟨fun T p => -F.app T p, ?_⟩, rfl⟩
    intro S T v p x
    change -(F.app S (v ≫ p) (A.restrict v x)) = A.restrict v (-(F.app T p x))
    rw [F.natural, map_neg]
  mul_mem' := by
    rintro f g ⟨F, rfl⟩ ⟨G, rfl⟩
    refine ⟨⟨fun T p => F.app T p * G.app T p, ?_⟩, rfl⟩
    intro S T v p x
    change F.app S (v ≫ p) (G.app S (v ≫ p) (A.restrict v x)) =
      A.restrict v (F.app T p (G.app T p x))
    rw [G.natural, F.natural]

theorem geometricEndRing_realizes (A : AbelianVariety K) :
    RealizesGeometricEnds (geometricEndRing A).subtype := by
  intro f
  constructor
  · rintro ⟨r, rfl⟩
    exact r.property
  · intro hf
    exact ⟨⟨f, hf⟩, rfl⟩

end Q473.ModelBridge
