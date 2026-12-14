import Q473.Variety.Complex

/-! Endomorphisms of the represented group functor and their actions on points. -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Variety.AbelianVariety

variable {K : Type} [Field K] (A : AbelianVariety K)

/-- The subring of additive operations commuting with every change of test scheme.
Multiplication acts by composition, with the right factor acting first. -/
def naturalEndRing :
    Subring (∀ T : Over (Spec (.of K)), AddMonoid.End (A.sections T)) where
  carrier := {e | ∀ (S T : Over (Spec (.of K))) (u : S ⟶ T) (x : A.sections T),
    A.restrict u (e T x) = e S (A.restrict u x)}
  zero_mem' := by
    intro S T u x
    exact (A.restrict u).map_zero
  one_mem' := by
    intro S T u x
    rfl
  add_mem' := by
    intro e f he hf S T u x
    change A.restrict u (e T x + f T x) = e S (A.restrict u x) + f S (A.restrict u x)
    rw [map_add, he S T u x, hf S T u x]
  neg_mem' := by
    intro e he S T u x
    change A.restrict u (-(e T x)) = -(e S (A.restrict u x))
    rw [map_neg, he S T u x]
  mul_mem' := by
    intro e f he hf S T u x
    change A.restrict u (e T (f T x)) = e S (f S (A.restrict u x))
    rw [he S T u (f T x), hf S T u x]

abbrev NaturalEnd := ↥A.naturalEndRing

/-- The actual morphism over the base field, obtained at the universal point. -/
def endMorphism (e : A.NaturalEnd) : A.obj ⟶ A.obj :=
  e.val A.obj (𝟙 A.obj)

def postcompose (g : A.obj ⟶ A.obj) (T : Over (Spec (.of K)))
    (x : A.sections T) : A.sections T :=
  (show T ⟶ A.obj from x) ≫ g

/-- Yoneda identifies the operation on every test object with composition. -/
theorem endMorphism_apply (e : A.NaturalEnd) (T : Over (Spec (.of K))) (x : A.sections T) :
    e.val T x = A.postcompose (A.endMorphism e) T x := by
  have h := e.property T A.obj (show T ⟶ A.obj from x) (𝟙 A.obj)
  have hid : A.restrict (show T ⟶ A.obj from x) (𝟙 A.obj) = x :=
    Category.comp_id (show T ⟶ A.obj from x)
  rw [hid] at h
  exact h.symm

theorem endMorphism_injective : Function.Injective A.endMorphism := by
  intro e f h
  apply Subtype.ext
  funext T
  apply AddMonoidHom.ext
  intro x
  exact (A.endMorphism_apply e T x).trans
    ((congrArg (fun g => A.postcompose g T x) h).trans (A.endMorphism_apply f T x).symm)

def IsAdditiveMorphism (g : A.obj ⟶ A.obj) : Prop :=
  ∀ (T : Over (Spec (.of K))) (x y : A.sections T),
    A.postcompose g T (x + y) = A.postcompose g T x + A.postcompose g T y

theorem endMorphism_additive (e : A.NaturalEnd) : A.IsAdditiveMorphism (A.endMorphism e) := by
  intro T x y
  simp only [← A.endMorphism_apply e T, map_add]

/-- Every morphism over the base field preserving addition on sections gives
an element of the same ring. -/
def ofMorphism (g : A.obj ⟶ A.obj) (hg : A.IsAdditiveMorphism g) : A.NaturalEnd :=
  ⟨fun T => AddMonoidHom.mk' (A.postcompose g T) (hg T), by
    intro S T u x
    exact (Category.assoc u (show T ⟶ A.obj from x) g).symm⟩

@[simp] theorem endMorphism_ofMorphism (g : A.obj ⟶ A.obj) (hg : A.IsAdditiveMorphism g) :
    A.endMorphism (A.ofMorphism g hg) = g :=
  Category.id_comp g

@[simp] theorem ofMorphism_endMorphism (e : A.NaturalEnd) :
    A.ofMorphism (A.endMorphism e) (A.endMorphism_additive e) = e :=
  A.endMorphism_injective (A.endMorphism_ofMorphism _ _)

/-- Evaluation at a test scheme is a unital ring homomorphism. -/
def endSections (T : Over (Spec (.of K))) :
    A.NaturalEnd →+* AddMonoid.End (A.sections T) where
  toFun e := e.val T
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def endPoints : A.NaturalEnd →+* AddMonoid.End A.Points :=
  A.endSections (geometricSpec K)

def endComplex (ι : AlgebraicClosure K →+* ℂ) :
    A.NaturalEnd →+* AddMonoid.End (A.ComplexPoints ι) :=
  A.endSections (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom))

theorem toComplex_endPoints (ι : AlgebraicClosure K →+* ℂ) (e : A.NaturalEnd) (x : A.Points) :
    A.toComplex ι (A.endPoints e x) = A.endComplex ι e (A.toComplex ι x) :=
  e.property (Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom))
    (geometricSpec K) (Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl) x

theorem endPoints_smul (e : A.NaturalEnd) (σ : Field.absoluteGaloisGroup K) (x : A.Points) :
    A.endPoints e (σ • x) = σ • A.endPoints e x :=
  (e.property (geometricSpec K) (geometricSpec K) (specAction σ) x).symm

end Q473.Variety.AbelianVariety
