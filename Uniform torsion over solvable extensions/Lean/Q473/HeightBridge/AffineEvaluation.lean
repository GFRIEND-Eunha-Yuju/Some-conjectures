import Q473.HeightBridge.SchemePoints

/-!
# Evaluating sections at rational points

Take the germ of a section at the image of a rational point and apply
the induced local homomorphism. The generic germ of the same section
is its image in the function field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Q473.Height.SchemePoints

universe u v

variable {k : Type u} [Field k] {X : Scheme.{u}} {P : Type v}
    (rational : P → (Spec (CommRingCat.of k) ⟶ X))

set_option backward.isDefEq.respectTransparency.types false

/-- Evaluation on any open containing the given point. -/
def spec (U : X.Opens) (p : P) (hp : point rational p ∈ U) : Γ(X, U) →+* k :=
  (Scheme.stalkClosedPointTo (rational p)).hom.comp
    (X.presheaf.germ U (point rational p) hp).hom

/-- The generic germ belongs to the embedded local ring, and evaluation
via that local ring equals evaluation of the section. -/
theorem eval_section [IsIntegral X] (U : X.Opens) [Nonempty U]
    (p : P) (hp : point rational p ∈ U) (a : Γ(X, U)) :
    algebraMap Γ(X, U) X.functionField a ∈ R rational p ∧
    residueEval (R rational) (φ rational)
      (algebraMap Γ(X, U) X.functionField a) p = spec rational U p hp a := by
  have he : algebraMap (X.presheaf.stalk (point rational p)) X.functionField
      (X.presheaf.germ U (point rational p) hp a) =
      algebraMap Γ(X, U) X.functionField a :=
    X.algebraMap_germ_eq_germToFunctionField hp a
  exact ⟨⟨_, he⟩, he ▸ eval_stalk rational p (X.presheaf.germ U (point rational p) hp a)⟩

/-- Pull scalars back along the structure morphism, then restrict to U. -/
def sectionScalar (base : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) :
    CommRingCat.of k ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ base.appTop ≫
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op

set_option backward.isDefEq.respectTransparency false in
/-- A section of the structure morphism evaluates every scalar to itself. -/
theorem sectionScalar_spec (base : X ⟶ Spec (CommRingCat.of k))
    (hbase : ∀ p, rational p ≫ base = 𝟙 _) (U : X.Opens)
    (p : P) (hp : point rational p ∈ U) :
    sectionScalar base U ≫ X.presheaf.germ U (point rational p) hp ≫
      Scheme.stalkClosedPointTo (rational p) = 𝟙 _ := by
  have htop : X.presheaf.germ ⊤ (point rational p) trivial ≫
      Scheme.stalkClosedPointTo (rational p) =
      (rational p).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom := by
    unfold point
    rw [Scheme.germ_stalkClosedPointTo]
    simp [Scheme.Hom.appTop]
  rw [sectionScalar, Category.assoc, Category.assoc, X.presheaf.germ_res_assoc,
    htop, ← Category.assoc base.appTop, ← Scheme.Hom.comp_appTop,
    hbase p, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]

/-- Use the algebra structure induced by the base, or any definitionally
different algebra structure with the same map on scalars. -/
def specAlg (base : X ⟶ Spec (CommRingCat.of k))
    (hbase : ∀ p, rational p ≫ base = 𝟙 _) (U : X.Opens) [Algebra k Γ(X, U)]
    (hscalar : algebraMap k Γ(X, U) = (sectionScalar base U).hom)
    (p : P) (hp : point rational p ∈ U) : Γ(X, U) →ₐ[k] k where
  __ := spec rational U p hp
  commutes' z := by
    rw [hscalar]
    exact congrArg (fun f : CommRingCat.of k ⟶ CommRingCat.of k => f.hom z)
      (sectionScalar_spec rational base hbase U p hp)

end Q473.Height.SchemePoints
