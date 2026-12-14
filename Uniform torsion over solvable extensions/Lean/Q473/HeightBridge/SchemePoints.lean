import Q473.HeightBridge.Residue
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Stalk

/-! Evaluation on an integral scheme at a family of field-valued points. -/

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing

namespace Q473.Height.SchemePoints

universe u v

variable {k : Type u} [Field k] {X : Scheme.{u}} {P : Type v}
    (rational : P → (Spec (CommRingCat.of k) ⟶ X))

/-- The underlying point of a field-valued point. -/
def point (p : P) : X := rational p (closedPoint k)

/-- A rational point over the base field is a section. For a separated
structure morphism its image is the closed singleton in question. -/
theorem closedPoint_of_section (base : X ⟶ Spec (CommRingCat.of k)) [IsSeparated base]
    (hbase : ∀ p, rational p ≫ base = 𝟙 _) (p : P) :
    IsClosed ({point rational p} : Set X) := by
  have : IsClosedImmersion (rational p ≫ base) := by
    rw [hbase p]
    infer_instance
  have : IsClosedImmersion (rational p) := IsClosedImmersion.of_comp (rational p) base
  have hrange : Set.range (rational p) = ({point rational p} : Set X) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Set.mem_singleton_iff.mpr (congrArg (rational p) (Subsingleton.elim y (closedPoint k)))
    · rintro (rfl : x = point rational p)
      exact ⟨closedPoint k, rfl⟩
  rw [← hrange]
  exact (rational p).isClosedEmbedding.isClosed_range

variable [IsIntegral X]

/-- The image of the local ring in the function field. -/
def R (p : P) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk (point rational p)) X.functionField).range

/-- Generic restriction embeds the stalk in its fraction field. -/
def stalkEquiv (p : P) : X.presheaf.stalk (point rational p) ≃+* R rational p := by
  let f := algebraMap (X.presheaf.stalk (point rational p)) X.functionField
  refine RingEquiv.ofBijective f.rangeRestrict ⟨?_, f.rangeRestrict_surjective⟩
  intro a b h
  apply IsFractionRing.injective (X.presheaf.stalk (point rational p)) X.functionField
  exact congrArg (fun z : f.range => z.val) h

/-- The local homomorphism induced by the morphism from the spectrum of k. -/
def φ (p : P) : R rational p →+* k :=
  (Scheme.stalkClosedPointTo (rational p)).hom.comp
    (stalkEquiv rational p).symm.toRingHom

/-- On the embedded stalk, total evaluation agrees with the local homomorphism. -/
theorem eval_stalk (p : P) (a : X.presheaf.stalk (point rational p)) :
    residueEval (R rational) (φ rational)
      (algebraMap (X.presheaf.stalk (point rational p)) X.functionField a) p =
        (Scheme.stalkClosedPointTo (rational p)).hom a := by
  have ha : algebraMap (X.presheaf.stalk (point rational p)) X.functionField a ∈
      R rational p := ⟨a, rfl⟩
  rw [residueEval_of_mem (R rational) (φ rational) ha]
  exact congrArg (Scheme.stalkClosedPointTo (rational p)).hom
    ((stalkEquiv rational p).symm_apply_apply a)

/-- A section representing the germ at the generic point gives compatible
germs at all points of its nonempty domain. -/
theorem domain (z : X.functionField) :
    ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧
      ∀ p, point rational p ∈ O → z ∈ R rational p := by
  obtain ⟨U, hU, f, hf⟩ := X.presheaf.exists_germ_eq z
  let _ : Nonempty U := ⟨⟨_, hU⟩⟩
  refine ⟨U, U.isOpen, ⟨_, hU⟩, ?_⟩
  intro p hp
  refine ⟨X.presheaf.germ U (point rational p) hp f, ?_⟩
  exact (X.algebraMap_germ_eq_germToFunctionField hp f).trans hf

end Q473.Height.SchemePoints
