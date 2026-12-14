import Q473.DepthBridge.GeometricDetection
import Q473.ModelBridge.Actual

/-! The universal section and its Galois translates on the geometric cover. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.ModelBridge
namespace Q473.DepthBridge.GeometricDescent

set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {A : AbelianVariety K}
  {T : Over (Spec (.of K))} (F : GeometricEndFamily A)

def universal : cover A.obj ⟶ A.obj :=
  F.app _ (scalar A.obj) (projection A.obj)

theorem evaluate (v : T ⟶ cover A.obj) :
    v ≫ universal F = F.app _ (v ≫ scalar A.obj) (v ≫ projection A.obj) :=
  (F.natural v (scalar A.obj) (projection A.obj)).symm

def lift (p : T ⟶ geometricSpec K) (x : T ⟶ A.obj) : T ⟶ cover A.obj :=
  Over.homMk (pullback.lift x.left p.left (x.w.trans p.w.symm)) (by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (geometricSpec K).hom = T.hom
    rw [pullback.lift_snd_assoc, p.w])

theorem lift_scalar (p : T ⟶ geometricSpec K) (x : T ⟶ A.obj) :
    lift (A := A) p x ≫ scalar A.obj = p := by
  ext1
  exact pullback.lift_snd _ _ _

theorem lift_projection (p : T ⟶ geometricSpec K) (x : T ⟶ A.obj) :
    lift (A := A) p x ≫ projection A.obj = x := by
  ext1
  exact pullback.lift_fst _ _ _

theorem evaluate_lift (p : T ⟶ geometricSpec K) (x : T ⟶ A.obj) :
    lift (A := A) p x ≫ universal F = F.app T p x := by
  rw [evaluate, lift_scalar, lift_projection]

theorem universal_ext (G : GeometricEndFamily A)
    (h : F.app (geometricSpec K) (𝟙 _) = G.app (geometricSpec K) (𝟙 _)) :
    universal F = universal G := by
  have : Smooth A.obj.hom := A.smooth
  apply cover_ext (A := A)
  intro u hu
  rw [evaluate, evaluate, hu, h]

def Invariant : Prop :=
  ∀ (σ : Field.absoluteGaloisGroup K) (x : A.Points),
    F.app (geometricSpec K) (𝟙 _) (σ • x) = σ • F.app (geometricSpec K) (𝟙 _) x

theorem invariant_of_fixed (a : ↥(fixedEndRing A ⊥))
    (h : F.app (geometricSpec K) (𝟙 _) = a.val) : Invariant F := by
  intro σ x
  rw [h]
  exact a.property.2 σ (by rw [IntermediateField.fixingSubgroup_bot]; exact Subgroup.mem_top _) x

theorem universal_conjugate (hi : Invariant F) (σ : Field.absoluteGaloisGroup K) :
    universal (F.conjugate σ) = universal F := by
  apply universal_ext
  apply AddMonoidHom.ext
  intro x
  have e := (F.conjugate_apply σ (σ⁻¹ • x)).trans (hi σ (σ⁻¹ • x)).symm
  rw [smul_inv_smul] at e
  exact e

/-- The two restrictions agree whenever their maps to the original
variety agree and their scalar maps differ by a Galois automorphism. -/
theorem agree (hi : Invariant F) (u v : T ⟶ cover A.obj)
    (h : u ≫ projection A.obj = v ≫ projection A.obj)
    (σ : Field.absoluteGaloisGroup K)
    (hs : u ≫ scalar A.obj ≫ specAction σ = v ≫ scalar A.obj) :
    u ≫ universal F = v ≫ universal F := by
  conv_lhs => rw [← universal_conjugate F hi σ]
  rw [evaluate, evaluate]
  change F.app _ ((u ≫ scalar A.obj) ≫ specAction σ) (u ≫ projection A.obj) =
    F.app _ (v ≫ scalar A.obj) (v ≫ projection A.obj)
  rw [Category.assoc, hs, h]

end Q473.DepthBridge.GeometricDescent
