import Q473.ModelBridge.RationalHomology
import Q473.Variety.Analytic

/-! The analytic topology for complex points of varieties over a single
embedded ground field. Naturality makes every ground map continuous. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473.ModelBridge
open Q473.Variety Q473.DepthBridge

variable {L : Type} [Field L]

abbrev groundComplexSpec (ι : L →+* ℂ) : Over (Spec (.of L)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ι))

abbrev GroundComplexPoints (ι : L →+* ℂ) (X : AbelianVariety L) :=
  X.sections (groundComplexSpec ι)

structure GroundTest (L : Type) [Field L] where
  R : CommRingCat
  p : Spec R ⟶ Spec (.of L)
  ft : LocallyOfFiniteType p

namespace GroundTest
variable (T : GroundTest L) (ι : L →+* ℂ)

abbrev test : Over (Spec (.of L)) := Over.mk T.p

def Parameters := {f : T.R ⟶ CommRingCat.of ℂ //
  Spec.map f ≫ T.p = Spec.map (CommRingCat.ofHom ι)}

instance : TopologicalSpace (T.Parameters ι) :=
  TopologicalSpace.induced (fun f : T.Parameters ι => fun r : T.R => f.val.hom r) inferInstance

def atPoint (f : T.Parameters ι) : groundComplexSpec ι ⟶ T.test :=
  Over.homMk (Spec.map f.val) f.property

def evaluate {X : AbelianVariety L} (x : X.sections T.test) (f : T.Parameters ι) :
    GroundComplexPoints ι X :=
  X.restrict (T.atPoint ι f) x

end GroundTest

variable (ι : L →+* ℂ)

def groundTopology (X : AbelianVariety L) : TopologicalSpace (GroundComplexPoints ι X) where
  IsOpen U := ∀ (T : GroundTest L) (x : X.sections T.test), IsOpen ((T.evaluate ι x) ⁻¹' U)
  isOpen_univ := by
    intro T x
    exact isOpen_univ
  isOpen_inter U V hU hV := by
    intro T x
    exact (hU T x).inter (hV T x)
  isOpen_sUnion s hs := by
    intro T x
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion (fun u hu => hs u hu T x)

theorem groundMap_continuous {X Y : AbelianVariety L} (f : GroundMap X Y) :
    letI := groundTopology ι X
    letI := groundTopology ι Y
    Continuous (f.app (groundComplexSpec ι)) := by
  letI := groundTopology ι X
  letI := groundTopology ι Y
  apply continuous_def.mpr
  intro U hU T x
  have eq : (f.app (groundComplexSpec ι)) ∘ (T.evaluate ι x) =
      T.evaluate ι (f.app T.test x) := funext fun t => f.natural (T.atPoint ι t) x
  rw [← Set.preimage_comp, eq]
  exact hU T _

structure GroundTori where
  torus : ∀ X : AbelianVariety L, GroundComplexPoints ι X ≃+ (Fin (2 * X.dim) → Additive Circle)
  continuous : ∀ X : AbelianVariety L, letI := groundTopology ι X
    Continuous (torus X) ∧ Continuous (torus X).symm

end Q473.ModelBridge
