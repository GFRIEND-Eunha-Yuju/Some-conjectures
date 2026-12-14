import Q473.DepthBridge.BinaryScheme
import Q473.DepthBridge.ProductDimension

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.DepthBridge
open Q473.Variety Q473.ModelBridge Q473.CountBridge Q473.Main

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (f : Spec (.of L) ⟶ Spec (.of K))

def overChange (T : Over (Spec (.of L))) :
    (T ⟶ (Over.pullback f).obj A.obj) ≃ A.sections ((Over.map f).obj T) :=
  ((Over.mapPullbackAdj f).homEquiv T A.obj).symm

theorem overChange_natural {S T : Over (Spec (.of L))} (u : S ⟶ T)
    (x : T ⟶ (Over.pullback f).obj A.obj) :
    overChange A f S (u ≫ x) = A.restrict ((Over.map f).map u) (overChange A f T x) :=
  (Over.mapPullbackAdj f).homEquiv_naturality_left_symm u x

structure PullbackModel where
  variety : AbelianVariety L
  eval : ∀ T, variety.sections T ≃+ A.sections ((Over.map f).obj T)
  natural : ∀ {S T} (u : S ⟶ T) (x : variety.sections T),
    eval S (variety.restrict u x) = A.restrict ((Over.map f).map u) (eval T x)

theorem exists_pullback_model : Nonempty (PullbackModel A f) := by
  let : Smooth A.obj.hom := A.smooth
  let : IsProper A.obj.hom := A.proper
  let : GeometricallyConnected A.obj.hom := A.connected
  let X := (Over.pullback f).obj A.obj
  have hs : Smooth X.hom := by change Smooth (pullback.snd A.obj.hom f); infer_instance
  have hp : IsProper X.hom := by change IsProper (pullback.snd A.obj.hom f); infer_instance
  have hc : GeometricallyConnected X.hom := by
    change GeometricallyConnected (pullback.snd A.obj.hom f)
    infer_instance
  obtain ⟨d, hd⟩ := exists_scheme_dimension_bound X.hom
  let T₀ := Over.mk (𝟙 (Spec (.of L)))
  let o := (overChange A f T₀).symm 0
  let x : X.left := o.left (show PrimeSpectrum L from ⟨⊥, inferInstance⟩)
  obtain ⟨n, hn⟩ := scheme_dim_nat_of_bound x hd
  let B : AbelianVariety L := {
    obj := X
    smooth := hs
    proper := hp
    connected := hc
    dim := n
    dim_eq := hn
    groupLaw := fun T => (overChange A f T).addCommGroup
    natural := by
      intro S T v y z
      let := (overChange A f T).addCommGroup
      let := (overChange A f S).addCommGroup
      apply (overChange A f S).injective
      have add (R : Over (Spec (.of L))) (a b : R ⟶ (Over.pullback f).obj A.obj) :
          letI := (overChange A f R).addCommGroup
          overChange A f R (a+b) = overChange A f R a + overChange A f R b := by
        let := (overChange A f R).addCommGroup
        exact (overChange A f R).addEquiv.map_add a b
      rw [add, overChange_natural, add, overChange_natural, overChange_natural, map_add]
  }
  exact ⟨⟨B, fun T => (overChange A f T).addEquiv,
    fun u y => overChange_natural A f u y⟩⟩

end Q473.DepthBridge
