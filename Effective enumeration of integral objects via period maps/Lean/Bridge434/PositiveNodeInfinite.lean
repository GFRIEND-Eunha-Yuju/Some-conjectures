import PositiveNodeOpen

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open scoped TensorProduct
namespace Positive
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false

variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

theorem node_infinite {Z : Scheme.{0}} (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) {u : Eqns k}
    (hu : Valid T b u) (hi : (points u).Infinite) (hn : NodeImage T ι u) :
    Set.Infinite {z : Sp qbar ⟶ Z | z ≫ ι ≫ scalarProjection U = 𝟙 _} := by
  intro hf
  apply hi
  refine (hf.image (fun z : Sp qbar ⟶ Z => coordinates T (z ≫ ι ≫ chartProjection T))).subset ?_
  intro x hx
  obtain ⟨y,_,hy⟩ := hu.1 x hx
  obtain ⟨z,hz⟩ := (hn y).mp (hy.symm ▸ hx)
  refine ⟨z,?_,?_⟩
  · change z ≫ ι ≫ scalarProjection U = 𝟙 _
    rw [← Category.assoc,hz,chartPoint_scalar]
  · change coordinates T (z ≫ ι ≫ chartProjection T) = x
    rw [← Category.assoc,hz,chartPoint_proj,hy]

end Positive
