import SplitAlgorithm
import OrbitChartCode
import OrbitChartClassification
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {s : List (𝓞 K)} (D : Atlas (placeOpen K s).toScheme)

structure Batch where
  M : IntermediateField ℚ ℂ
  [nf : NumberField M]
  [gal : IsGalois ℚ M]
  h : K ≤ M
  x : Spec (CommRingCat.of M) ⟶ D.U
  m : ℕ
  r : Fin (m+1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}
  n : ℕ
  e : letI : Algebra K M := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Fin n ≃ (M ≃ₐ[K] M)
  t : ℕ
  f : letI : Algebra K M := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Fin t → Twist K D x

variable {D} [GroupoidLaws D]

def Batch.Correct (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (z : Spec (CommRingCat.of qbar) ⟶ D.U) (L : Batch D) : Prop :=
  letI := L.nf
  letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
  jointBase L.M ≫ L.x = z ∧ AllFrames (D := D) L.h b z ∧
    ∀ c : Twist K D L.x, (c.Realized s b ↔ ∃ j, c.Gauge (L.f j)) ∧
      ∀ j y, c.Gauge (L.f j) → c.Gauge (L.f y) → j = y

def Batch.Data {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
    {d w k : ℕ} (T : Chart D U A B d w k) (L : Batch D) : ETask :=
  letI := L.nf
  letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
  nfData L.M ∧ₑ getE L.m ∧ₑ getE (T.rows L.r) ∧ₑ getE L.n ∧ₑ
    getE (fun i => ⇑(L.e i)) ∧ₑ getE L.t ∧ₑ getE (fun j => encodeTwist L.e L.r (L.f j))

end
end ZeroJoin
