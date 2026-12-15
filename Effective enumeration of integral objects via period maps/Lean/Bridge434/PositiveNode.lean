import SplitBatches
import SplitExact
import PositiveReduction
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

def coordinates (z : Spec (CommRingCat.of qbar) ⟶ D.U) : Fin k → qbar :=
  fun j => coord T.u z (T.l j)

theorem coordinates_injective : Function.Injective (coordinates T) := by
  intro x y h
  apply coord_inj T.u
  exact T.source_ext fun j => congrFun h j

def Valid (f : Eqns k) : Prop :=
  (∀ x ∈ points f, ∃ z : Spec (CommRingCat.of qbar) ⟶ D.U,
    z ≫ D.p = jointBase K ≫ b ∧ coordinates T z = x) ∧
  ∀ {V : Scheme.{0}} {a : V ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a]
    (δ : Datum D a) (F : δ.Frame (jointBase K ≫ b)), coordinates T F.anchor ∈ points f

def Complete {a : ℕ} (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U)) : Prop :=
  (∀ j, z j ≫ D.p = jointBase K ≫ b) ∧
  ∀ {V : Scheme.{0}} {u : V ⟶ (placeOpen K s).toScheme} [Etale u] [Surjective u]
    (δ : Datum D u) (F : δ.Frame (jointBase K ≫ b)), ∃ j, F.anchor = z j

theorem lift_list {f : Eqns k} (hf : Valid T b f)
    (l : List (Fin k → qbar)) (hl : ∀ x, x ∈ l ↔ x ∈ points f) :
    ∃ z : Fin l.length → (Spec (CommRingCat.of qbar) ⟶ D.U),
      Complete (D := D) b z ∧ ∀ i, coordinates T (z i) = l.get i := by
  choose z hz he using fun i : Fin l.length => hf.1 _ ((hl _).mp (l.get_mem i))
  refine ⟨z,⟨hz,?_⟩,he⟩
  intro V a _ _ δ F
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((hl _).mpr (hf.2 δ F))
  exact ⟨j,coordinates_injective T ((he j).trans hj).symm⟩

#print axioms lift_list
end
end Positive
