import PositiveNode
import OrbitChartFrame

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w k : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

def Saturated (f : Eqns k) : Prop :=
  ∀ x y : Spec (CommRingCat.of qbar) ⟶ D.U,
    OrbitChart.Rel (D := D) x y → coordinates T y ∈ points f → coordinates T x ∈ points f

def core (f : Eqns k) : Set (Fin k → qbar) :=
  {v | ∃ y : Spec (CommRingCat.of qbar) ⟶ D.U, coordinates T y = v ∧
    ∀ x : Spec (CommRingCat.of qbar) ⟶ D.U,
      OrbitChart.Rel (D := D) x y → coordinates T x ∈ points f}

theorem core_iff (f : Eqns k) (y : Spec (CommRingCat.of qbar) ⟶ D.U) :
    coordinates T y ∈ core T f ↔
      ∀ x : Spec (CommRingCat.of qbar) ⟶ D.U,
        OrbitChart.Rel (D := D) x y → coordinates T x ∈ points f := by
  constructor
  · rintro ⟨z, e, h⟩
    exact coordinates_injective T e ▸ h
  · exact fun h => ⟨y, rfl, h⟩

theorem core_subset (f : Eqns k) : core T f ⊆ points f := by
  rintro _ ⟨y, rfl, h⟩
  exact h y (OrbitChart.rel_refl (D := D) y)

theorem core_saturated {f g : Eqns k} (he : points g = core T f) : Saturated T g := by
  intro x y h hy
  rw [he, core_iff] at hy ⊢
  exact fun z hz => hy z (OrbitChart.rel_trans (D := D) hz h)

theorem core_valid {f g : Eqns k} (hf : Valid T b f) (he : points g = core T f) :
    Valid T b g := by
  constructor
  · intro x hx
    rw [he] at hx
    exact hf.1 _ (core_subset T f hx)
  intro V a _ _ δ F
  rw [he, core_iff]
  intro x h
  obtain ⟨G, rfl⟩ := OrbitChart.frame_of_rel F h
  exact hf.2 δ G

theorem core_greatest {f g : Eqns k} (hg : Valid T b g) (hs : Saturated T g)
    (h : points g ⊆ points f) : points g ⊆ core T f := by
  intro x hx
  obtain ⟨z, _, rfl⟩ := hg.1 x hx
  exact (core_iff T f z).mpr fun y hy => h (hs y z hy hx)

#print axioms core_valid
#print axioms core_saturated
#print axioms core_greatest
end
end Positive
