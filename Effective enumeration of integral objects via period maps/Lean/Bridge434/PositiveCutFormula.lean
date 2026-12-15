import PositiveArrowCode
import PositiveApplyOutside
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

open OAI.NumberTheory.EffectiveVojta
variable {r : ℕ} {R : Type} [CommRing R]

def CutFormula (d : ℕ) (a : Fin w → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
    (P : Projected R (Fin k ⊕ Fin r)) (f : R →+* qbar) (u v : Eqns k)
    (good : (Fin r → qbar) → Prop) : Prop :=
  ∀ y ∈ points u, y ∉ points v → ∃ z, good z ∧
    AllSources (d := d) a q y (fun x => P.Holds f (Sum.elim x z))

theorem cut_formula_iff (a : Fin w → ZeroJoin.Code) (q : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (a j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (q j)))
    (P : Projected R (Fin k ⊕ Fin r)) (f : R →+* qbar) (u v : Eqns k)
    (hu : Valid T b u) (good : (Fin r → qbar) → Prop) :
    CutFormula d a q P f u v good ↔
      ∀ y, coordinates T y ∈ points u → coordinates T y ∉ points v →
        ∃ z, good z ∧ ∀ x, OrbitChart.Rel (D := D) x y → z ∈ atlasValues T P f x := by
  constructor
  · intro h y hy hv
    obtain ⟨z,hz,hh⟩ := h _ hy hv
    exact ⟨z,hz,(all_sources_iff T a q ha hq y (fun x => P.Holds f (Sum.elim x z))).mp hh⟩
  intro h y hy hv
  obtain ⟨x,_,rfl⟩ := hu.1 _ hy
  obtain ⟨z,hz,hh⟩ := h x hy hv
  exact ⟨z,hz,(all_sources_iff T a q ha hq x (fun t => P.Holds f (Sum.elim t z))).mpr hh⟩

#print axioms cut_formula_iff
end
end Positive
