import PositiveSaturatedSeparate
import PositiveCutFormula
open scoped TensorProduct
open MvPolynomial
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


theorem cut_of_open {r : ℕ} {R : Type} [CommRing R]
    (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (rel j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (src j)))
    (P : Projected R (Fin k ⊕ Fin r)) (f : R →+* qbar) (u : Eqns k)
    (hu : Valid T b u) (good : (Fin r → qbar) → Prop)
    (O : Set (Spec (CommRingCat.of (qbar ⊗[ℤ] U)))) (ho : IsOpen O)
    (witness : ∃ y, coordinates T y ∈ points u ∧ chartPoint T y default ∈ O)
    (h : ∀ y, coordinates T y ∈ points u → chartPoint T y default ∈ O →
      ∃ z, good z ∧ ∀ x, OrbitChart.Rel (D := D) x y → z ∈ atlasValues T P f x) :
    ∃ v, points v ⊂ points u ∧ CutFormula d rel src P f u v good := by
  obtain ⟨y,hy,hw⟩ := witness
  obtain ⟨t,ht,hO⟩ := basic_at_point O ho (chartPoint T y) hw
  obtain ⟨q,hq'⟩ := chart_polynomial T t
  have hv (x : Fin k → qbar) : x ∈ points (q :: u) ↔ aeval x q = 0 ∧ x ∈ points u := by
    simp only [points,Set.mem_setOf_eq,List.forall_mem_cons]
  refine ⟨q :: u,⟨fun x hx => ((hv x).mp hx).2,fun hh => ht ?_⟩,?_⟩
  · rw [← hq']
    exact ((hv _).mp (hh hy)).1
  apply (cut_formula_iff T b rel src ha hq P f u _ hu good).mpr
  intro x hx hn
  apply h x hx
  apply hO
  intro he
  exact hn ((hv _).mpr ⟨by rw [hq']; exact he,hx⟩)

#print axioms cut_of_open
end
end Positive
