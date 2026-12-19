import PositiveCutsTarget
import PositiveParameterProgress
import FieldJointCode
open scoped TensorProduct
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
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

variable {n m l r : ℕ}
open OAI.NumberTheory.Transcendence.Arith.Local

theorem target_outside {M : IntermediateField ℚ ℂ} [NumberField M] {X : Scheme.{0}}
    {π : X ⟶ Sp M} {e : ProjectiveEmbedding π} {α : M} {q : EqProjective}
    {p : Poly} {Z : Set X} (hq : q.Encodes α e)
    (hcut : ∀ (x : X.pt qbar) (u : Fin e.n → qbar), e.HasCoordinates x u →
      (x.support ∈ Z ↔ p.eval ((π.pt x).toRingHom α) (List.ofFn u) = 0))
    (x : X.pt qbar) (hx : π.pt x = Sp.pt (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)
    (i : Fin e.n) (hi : x.support ∈ (e.patch i).U) (hz : x.support ∉ Z) :
    Outside (inclQbar M α) q p ((e.patch i).ev x) := by
  letI : Algebra M qbar := (IntermediateField.inclusion (nf_le_qbar M)).toRingHom.toAlgebra
  refine ⟨⟨i,ProjectiveEmbedding.patch_ev_self hi⟩,?_,?_⟩
  · have hs : (q.chart i).Holds (algebraMap M qbar α) (List.ofFn ((e.patch i).ev x)) :=
      ((hq.chart i).2 _).mpr ⟨x,hx,hi,rfl⟩
    exact fun t ht => hs.2 t (List.mem_cons_of_mem _ ht)
  · have hn := mt (hcut x _ (standard_coordinates_iff.mpr (ProjectiveEmbedding.rep_patch hi))).mpr hz
    rw [hx, Sp.toRingHom_pt] at hn
    exact hn

#print axioms target_outside
end
end Positive
