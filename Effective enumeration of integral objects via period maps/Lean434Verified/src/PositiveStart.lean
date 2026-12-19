import PositiveStartBase
import PositiveStartAlg

open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace Positive
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2300
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
    {d w k m : ℕ} (T : Chart D U A B d w k)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hi : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
    (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin m)) (hv : Q.val = T.l)

include hi hb hv in
theorem start_points_iff (x : Fin k → qbar) :
    x ∈ points (startEqns Q) ↔
      ∃! z : {z : Spec (CommRingCat.of qbar) ⟶ D.U // z ≫ D.p = jointBase K ≫ b},
        (fun i => coord T.u z.val (T.l i)) = x := by
  letI := (startMap K).toAlgebra
  let e := startEquiv T b hi hb
  have he (z : {z : Spec (CommRingCat.of qbar) ⟶ D.U // z ≫ D.p = jointBase K ≫ b}) :
      (fun i => coord T.u z.val (T.l i)) = (fun i => e z (Q.val i)) := by
    rw [hv]
    rfl
  have hh : x ∈ points (startEqns Q) ↔
      ∀ j, MvPolynomial.aeval x (MvPolynomial.map (algebraMap (𝓞 K) qbar) (Q.relation j)) = 0 := by
    constructor
    · exact fun h j => h _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    · intro h p hp
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
      exact h j
  rw [hh, start_relations_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨e.symm φ, ?_, ?_⟩
    · refine (he (e.symm φ)).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hφ
    · intro z hz
      apply e.injective
      rw [Equiv.apply_symm_apply]
      exact start_inj Q qbar ((he z).symm.trans (hz.trans hφ.symm))
  · rintro ⟨z, hz, _⟩
    exact ⟨e z, (he z).symm.trans hz⟩

include hi hb hv in
def startPointsEquiv :
    {z : Spec (CommRingCat.of qbar) ⟶ D.U // z ≫ D.p = jointBase K ≫ b} ≃
      points (startEqns Q) := by
  let f := fun z : {z : Spec (CommRingCat.of qbar) ⟶ D.U // z ≫ D.p = jointBase K ≫ b} =>
    fun i => coord T.u z.val (T.l i)
  have hf : Function.Injective f := by
    intro z z' h
    apply Subtype.ext
    apply coord_inj T.u
    exact T.source_ext (fun i => congrFun h i)
  have hm (z) : f z ∈ points (startEqns Q) :=
    (start_points_iff T b hi hb Q hv _).mpr ⟨z, rfl, fun _ he => hf he⟩
  refine Equiv.ofBijective (fun z => ⟨f z, hm z⟩) ⟨fun _ _ h => hf (congrArg Subtype.val h), ?_⟩
  intro y
  obtain ⟨z, hz, _⟩ := (start_points_iff T b hi hb Q hv _).mp y.property
  exact ⟨z, Subtype.ext hz⟩

#print axioms start_points_iff
#print axioms startPointsEquiv
end
end Positive


