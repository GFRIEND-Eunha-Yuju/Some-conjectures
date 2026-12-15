import PositiveSectionTest
import PositiveGeometricEnumerate
import PositiveGeometricTargets
import PositiveSectionEnumerate
import PositiveOpenEnumerate
import PositiveConnectedRule
import PositiveParameterProgress
import PositiveParameterEnumerate
import PositiveParameterSearch
import PositiveCertified
import PositiveGeoTest
import PositiveGaloisTestEff
import PositiveCoreEff
import PositiveBranchesEff
import PositiveBranches
import PositiveTerminal
import PositiveStartValid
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

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
variable {r : ℕ}
def DominantTargets (F : IntermediateField ℚ ℂ) (u : Eqns k)
    (P : Projected qbar (Fin k ⊕ Fin r)) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
    ∃ (X : Scheme.{0}) (π : X ⟶ Sp M) (_ : IsProper π) (_ : Smooth π) (_ : IsIntegral X)
      (_ : GeometricallyIrreducible π) (e : ProjectiveEmbedding π) (he : e.n = r),
      0 < topologicalKrullDim X ∧ HasSection π ∧ DominatesOffClosed T u P e he

theorem can_enumerate_targets
    :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT s : List (𝓞 K), INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K) (_ : ∃ a ∈ s, a ≠ 0),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ



      ALL (_ : ∀ u, Valid T b u → Saturated T u → GaloisStable K u → (points u).Infinite →
        ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (n m l t : ℕ)
          (P : Projected qbar (Fin k ⊕ Fin t))
          (H : Fin m → Projected qbar (Fin k ⊕ Fin t ⊕ Fin n ⊕ Fin n))
          (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar),
          0 < n ∧ MatrixTest (RingHom.id qbar) P H C ∧ DominantTargets T F u P),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ ∀ i, Batch.Correct b (z (g i).val) (L i))
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by



  have run := can_dominant_enumeration SectionTest section_test_sound
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ progress
  eff_apply run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he (by
    intro u hu hsat hst hinf
    obtain ⟨F,hF,n,m,l,t,P,H,C,hn,ht,ho⟩ := progress u hu hsat hst hinf
    refine ⟨F,hF,n,m,l,t,P,H,C,hn,ht,?_⟩
    intro M hM hFM
    obtain ⟨X,π,hp',hs',hi',hg,e,he',hd,hsec,hdom⟩ := ho M hFM
    exact ⟨X,π,hp',hs',hi',hg,e,he',hd,hsec,hdom,
      fun α c q hc hq' => (section_test_iff hc hq' e.n).mpr hsec⟩)
  all_goals first | eff_apply section_test_task | eff

#print axioms can_enumerate_targets
end
end Positive

