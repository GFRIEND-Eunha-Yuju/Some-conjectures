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
theorem can_parameter_enumeration (g : Coeff × EqProjective →. Poly) (hg : Partrec g)
    (hex : Excludes g) (R : TargetRule) (hsound : RuleSound R) :
    Can (RuleTask R ⟶ₑ ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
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


      ALL (_ : ∀ B : ∀ a : ℕ, (Fin a → qbar) → ℕ, (∀ a coeff, BoundOK K s coeff (B a coeff)) →
        ∀ u, Valid T b u → Saturated T u → GaloisStable K u → (points u).Infinite →
          ∃ z, points z ⊂ points u ∧ ParameterSearch g R K B d v q u z),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ ∀ i, Batch.Correct b (z (g i).val) (L i))
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by


  have run := semi_parameter_search g hg hex R hsound
  eff_intro test K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ progress
  eff_obtain f hf (alg) := can_bound_choice K s hs
  · eff
  · eff
  eff_apply can_certified_enumeration K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he
    g hex (ParameterSearch g R K f d v q)
    (fun u z _ _ => parameter_sound g R hsound K s f hf d v q u z) (progress f hf)
  all_goals eff

#print axioms can_parameter_enumeration
end
end Positive

