import PositiveRawTargets
import PositiveNormalizationMatrix
import PositiveEnumerateTargets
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
open scoped TensorProduct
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
def NormalizedNode (u : Eqns k) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (r : ℕ)
    (X V N Z : Scheme.{0}) (_ : IsAffine V) (_ : IsAffine N)
    (π : X ⟶ Sp qbar) (_ : LocallyOfFiniteType π)
    (W : X.Opens) (_ : IsCompact (W : Set X))
    (v : Fin r → X.Raw) (_ : ∀ i, X.RegOn W (v i))
    (j : X ⟶ V) (_ : IsOpenImmersion j)
    (i₀ : V ⟶ Sp (qbar ⊗[ℤ] U)) (_ : IsFinite i₀)
    (q : V ⟶ N) (_ : IsFinite q) (_ : Etale q)
    (p : N ⟶ Z) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) (_ : Mono ι)
    (O : Z.Opens) (_ : IsIso (p ∣_ O)),
    i₀ = q ≫ p ≫ ι ∧ Set.range (j ≫ q ≫ p) ⊆ (O : Set Z) ∧
    (j ≫ i₀) ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom = π ∧
    (∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W) ∧
    RawTargets T F u (fun x y => ∃ z : X.pt qbar,
      π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
      (∀ i, z.eval (baseCoords T.l (j ≫ i₀) i) = x i) ∧ ∀ i, z.eval (v i) = y i)

theorem can_normalized_enumeration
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
        NormalizedNode T u),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) b z ∧ ∀ i, Batch.Correct b (z (g i).val) (L i))
          (getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by



  have run := can_enumerate_targets
  eff_intro K _ hK s d w k D _ U A B _ _ _ _ _ T b hi hb hs v p q hv hp hq r Q he hQ progress
  eff_apply run K s d w k D U A B T b hi hb hs v p q hv hp hq r Q he (by
    intro u hu hsat hst hinf
    obtain ⟨F,hF,t,X,V,N,Z,hV,hN,π,hπ,W,hw,v',hv',j,hj,i₀,hi₀,q',hfin,het,p',ι,hι,
      O,hO,hfac,hr,hc,hne,ht⟩ := progress u hu hsat hst hinf
    obtain ⟨P,n,m,H,C,hn,hm,hP⟩ := normalization_matrix T.l T.generate π W hw v' hv'
      j i₀ q' hc hne p' ι hfac O hr
    exact ⟨F,hF,n,1,m,t,P,H,C,hn,hm,targets_of_raw T P hP ht⟩)
  all_goals eff

#print axioms can_normalized_enumeration
end
end Positive
