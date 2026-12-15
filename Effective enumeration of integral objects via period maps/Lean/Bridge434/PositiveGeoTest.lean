import PositiveCutValid
import PositiveJointBound
import PositiveBranches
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


open OAI.NumberTheory.Transcendence.Arith.Local OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta
variable {R : Type} [CommRing R] {r n m l : ℕ}

def MatrixTest (f : R →+* qbar)
    (P : Projected R (Fin k ⊕ Fin r))
    (H : Fin m → Projected R (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) R) : Prop :=
  (∀ x i y u v, (H i).Holds f (Sum.elim x (Sum.elim y (Sum.elim u v))) →
    ∑ j, u j * v j = 1) ∧
  (∀ x i y u v y' u' v', (H i).Holds f (Sum.elim x (Sum.elim y (Sum.elim u v))) →
    (H i).Holds f (Sum.elim x (Sum.elim y' (Sum.elim u' v'))) →
    y ≠ y' → ∑ j, u j * v' j = 0) ∧
  (∀ x, ∃ Y : Fin m → qbar, Y ≠ 0 ∧ ∀ i, Y i ≠ 0 → ∀ y, P.Holds f (Sum.elim x y) →
    ∃ u v, (H i).Holds f (Sum.elim x (Sum.elim y (Sum.elim u v))) ∧
    ∃ L : Fin l → qbar, L ≠ 0 ∧ ∀ (s : Bool) j a, (if s then u j else v j) * L a =
      ∑ b, (C i s j a b).eval₂ f (Sum.elim x (fun z => Y z / Y i)) * L b)

def GeoTest (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
    (d : ℕ) (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (g : Coeff × EqProjective →. Poly) (u v : Eqns k) : Prop :=
  ∃ (a : ℕ) (coeff : Fin a → qbar) (N n m l r : ℕ),
    let f := MvPolynomial.eval₂Hom (Int.castRingHom qbar) coeff
    let E := fieldCodeBase K (List.ofFn coeff)
    let M := commonField N (n * Module.finrank ℚ E)
    (NumberField.discr E).natAbs ≤ N ∧
    (∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ x ∈ s, x ∈ (finPlace K ι).asIdeal) ∧
    (∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p, ∀ c, ‖ι (f c)‖ ≤ 1) ∧
    ∃ (P : Projected (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r))
      (H : Fin m → Projected (MvPolynomial (Fin a) ℤ) (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin m → Bool → Fin n → Fin l → Fin l →
        MvPolynomial (Fin k ⊕ Fin m) (MvPolynomial (Fin a) ℤ)),
      MatrixTest f P H C ∧ ∃ (α : M) (c : Coeff) (q : EqProjective),
        AdmissibleTarget M α c q r ∧ ∃ p ∈ g (c,q),
          CutFormula d rel src P f u v (Outside (IntermediateField.inclusion (nf_le_qbar M) α) q p)

theorem geo_valid (hb : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
    (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (rel j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (src j)))
    (g : Coeff × EqProjective →. Poly) (hg : Excludes g)
    (u v : Eqns k) (hu : Valid T b u) (sub : points v ⊂ points u)
    (ht : GeoTest K s d rel src g u v) : Valid T b v := by
  obtain ⟨a,coeff,N,n,m,l,r,hd,hs,hint,P,H,C,⟨diag,orth,cover⟩,α,c,q,ht,p,hp,cut⟩ := ht
  exact cut_valid T b _ (positive_coeff_field K coeff) hint P H C
    (fun x => diag (coordinates T x)) (fun x => orth (coordinates T x))
    (fun x => cover (coordinates T x)) (fieldCodeBase_incl K _) hb hd hs
    g hg α c q ht p hp hu sub.1 rel src ha hq cut

#print axioms geo_valid
end
end Positive
