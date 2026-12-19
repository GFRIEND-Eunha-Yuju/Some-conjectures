import PositiveParameterSearch
import PositiveMatrixLift
import PositiveGeoOpen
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

def OpenTargets (g : Coeff × EqProjective →. Poly) (R : TargetRule)
    (F : IntermediateField ℚ ℂ) (u : Eqns k) (P : Projected qbar (Fin k ⊕ Fin r)) : Prop :=
  ∀ (M : IntermediateField ℚ ℂ) [NumberField M], F ≤ M →
    ∃ (α : M) (c : Coeff) (q : EqProjective), c.Represents α ∧ R M α c r q ∧
      ∃ p ∈ g (c,q), ∃ O : Set (Spec (CommRingCat.of (qbar ⊗[ℤ] U))), IsOpen O ∧
        (∃ y, coordinates T y ∈ points u ∧ chartPoint T y default ∈ O) ∧
        ∀ y, coordinates T y ∈ points u → chartPoint T y default ∈ O →
          ∃ z, Outside (inclQbar M α) q p z ∧
            ∀ x, OrbitChart.Rel (D := D) x y → z ∈ atlasValues T P (RingHom.id qbar) x

theorem parameter_progress (g : Coeff × EqProjective →. Poly) (R : TargetRule)
    (f : ∀ a : ℕ, (Fin a → qbar) → ℕ) (hf : ∀ a coeff, BoundOK K s coeff (f a coeff))
    (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (ha : (fun j => readPoly T.l d (rel j)) = T.P.relation)
    (hq : T.SourceRep (fun j => readPoly T.l d (src j)))
    (u : Eqns k) (hu : Valid T b u)
    (F : IntermediateField ℚ ℂ) [NumberField F] (hn : 0 < n)
    (P : Projected qbar (Fin k ⊕ Fin r))
    (H : Fin m → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
    (C : Fin m → Bool → Fin n → Fin l → Fin l → MvPolynomial (Fin k ⊕ Fin m) qbar)
    (ht : MatrixTest (RingHom.id qbar) P H C) (ho : OpenTargets T g R F u P) :
    ∃ v, points v ⊂ points u ∧ ParameterSearch g R K f d rel src u v := by
  obtain ⟨extra,he⟩ := exists_genField F
  obtain ⟨a,coeff,P',H',C',hinc,hp,hm⟩ := matrix_lift P H C extra ht
  let E := fieldCodeBase K (List.ofFn coeff)
  have hFE : F ≤ E := by
    rw [he, genField_le]
    intro t ht
    exact fieldCodeBase_mem K _ _ (List.mem_ofFn.mpr (hinc t ht))
  have hEM : E ≤ commonField (f a coeff) (n * Module.finrank ℚ E) :=
    lift_le_common E E le_rfl _ _ (Nat.le_mul_of_pos_left _ hn) (hf a coeff).1
      (fun _ _ _ => rfl)
  obtain ⟨α,c,q,hc,hr,p,hg,O,hO,hw,hy⟩ := ho _ (hFE.trans hEM)
  obtain ⟨v,hv,hcut⟩ := cut_of_open T b rel src ha hq P'
    (MvPolynomial.eval₂Hom (Int.castRingHom qbar) coeff) u hu
    (Outside (inclQbar (commonField (f a coeff) (n * Module.finrank ℚ E)) α) q p) O hO hw (by
      intro y h1 h2
      obtain ⟨z,hz,h⟩ := hy y h1 h2
      exact ⟨z,hz,fun x hx => (hp _).mpr (h x hx)⟩)
  exact ⟨v,hv,a,coeff,n,r,α,c,hc,m,l,Projected.encode P',
    fun i => Projected.encode (H' i),C',hm,q,hr,p,hg,hcut⟩

#print axioms parameter_progress
end
end Positive

