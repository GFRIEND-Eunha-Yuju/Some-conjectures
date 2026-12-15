import PositiveProjectedRaw
import PositiveTensorMatrix
import PositiveTensorLift
import PositiveAffineNormalization
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped TensorProduct
namespace Positive
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false
variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B]
  [Algebra (qbar ⊗[ℤ] U) B] [Algebra A B] {k r : ℕ}

theorem raw_matrix [Module.Finite (qbar ⊗[ℤ] U) B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]
    (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    {X : Scheme.{0}} (π : X ⟶ Sp qbar) [LocallyOfFiniteType π]
    (W : X.Opens) (hw : IsCompact (W : Set X))
    (a : Fin k → X.Raw) (b : Fin r → X.Raw)
    (ha : ∀ i, X.RegOn W (a i)) (hb : ∀ i, X.RegOn W (b i))
    (f : X ⟶ Sp B)
    (hne : ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W)
    (hbase : ∀ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) → z.support ∈ W →
      ∃ x : U →+* qbar, (∀ i, z.eval (a i) = x (l i)) ∧
        (f.pt z).toRingHom.comp (algebraMap (qbar ⊗[ℤ] U) B) = tensorEval x)
    (hfib : ∀ z z' : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) →
      π.pt z' = Sp.pt (RingHom.id qbar) → z.support ∈ W → z'.support ∈ W →
      (∀ i, z.eval (a i) = z'.eval (a i)) →
      (f.pt z).toRingHom.comp (algebraMap A B) = (f.pt z').toRingHom.comp (algebraMap A B) ∧
      ((f.pt z).toRingHom = (f.pt z').toRingHom → ∀ j, z.eval (b j) = z'.eval (b j))) :
    ∃ (P : Projected qbar (Fin k ⊕ Fin r)) (n m : ℕ)
      (H : Fin 1 → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin 1 → Bool → Fin n → Fin m → Fin m → MvPolynomial (Fin k ⊕ Fin 1) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C ∧
      ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔
        ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
          (∀ i, z.eval (a i) = x i) ∧ ∀ j, z.eval (b j) = y j := by
  obtain ⟨P,hP⟩ := projected_raw π W hw a b ha hb
  let R := fun (x : Fin k → qbar) (y : Fin r → qbar) (φ : B →+* qbar) =>
    ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
      (∀ i, z.eval (a i) = x i) ∧ (∀ j, z.eval (b j) = y j) ∧ (f.pt z).toRingHom = φ
  have hd : FiberData l R A := by
    refine ⟨?_,?_,?_⟩
    · obtain ⟨z,hz,hu⟩ := hne
      exact ⟨_,_,_,z,hz,hu,fun _ => rfl,fun _ => rfl,rfl⟩
    · rintro x y _ ⟨z,hz,hu,hx,_,rfl⟩
      obtain ⟨t,ht,he⟩ := hbase z hz hu
      exact ⟨t,funext fun i => (hx i).symm.trans (ht i),he⟩
    rintro x y _ y' _ ⟨z,hz,hu,hx,hy,rfl⟩ ⟨z',hz',hu',hx',hy',rfl⟩ hne'
    obtain ⟨h1,h2⟩ := hfib z z' hz hz' hu hu' (fun i => (hx i).trans (hx' i).symm)
    exact ⟨h1,fun he => hne' (funext fun j => (hy j).symm.trans ((h2 he j).trans (hy' j)))⟩
  have hp : ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔ ∃ φ, R x y φ := by
    intro x y
    rw [hP]
    constructor
    · rintro ⟨z,hz,hu,hx,hy⟩
      exact ⟨_,z,hz,hu,hx,hy,rfl⟩
    rintro ⟨_,z,hz,hu,hx,hy,_⟩
    exact ⟨z,hz,hu,hx,hy⟩
  suffices ∃ (n m : ℕ) (H : Fin 1 → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin 1 → Bool → Fin n → Fin m → Fin m → MvPolynomial (Fin k ⊕ Fin 1) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C by
    obtain ⟨n,m,H,C,hn,ht⟩ := this
    exact ⟨P,n,m,H,C,hn,ht,hP⟩
  apply tensor_matrix l hl R hd P hp
  intro n v
  obtain ⟨H,hH⟩ := projected_raw_witness π W hw a b ha hb f v
  refine ⟨H,fun x y u w => ?_⟩
  rw [hH]
  constructor
  · rintro ⟨z,hz,hu,hx,hy,h1,h2⟩
    exact ⟨_,⟨z,hz,hu,hx,hy,rfl⟩,(funext h1).symm,(funext h2).symm⟩
  rintro ⟨_,⟨z,hz,hu,hx,hy,rfl⟩,rfl,rfl⟩
  exact ⟨z,hz,hu,hx,hy,fun _ => rfl,fun _ => rfl⟩

#print axioms raw_matrix
end
end Positive
