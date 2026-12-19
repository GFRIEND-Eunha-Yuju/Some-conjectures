import PositiveNormalizationWitness
import PositiveSaturatedTensor
import PositiveGeoTest
open scoped TensorProduct
open Q478.External MvPolynomial OAI.NumberTheory.Transcendence
namespace Positive
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable {U A B : Type} [CommRing U] [CommRing A] [CommRing B]
  [Algebra (qbar ⊗[ℤ] U) B] [Algebra A B] {k r : ℕ}

def FiberData (l : Fin k → U)
    (W : (Fin k → qbar) → (Fin r → qbar) → (B →+* qbar) → Prop) (A : Type)
    [CommRing A] [Algebra A B] : Prop :=
  (∃ x y φ, W x y φ) ∧
  (∀ x y φ, W x y φ → ∃ z : U →+* qbar, x = (fun j => z (l j)) ∧
    φ.comp (algebraMap (qbar ⊗[ℤ] U) B) = tensorEval z) ∧
  ∀ x y φ y' ψ, W x y φ → W x y' ψ → y ≠ y' →
    φ.comp (algebraMap A B) = ψ.comp (algebraMap A B) ∧ φ ≠ ψ

theorem tensor_matrix [Module.Finite (qbar ⊗[ℤ] U) B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]
    (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (W : (Fin k → qbar) → (Fin r → qbar) → (B →+* qbar) → Prop)
    (hw : FiberData l W A)
    (P : Projected qbar (Fin k ⊕ Fin r))
    (hp : ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔ ∃ φ, W x y φ)
    (hh : ∀ (n : ℕ) (v : Bool → Fin n → B),
      ∃ H : Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n), ∀ x y u w,
        H.Holds (RingHom.id qbar) (Sum.elim x (Sum.elim y (Sum.elim u w))) ↔
        ∃ φ, W x y φ ∧ u = (fun j => φ (v true j)) ∧ w = (fun j => φ (v false j))) :
    ∃ (n m : ℕ) (H : Fin 1 → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin 1 → Bool → Fin n → Fin m → Fin m → MvPolynomial (Fin k ⊕ Fin 1) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C := by
  obtain ⟨n,m,v,L,C,h⟩ := normalization_witness (qbar ⊗[ℤ] U) A B
  obtain ⟨H,hH⟩ := hh n v
  choose p he using fun s j a b => tensor_poly l hl (C s j a b)
  refine ⟨n,m,fun _ => H,fun _ s j a b => rename Sum.inl (p s j a b),?_,?_,?_,?_⟩
  · obtain ⟨x,y,φ,_⟩ := hw.1
    by_contra! hn
    have hz := (h qbar φ).2.2.1
    have hn' : n = 0 := by omega
    subst n
    simp at hz
  · intro x i y u w hu
    obtain ⟨φ,_,rfl,rfl⟩ := (hH x y u w).mp hu
    exact (h qbar φ).2.2.1
  · intro x i y u w y' u' w' hu hu' hne
    obtain ⟨φ,hφ,rfl,rfl⟩ := (hH x y u w).mp hu
    obtain ⟨ψ,hψ,rfl,rfl⟩ := (hH x y' u' w').mp hu'
    obtain ⟨ha,hb⟩ := hw.2.2 x y φ y' ψ hφ hψ hne
    exact (h qbar φ).2.2.2 ψ ha hb
  intro x
  refine ⟨fun _ => 1,fun heq => one_ne_zero (congrFun heq 0),?_⟩
  intro i _ y hy
  obtain ⟨φ,hφ⟩ := (hp x y).mp hy
  refine ⟨_,_,(hH x y _ _).mpr ⟨φ,hφ,rfl,rfl⟩,_,(h qbar φ).1,?_⟩
  obtain ⟨z,rfl,hz⟩ := hw.2.1 x y φ hφ
  intro s j a
  have hs : (if s then φ (v true j) else φ (v false j)) = φ (v s j) := by cases s <;> rfl
  rw [hs,(h qbar φ).2.1]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [eval₂_rename]
  exact (DFunLike.congr_fun hz (C s j a b)).trans (he s j a b z).symm

#print axioms tensor_matrix
end
end Positive
