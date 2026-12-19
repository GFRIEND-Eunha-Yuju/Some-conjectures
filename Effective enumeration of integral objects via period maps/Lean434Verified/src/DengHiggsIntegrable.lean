import DengWeightHiggsChange
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.GroupTheory.Perm.Sign

/-! # Integrability of the zero-weight Higgs field on analytic stalks

The most recent arrow contributes the first logarithmic slot, as in
`Chain.κ` in DengHiggsIteration. We contract these slots against local
logarithmic tangent directions, without identifying an analytic stalk with
an algebraic one. In degree `k` the frame is that of the piece with Hodge
index `p₀ - k`; a finite chain may be padded with zero arrows. The analytic
input is `HiggsNear` in each grade, including the vector-uniform growth bound.
Pointwise commutation is imposed only on the punctured open. The resulting
operator factors uniquely through the symmetric power of local directions.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng.Integrable
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

section Graded

variable {R I : Type*} [CommRing R] {E : ℕ → Type*}
  [∀ k, AddCommGroup (E k)] [∀ k, Module R (E k)]
  (θ : ∀ k, I → E k →ₗ[R] E (k + 1))

/-- `E k` is the piece `k` steps below the initial one. Unlike a power of an
endomorphism, every arrow may have a different source and target. -/
def iter : (n : ℕ) → (Fin n → I) → E 0 →ₗ[R] E n
  | 0, _ => LinearMap.id
  | k + 1, v => (θ k (v 0)).comp (iter k (Fin.tail v))

variable (comm : ∀ k i j, (θ (k + 1) i).comp (θ k j) = (θ (k + 1) j).comp (θ k i))

include comm in
private theorem iter_adjacent (n : ℕ) (i : Fin n) (v : Fin (n + 1) → I) :
    iter θ (n + 1) (v ∘ Equiv.swap i.castSucc i.succ) = iter θ (n + 1) v := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      let τ := Equiv.swap (0 : Fin (n + 2)) (0 : Fin (n + 1)).succ
      have ht : Fin.tail (Fin.tail (v ∘ τ)) = Fin.tail (Fin.tail v) := by
        funext j
        change v (τ j.succ.succ) = v j.succ.succ
        rw [show τ j.succ.succ = j.succ.succ from
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            ((Fin.succ_injective _).ne (Fin.succ_ne_zero j))]
      have h₀ : (v ∘ τ) 0 = Fin.tail v 0 := by
        change v (τ 0) = v (0 : Fin (n + 1)).succ
        rw [show τ 0 = _ from Equiv.swap_apply_left _ _]
      have h₁ : Fin.tail (v ∘ τ) 0 = v 0 := by
        change v (τ (0 : Fin (n + 1)).succ) = v 0
        rw [show τ (0 : Fin (n + 1)).succ = 0 from Equiv.swap_apply_right _ _]
      change iter θ (n + 2) (v ∘ τ) = _
      rw [iter, iter, iter, iter, h₀, h₁, ht, ← LinearMap.comp_assoc,
        ← LinearMap.comp_assoc, comm]
    | succ j =>
      rw [Fin.castSucc_succ]
      let τ := Equiv.swap j.castSucc.succ j.succ.succ
      have h₀ : (v ∘ τ) 0 = v 0 := congrArg v (Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm)
      have ht : Fin.tail (v ∘ τ) = Fin.tail v ∘ Equiv.swap j.castSucc j.succ := by
        funext a
        exact congrArg v ((Fin.succ_injective _).map_swap j.castSucc j.succ a).symm
      change iter θ (n + 2) (v ∘ τ) = _
      conv_rhs => rw [iter]
      rw [iter, h₀, ht, ih]

include comm in
/-- Integrability in consecutive degrees gives invariance under the full symmetric group. -/
theorem iter_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → I) :
    iter θ n (v ∘ σ) = iter θ n v := by
  cases n with
  | zero => rfl
  | succ n =>
    have hs : σ ∈ Submonoid.closure (Set.range fun i : Fin n ↦
        Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    revert v
    induction hs using Submonoid.closure_induction with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact iter_adjacent θ comm n i
    | one => intro v; rfl
    | mul σ τ _ _ hσ hτ =>
      intro v
      exact (hτ (v ∘ σ)).trans (hσ v)

include comm in
/-- Arbitrary local directions commute across a change of degree. The two
scalar coefficients can be interchanged over the base ring, even at the boundary. -/
theorem combination_comm [Fintype I] (k : ℕ) (c d : I → R) :
    (∑ i, c i • θ (k + 1) i).comp (∑ j, d j • θ k j) =
    (∑ j, d j • θ (k + 1) j).comp (∑ i, c i • θ k i) := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm]
  exact congrArg (fun z ↦ c i • d j • z) (LinearMap.congr_fun (comm k i j) x)

variable {T : Type*} [AddCommGroup T] [Module R T]
  (B : ∀ k, T →ₗ[R] E k →ₗ[R] E (k + 1))

/-- The iterated contraction is multilinear in the directions. No commutation
assumption is needed for this part. -/
def iterMultilinear (n : ℕ) : MultilinearMap R (fun _ : Fin n ↦ T) (E 0 →ₗ[R] E n) where
  toFun := iter (E := E) (fun k ↦ ⇑(B k)) n
  map_update_add' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro dec v i a b
    rw [Subsingleton.elim dec d]
    clear dec
    unfold d
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        simp only [iter, Function.update_self, Fin.tail_update_zero, map_add, LinearMap.add_comp]
      | succ i =>
        simp only [iter, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ,
          ih, LinearMap.comp_add]
  map_update_smul' := by
    let d : DecidableEq (Fin n) := inferInstance
    intro dec v i r a
    rw [Subsingleton.elim dec d]
    clear dec
    unfold d
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      cases i using Fin.cases with
      | zero =>
        simp only [iter, Function.update_self, Fin.tail_update_zero, map_smul, LinearMap.smul_comp]
      | succ i =>
        simp only [iter, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ,
          ih, LinearMap.comp_smul]

end Graded

section Descent

variable {R : Type} [CommRing R] {T M : Type*} [AddCommMonoid T] [Module R T]
  [AddCommMonoid M] [Module R M] {n : ℕ} (f : MultilinearMap R (fun _ : Fin n ↦ T) M)
  (hs : ∀ (σ : Equiv.Perm (Fin n)) v, f (v ∘ σ) = f v)

include hs in
private theorem kills_relations : addConGen (SymmetricPower.Rel R (Fin n) T) ≤
    AddCon.ker (PiTensorProduct.lift f).toAddMonoidHom := by
  intro x y h
  change PiTensorProduct.lift f x = PiTensorProduct.lift f y
  induction h with
  | of x y h =>
    cases h with
    | perm e v =>
      rw [PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod]
      exact (hs e v).symm
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]

/-- Descend through the actual symmetric-power congruence, without averaging. -/
def symmetricLift : Sym[R]^n T →ₗ[R] M where
  __ := AddCon.lift _ (PiTensorProduct.lift f).toAddMonoidHom (kills_relations f hs)
  map_smul' r x := by
    refine AddCon.induction_on x ?_
    intro t
    exact map_smul (PiTensorProduct.lift f) r t

@[simp] theorem symmetricLift_tprod (v : Fin n → T) :
    symmetricLift f hs (SymmetricPower.tprod R v) = f v :=
  PiTensorProduct.lift.tprod (φ := f) v

end Descent

section Analytic

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {I : Type*} {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
  {V : ℕ → OffOn D U → Type*}
  [∀ k p, SeminormedAddCommGroup (V k p)] [∀ k p, NormedSpace ℂ (V k p)]
  {m : ∀ k (p : OffOn D U), (ι k → ℂ) →ₗ[ℂ] V k p}
  {A : ∀ k, I → OffOn D U → (ι k → ℂ) →ₗ[ℂ] (ι (k + 1) → ℂ)}
  (hD : IsClosed D) (hA : ∀ k i, HiggsNear (m k) (m (k + 1)) y (A k i))
  (flat : ∀ k i j p, (A (k + 1) i p).comp (A k j p) = (A (k + 1) j p).comp (A k i p))

include flat in
/-- Pointwise integrability off the divisor is sufficient; commutation on the
extended modules is a conclusion, not a hypothesis. -/
theorem weightHiggs_iter_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → I) :
    iter (E := fun k ↦ ↥(weightStalk (m k) y))
      (fun k i ↦ weightHiggs hD (hA k i)) n (v ∘ σ) =
    iter (E := fun k ↦ ↥(weightStalk (m k) y)) (fun k i ↦ weightHiggs hD (hA k i)) n v := by
  refine iter_perm _ (fun k i j ↦ ?_) n σ v
  exact weightHiggs_comm hD (hA k j) (hA (k + 1) i) (hA k i) (hA (k + 1) j)
    (Eventually.of_forall (flat k i j))

variable [Fintype I]

/-- Contraction in the chosen logarithmic coframe, defined using the actual
holomorphic combination on the punctured open, not just a formal linear sum. -/
def direction (k : ℕ) : (I → HolOs y) →ₗ[HolOs y]
    ↥(weightStalk (m k) y) →ₗ[HolOs y] ↥(weightStalk (m (k + 1)) y) where
  toFun c := weightHiggs hD (HiggsNear.combination (hA k) c)
  map_add' c d := by
    rw [weightHiggs_combination hD (hA k) (c + d), weightHiggs_combination hD (hA k) c,
      weightHiggs_combination hD (hA k) d]
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a c := by
    rw [weightHiggs_combination hD (hA k) (a • c), weightHiggs_combination hD (hA k) c]
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- Iterated contraction acting on zero-weight germs in every degree. -/
def contractions (n : ℕ) : MultilinearMap (HolOs y) (fun _ : Fin n ↦ I → HolOs y)
    (↥(weightStalk (m 0) y) →ₗ[HolOs y] ↥(weightStalk (m n) y)) :=
  iterMultilinear (E := fun k ↦ ↥(weightStalk (m k) y)) (direction hD hA) n

include flat in
/-- The directions themselves may have nonconstant holomorphic germ coefficients. -/
theorem contractions_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : Fin n → I → HolOs y) :
    contractions hD hA n (v ∘ σ) = contractions hD hA n v := by
  refine weightHiggs_iter_perm hD (fun k c ↦ HiggsNear.combination (hA k) c) ?_ n σ v
  intro k c d p
  exact combination_comm (E := fun k ↦ ι k → ℂ) (fun k i ↦ A k i p)
    (fun k i j ↦ flat k i j p) k (fun i ↦ (c i).rep p.val.val) (fun i ↦ (d i).rep p.val.val)

/-- The symmetric power is on tangent **directions**. The value is an actual
`HolOs y`-linear operator between different graded zero-weight stalks. -/
def symmetricAction (n : ℕ) : Sym[HolOs y]^n (I → HolOs y) →ₗ[HolOs y]
    ↥(weightStalk (m 0) y) →ₗ[HolOs y] ↥(weightStalk (m n) y) :=
  symmetricLift (M := ↥(weightStalk (m 0) y) →ₗ[HolOs y] ↥(weightStalk (m n) y))
    (contractions hD hA n) (contractions_perm hD hA flat n)

/-- On every decomposable input, the factorization recovers the original ordered
composition of maps induced by the punctured coefficients. -/
theorem symmetricAction_tprod (n : ℕ) (v : Fin n → I → HolOs y) :
    symmetricAction hD hA flat n (SymmetricPower.tprod (HolOs y) v) =
      iter (E := fun k ↦ ↥(weightStalk (m k) y))
        (fun k c ↦ weightHiggs hD (HiggsNear.combination (hA k) c)) n v :=
  symmetricLift_tprod (contractions hD hA n) (contractions_perm hD hA flat n) v

/-- The newest slot contracts the actual tensor-valued zero-weight Higgs arrow
applied to the previous iterate, in the order of `Chain.step`. -/
theorem symmetricAction_succ [DecidableEq I] (k : ℕ) (v : Fin (k + 1) → I → HolOs y)
    (x : weightStalk (m 0) y) :
    symmetricAction hD hA flat (k + 1) (SymmetricPower.tprod (HolOs y) v) x =
      ∑ i, v 0 i • TensorProduct.piScalarRight (HolOs y) (HolOs y)
        ↥(weightStalk (m (k + 1)) y) I (weightHiggsTensor hD (hA k)
          (symmetricAction hD hA flat k (SymmetricPower.tprod (HolOs y) (Fin.tail v)) x)) i := by
  rw [symmetricAction_tprod, symmetricAction_tprod, iter, weightHiggs_combination hD (hA k) (v 0)]
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightHiggsTensor_component hD (hA k)]

/-- Uniqueness follows from spanning by pure symmetric tensors; no choice of a basis
of the zero-weight stalks and no division by `n!` are involved. -/
theorem symmetricAction_unique (n : ℕ)
    (F : Sym[HolOs y]^n (I → HolOs y) →ₗ[HolOs y]
      ↥(weightStalk (m 0) y) →ₗ[HolOs y] ↥(weightStalk (m n) y))
    (hF : ∀ v, F (SymmetricPower.tprod (HolOs y) v) = contractions hD hA n v) :
    F = symmetricAction hD hA flat n := by
  refine LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top (HolOs y) (Fin n)
    (I → HolOs y)) ?_
  intro v
  exact (hF v).trans (symmetricAction_tprod hD hA flat n v).symm

end Analytic

#print axioms weightHiggs_iter_perm
#print axioms contractions_perm
#print axioms symmetricAction_tprod
#print axioms symmetricAction_succ
#print axioms symmetricAction_unique
end Positive.Active.Deng.Integrable
