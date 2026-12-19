import DengBlockRead

/-! # Reading ordered words of the algebraic Higgs iterate

The tested map is `Chain.κ` itself, with the tensor unit in order zero.
The head of the word acts last. No symmetry of the operators, splitting of a
kernel, or choice of local trivializations is used.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000
namespace Positive.Active.Deng.WordRead
open Higgs

section Tensor
variable {R U W V : Type} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module ℂ V] {σ : R →+* ℂ}

/-- No norm or topology on the target of a reading is required. -/
def pair (a : U →ₛₗ[σ] V) (d : W →ₛₗ[σ] ℂ) : (U ⊗[R] W) →ₛₗ[σ] V :=
  (TensorProduct.rid ℂ V).toLinearMap.comp (TensorProduct.map a d)

theorem pair_tmul (a : U →ₛₗ[σ] V) (d : W →ₛₗ[σ] ℂ) (u : U) (w : W) :
    pair a d (u ⊗ₜ[R] w) = d w • a u := by
  change (TensorProduct.rid ℂ V) (TensorProduct.map a d (u ⊗ₜ[R] w)) = _
  rw [TensorProduct.map_tmul,TensorProduct.rid_tmul]

variable {N : Type} [AddCommGroup N] [Module R N]
theorem pair_assoc (a : U →ₛₗ[σ] V) (d : W →ₛₗ[σ] ℂ) (e : N →ₛₗ[σ] ℂ)
    (v : U ⊗[R] W) (n : N) :
    pair a (pair d e) (TensorProduct.assoc R U W N (v ⊗ₜ[R] n)) =
      e n • pair a d v := by
  induction v with
  | tmul u w => rw [TensorProduct.assoc_tmul,pair_tmul,pair_tmul,pair_tmul,smul_eq_mul,mul_smul]
  | add u w hu hw => rw [TensorProduct.add_tmul,map_add,map_add,hu,hw,map_add,smul_add]
end Tensor

variable {X : Scheme.{0}} {M E L : ModSh.{0,0,0} X.𝒪} {x : X} {σ : X.𝒪 x →+* ℂ}
    {T V : Type} [AddCommGroup V] [Module ℂ V]
    (d : T → M x →ₛₗ[σ] ℂ) (A : T → Module.End ℂ V)

def word : (s : List T) → power M s.length x →ₛₗ[σ] ℂ
  | [] => σ.toSemilinearMap
  | u :: s => pair (d u) (word s)

section Chain
variable (C : Chain M E) (a : ∀ k, C.piece k x →ₛₗ[σ] V)

theorem step (k : ℕ) (u : T) (t : power M k x →ₛₗ[σ] ℂ)
    (h : ∀ w, pair (a (k+1)) (d u) (C.θ k x w) = A u (a k w))
    (z : (C.piece k).tensor (power M k) x) :
    pair (a (k+1)) (pair (d u) t) (C.step k x z) = A u (pair (a k) t z) := by
  change C.piece k x ⊗[X.𝒪 x] power M k x at z
  induction z with
  | tmul w v =>
    change pair _ _ (TensorProduct.assoc (X.𝒪 x) (C.piece (k+1) x) (M x) (power M k x)
      (TensorProduct.map (C.θ k x) LinearMap.id (w ⊗ₜ[X.𝒪 x] v))) = _
    rw [TensorProduct.map_tmul,LinearMap.id_apply,pair_assoc,h,pair_tmul,map_smul]
  | add w v hw hv => rw [map_add,map_add,hw,hv,map_add,map_add]

theorem κ_word (h : ∀ k, k < C.p₀ → ∀ u w, pair (a (k+1)) (d u) (C.θ k x w) = A u (a k w))
    (i : L.Hom E) (w : L x) (s : List T) (hs : s.length ≤ C.p₀) :
    pair (a s.length) (word d s) (C.κ i s.length x w) = (s.map A).prod (a 0 (i x w)) := by
  induction s with
  | nil =>
    change pair (a 0) σ.toSemilinearMap (i x w ⊗ₜ[X.𝒪 x] (1 : X.𝒪 x)) = a 0 (i x w)
    rw [pair_tmul]
    change σ 1 • _ = _
    rw [map_one,one_smul]
  | cons u s ih =>
    change pair (a (s.length+1)) (pair (d u) (word d s))
      (C.step s.length x (C.κ i s.length x w)) = A u ((s.map A).prod (a 0 (i x w)))
    rw [step d A C a _ _ _ (h _ hs u), ih (Nat.le_of_lt hs)]
end Chain

section Blocks
variable [IsIntegral X] {l : ℕ}
  (P : Fin (l+2) → ModSh.{0,0,0} X.𝒪) (hP : ∀ j, (P j).VB)
  (θ : ∀ j : Fin (l+1), (P j.succ).Hom ((P j.castSucc).tensor M))
  (b : ∀ j, P j x →ₛₗ[σ] V)
local notation "C₀" => Chain.ofGrading (gradingOfBlocks P hP θ)

theorem readings (comm : ∀ (j : Fin (l+1)) u w,
    pair (b j.castSucc) (d u) (θ j x w) = A u (b j.succ w))
    (Q : ∀ B : ModSh.{0,0,0} X.𝒪, (B x →ₛₗ[σ] V) → Prop) (hq : ∀ j, Q _ (b j)) :
    ∃ a : ∀ k, (C₀).piece k x →ₛₗ[σ] V, a 0 = b (Fin.last (l+1)) ∧
      (∀ k, Q _ (a k)) ∧ ∀ k, k < (C₀).p₀ → ∀ u w,
        pair (a (k+1)) (d u) ((C₀).θ k x w) = A u (a k w) := by
  induction l with
  | zero =>
    let a : ∀ k, (Chain.ofGrading (gradingOfBlocks P hP θ)).piece k x →ₛₗ[σ] V
      | 0 => b 1
      | 1 => b 0
      | _+2 => b 0
    refine ⟨a,rfl,fun k ↦ ?_,fun k hk ↦ ?_⟩
    · cases k with
      | zero => exact hq 1
      | succ k => cases k <;> exact hq 0
    · change k < 1 at hk
      have he : k = 0 := by omega
      subst k
      exact comm 0
  | succ l ih =>
    obtain ⟨a,ha,qa,ca⟩ := ih (fun j ↦ P j.castSucc) (fun j ↦ hP j.castSucc)
      (fun j ↦ θ j.castSucc) (fun j ↦ b j.castSucc) (fun j ↦ comm j.castSucc) (fun j ↦ hq j.castSucc)
    let c : ∀ k, (Chain.ofGrading (gradingOfBlocks P hP θ)).piece k x →ₛₗ[σ] V
      | 0 => b (Fin.last (l+2))
      | k+1 => a k
    refine ⟨c,rfl,fun k ↦ ?_,fun k hk ↦ ?_⟩
    · cases k with
      | zero => exact hq (Fin.last (l+2))
      | succ k => exact qa k
    · cases k with
      | zero =>
        intro u w
        change pair (a 0) (d u) (θ (Fin.last (l+1)) x w) = _
        rw [ha]
        exact comm (Fin.last (l+1)) u w
      | succ k => exact ca k (Nat.lt_of_succ_lt_succ hk)
end Blocks
end Positive.Active.Deng.WordRead
end
