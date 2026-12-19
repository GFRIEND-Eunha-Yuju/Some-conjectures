import DengWordBaseChange

/-! # Simultaneous comparison on an entire open set

The block used at a fixed order must be independent of the point. Otherwise
the vanishing of its readings need not detect the algebraic morphism.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000
namespace Positive.Active.Deng.WordRead
open Higgs
variable {X : Scheme.{0}} [IsIntegral X] {M : ModSh.{0,0,0} X.𝒪}
    {I V : Type} [AddCommGroup V] [Module ℂ V]
    {x : I → X} {σ : ∀ p, X.𝒪 (x p) →+* ℂ} {T : I → Type}
    (d : ∀ p, T p → M (x p) →ₛₗ[σ p] ℂ) (A : ∀ p, T p → Module.End ℂ V)
    {l : ℕ} (P : Fin (l+2) → ModSh.{0,0,0} X.𝒪) (hP : ∀ j, (P j).VB)
    (θ : ∀ j : Fin (l+1), (P j.succ).Hom ((P j.castSucc).tensor M))
    (b : ∀ j p, P j (x p) →ₛₗ[σ p] V)
    (comm : ∀ (j : Fin (l+1)) p u w,
      pair (b j.castSucc p) (d p u) (θ j (x p) w) = A p u (b j.succ p w))
local notation "C₀" => Chain.ofGrading (gradingOfBlocks P hP θ)
include comm

theorem family (Q : ∀ B : ModSh.{0,0,0} X.𝒪, (∀ p, B (x p) →ₛₗ[σ p] V) → Prop)
    (hq : ∀ j, Q _ (b j)) :
    ∃ a : ∀ k p, (C₀).piece k (x p) →ₛₗ[σ p] V, a 0 = b (Fin.last (l+1)) ∧
      (∀ k, Q _ (a k)) ∧ ∀ k, k < (C₀).p₀ → ∀ p u w,
        pair (a (k+1) p) (d p u) ((C₀).θ k (x p) w) = A p u (a k p w) := by
  induction l with
  | zero =>
    let a : ∀ k p, (Chain.ofGrading (gradingOfBlocks P hP θ)).piece k (x p) →ₛₗ[σ p] V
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
    let c : ∀ k p, (Chain.ofGrading (gradingOfBlocks P hP θ)).piece k (x p) →ₛₗ[σ p] V
      | 0 => b (Fin.last (l+2))
      | k+1 => a k
    refine ⟨c,rfl,fun k ↦ ?_,fun k hk ↦ ?_⟩
    · cases k with
      | zero => exact hq (Fin.last (l+2))
      | succ k => exact qa k
    · cases k with
      | zero =>
        intro p u w
        change pair (a 0 p) (d p u) (θ (Fin.last (l+1)) (x p) w) = _
        rw [ha]
        exact comm (Fin.last (l+1)) p u w
      | succ k => exact ca k (Nat.lt_of_succ_lt_succ hk)
/-- Test the actual morphism, not its symmetrization or a subquotient.
`detect` is needed only on the individual blocks, not on any Higgs kernel. -/
theorem κ_iff (hd : ∀ p, Function.Surjective (d p)) (hM : M.VB) {L : X.Line}
    (i : L.toMod.Hom (P (Fin.last (l+1)))) (k : ℕ) (hk : k ≤ (C₀).p₀)
    (detect : ∀ j (f : L.toMod.Hom ((P j).tensor (power M k))),
      (∀ p (e : power M k (x p) →ₛₗ[σ p] ℂ), pair (b j p) e (f (x p) (1 : X.𝒪 (x p))) = 0) → f = 0) :
    (C₀).κ i k = 0 ↔ ∀ p (s : List (T p)), s.length = k →
      (s.map (A p)).prod (b (Fin.last (l+1)) p (i (x p) (1 : X.𝒪 (x p)))) = 0 := by
  let Q := fun (B : ModSh.{0,0,0} X.𝒪) (c : ∀ p, B (x p) →ₛₗ[σ p] V) ↦
    ∀ f : L.toMod.Hom (B.tensor (power M k)),
      (∀ p (e : power M k (x p) →ₛₗ[σ p] ℂ), pair (c p) e (f (x p) (1 : X.𝒪 (x p))) = 0) → f = 0
  obtain ⟨a,ha,qa,ca⟩ := family d A P hP θ b comm Q detect
  rw [← ha]
  constructor
  · rintro hz p s rfl
    refine (κ_word (d p) (A p) C₀ (fun j ↦ a j p) (fun j hj ↦ ca j hj p) i (1 : X.𝒪 (x p)) s hk).symm.trans ?_
    rw [hz,ModSh.Hom.zero_stalk,LinearMap.zero_apply,map_zero]
  · intro hz
    apply qa k
    intro p e
    exact κ_ext (d p) (hd p) hM (A p) C₀ (fun j ↦ a j p) (fun j hj ↦ ca j hj p) i
      (1 : X.𝒪 (x p)) hk (hz p) e
end Positive.Active.Deng.WordRead
end
