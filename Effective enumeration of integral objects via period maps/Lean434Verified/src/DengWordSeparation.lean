import DengWordRead

/-! # Ordered words separate all residue tests of the cotangent tensor power

The powers are right-associated and include the tensor unit. The argument
uses finite freeness of the differential factor alone. There is no symmetry
assumption, even at the last nonzero iterate.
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
section Pair
variable {R U W V : Type} [CommRing R] [AddCommGroup U] [Module R U]
  [AddCommGroup W] [Module R W] [AddCommGroup V] [Module ℂ V] {σ : R →+* ℂ}

def right (a : U →ₛₗ[σ] V) : (W →ₛₗ[σ] ℂ) →ₗ[ℂ] ((U ⊗[R] W) →ₛₗ[σ] V) where
  toFun := pair a
  map_add' := by
    intro d e
    refine LinearMap.ext fun z ↦ ?_
    induction z with
    | tmul u w => rw [LinearMap.add_apply,pair_tmul,pair_tmul,pair_tmul,LinearMap.add_apply,add_smul]
    | add z t hz ht => rw [map_add,map_add,hz,ht]
  map_smul' := by
    intro c d
    refine LinearMap.ext fun z ↦ ?_
    induction z with
    | tmul u w => rw [RingHom.id_apply,LinearMap.smul_apply,pair_tmul,pair_tmul,LinearMap.smul_apply,smul_eq_mul,mul_smul]
    | add z t hz ht => rw [map_add,map_add,hz,ht]

private theorem decompose {ι : Type} [Fintype ι] (b : Basis ι R U) (f : (U ⊗[R] W) →ₛₗ[σ] ℂ) :
    f = ∑ i, pair (σ.toSemilinearMap.comp (b.coord i)) (f.comp (TensorProduct.mk R U W (b i))) := by
  refine LinearMap.ext fun z ↦ ?_
  induction z with
  | tmul u w =>
    conv => lhs; rw [← b.sum_repr u, TensorProduct.sum_tmul,map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul',map_smulₛₗ,pair_tmul,smul_eq_mul,smul_eq_mul,mul_comm]
    rfl
  | add z t hz ht => rw [map_add,map_add,hz,ht]
end Pair

variable {X : Scheme.{0}} {M E L : ModSh.{0,0,0} X.𝒪} {x : X} {σ : X.𝒪 x →+* ℂ}
    {T V : Type} [AddCommGroup V] [Module ℂ V]
    (d : T → M x →ₛₗ[σ] ℂ) (hd : Function.Surjective d) (hM : M.VB)
include hd hM

/-- Testing every ordered list is equivalent to testing every functional.
In degree zero the empty list generates the dual of the unit. -/
theorem word_ext {k : ℕ} (f : (power M k x →ₛₗ[σ] ℂ) →ₗ[ℂ] V)
    (h : ∀ s : List T, ∀ he : s.length = k,
      f (he ▸ word d s) = 0) (e : power M k x →ₛₗ[σ] ℂ) : f e = 0 := by
  induction k with
  | zero =>
    have he : e = e (1 : X.𝒪 x) • word d [] := by
      refine LinearMap.ext fun z ↦ ?_
      change X.𝒪 x at z
      change e z = e (1 : X.𝒪 x) * σ z
      have eq := e.map_smulₛₗ (z : X.𝒪 x) (1 : X.𝒪 x)
      change e ((z : X.𝒪 x) * (1 : X.𝒪 x)) = σ z * e (1 : X.𝒪 x) at eq
      rw [mul_one,mul_comm] at eq
      exact eq
    rw [he,map_smul,show f (word d []) = 0 from h [] rfl,smul_zero]
  | succ k ih =>
    obtain ⟨ι,_,U,hU,hb⟩ := hM x
    let := Fintype.ofFinite ι
    obtain ⟨_,_,h'⟩ := ModSh.freeOn_iff_basis.mp hb
    obtain ⟨b,_⟩ := h' x (mem_of_mem_nhds hU)
    change (M x ⊗[X.𝒪 x] power M k x) →ₛₗ[σ] ℂ at e
    rw [decompose b e,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨u,hu⟩ := hd (σ.toSemilinearMap.comp (b.coord i))
    rw [← hu]
    refine ih (f.comp (right (d u))) ?_ _
    intro s hs
    subst k
    exact h (u::s) rfl

/-- Vanishing of all products on the actual initial vector implies
vanishing against every tensor functional, not only pure tensors. -/
theorem κ_ext (A : T → Module.End ℂ V) (C : Chain M E) (a : ∀ k, C.piece k x →ₛₗ[σ] V)
    (h : ∀ k, k < C.p₀ → ∀ u w, pair (a (k+1)) (d u) (C.θ k x w) = A u (a k w))
    (i : L.Hom E) (w : L x) {k : ℕ} (hk : k ≤ C.p₀)
    (hz : ∀ s : List T, s.length = k → (s.map A).prod (a 0 (i x w)) = 0)
    (e : power M k x →ₛₗ[σ] ℂ) : pair (a k) e (C.κ i k x w) = 0 := by
  let ev : (power M k x →ₛₗ[σ] ℂ) →ₗ[ℂ] V :=
    { toFun := fun e ↦ right (a k) e (C.κ i k x w)
      map_add' := fun e f ↦ by rw [map_add,LinearMap.add_apply]
      map_smul' := fun c e ↦ by rw [map_smul,LinearMap.smul_apply]; rfl }
  refine word_ext d hd hM ev ?_ e
  intro s he
  subst k
  exact (κ_word d A C a h i w s hk).trans (hz s rfl)
end Positive.Active.Deng.WordRead
end
