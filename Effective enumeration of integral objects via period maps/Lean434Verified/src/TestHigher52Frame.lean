import TestHigher52Cramer

/-! The normalized columns are actual elements of the pulled-back bundle.
They are killed by the pulled-back map, not just by a residue-field map. -/
noncomputable section
open Function Module OAI.NumberTheory.Transcendence
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 650000
variable {R A V W P Q : Type} [CommRing R] [CommRing A]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module A W]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module A Q]
    {r : ℕ} {σ : R →+* A} {i : V → W} {j : P → Q}

/-- Evaluation of an original covector after extension of scalars. -/
def evBC (h : IsBC σ i) (g : Dual R V) : Dual A W :=
  h.lift ((IsBC.ringHom σ).linearMap.comp g)

@[simp] theorem evBC_apply (h : IsBC σ i) (g : Dual R V) (x : V) :
    evBC h g (i x) = σ (g x) := h.lift_apply _ _

theorem realize [Free R V] [Module.Finite R V] (h : IsBC σ i)
    (f : Dual R V →ₛₗ[σ] A) : ∃ w : W, ∀ g : Dual R V, evBC h g w = f g := by
  classical
  let b := Free.chooseBasis R V
  refine ⟨∑ a, (f (b.dualBasis a)) • i (b a),fun g ↦ ?_⟩
  have hg := congrArg f (b.dualBasis.sum_repr g)
  simp only [map_sum,LinearMap.map_smulₛₗ,Basis.dualBasis_repr,smul_eq_mul] at hg
  rw [← hg,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul,evBC_apply,smul_eq_mul,mul_comm]

theorem evBC_ext [Free R P] [Module.Finite R P] (h : IsBC σ j) (w : Q)
    (hw : ∀ g : Dual R P, evBC h g w = 0) : w = 0 := by
  classical
  let b := Free.chooseBasis R P
  have he (a) : (h.basis b).dualBasis a = evBC h (b.dualBasis a) := by
    apply (h.basis b).ext
    intro k
    rw [Basis.dualBasis_apply_self,IsBC.basis_apply,evBC_apply,Basis.dualBasis_apply_self]
    split <;> simp
  apply (h.basis b).repr.injective
  ext a
  rw [← Basis.dualBasis_apply,he,hw,map_zero,Finsupp.zero_apply]

theorem killed [Free R P] [Module.Finite R P] (h : IsBC σ i) (h' : IsBC σ j)
    (θ : V →ₗ[R] P) (θ' : W →ₗ[A] Q) (he : ∀ x, θ' (i x) = j (θ x))
    (w : W) (hw : ∀ g : Dual R P, evBC h (g.comp θ) w = 0) : θ' w = 0 := by
  apply evBC_ext h'
  intro g
  have hc : (evBC h' g).comp θ' = evBC h (g.comp θ) := by
    apply h.ext
    intro x
    rw [LinearMap.comp_apply,he,evBC_apply,evBC_apply,LinearMap.comp_apply]
  exact (DFunLike.congr_fun hc w).trans (hw g)

/-- Split frames of the normalized determinant are killed in the full
pullback of the Higgs target, even over points of rank drop. -/
theorem frame [Free R V] [Module.Finite R V] [Free R P] [Module.Finite R P]
    [IsDomain A] [IsLocalRing A] (h : IsBC σ i) (h' : IsBC σ j)
    (θ : V →ₗ[R] P) (θ' : W →ₗ[A] Q) (hθ : ∀ x, θ' (i x) = j (θ x))
    (q : Dual R (Wedge R r V) →ₛₗ[σ] A) (hu : ∃ w, IsUnit (q w))
    (v : Fin r → V) (hv : ∀ k, θ (v k) = 0) (c : A) (hc : c ≠ 0)
    (he : ∀ ℓ : Fin r → Dual R V, c * q (minor ℓ) =
      (Matrix.of fun k l ↦ σ (ℓ l (v k))).det) :
    ∃ (ℓ : Fin r → Dual R V) (w : Fin r → W), IsUnit (q (minor ℓ)) ∧
      (∀ k l, evBC h (ℓ l) (w k) = if k = l then 1 else 0) ∧
      (∀ k, θ' (w k) = 0) ∧
      ∀ g : Fin r → Dual R V, q (minor g) = q (minor ℓ) *
        (Matrix.of fun k l ↦ evBC h (g l) (w k)).det := by
  obtain ⟨ℓ,hd⟩ := unit_minor q hu
  obtain ⟨F,hF,hz,hm⟩ := split_minor q v c hc he ℓ hd
  choose w hw using fun k ↦ realize h (F k)
  refine ⟨ℓ,w,hd,fun k l ↦ (hw _ _).trans (hF k l),?_,?_⟩
  · intro k
    apply killed h h' θ θ' hθ
    intro g
    rw [hw]
    exact hz _ (fun l ↦ by rw [LinearMap.comp_apply,hv,map_zero]) k
  · intro g
    simp only [hw]
    exact hm g

#print axioms frame
end Positive.Active.Deng.Higher52
end
