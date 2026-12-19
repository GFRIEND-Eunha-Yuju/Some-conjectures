import TestTwist58Chi
import Mathlib.LinearAlgebra.TensorProduct.Pi
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module Filter Function Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.QC
open OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 3000000
namespace Q478.Twist58
variable {X Y Z W : Scheme.{0}}

/-! Stalkwise copies of a module under finite flat pull-push. The multiplicity
need only be positive; no equality of stalks on distinct sheets is assumed. -/
open scoped TensorProduct

private lemma copiesAux {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [IsLocalRing A] [Nontrivial B] (σ : R →+* S) (τ : R →+* A) (a : A →+* B) (b : S →+* B)
    (comm : ∀ r, b (σ r) = a (τ r)) (hfin : σ.Finite) (hfl : σ.Flat)
    {M P T L J : Type} [AddCommGroup M] [AddCommGroup P] [AddCommGroup T] [AddCommGroup L]
    [AddCommGroup J] [Module R M] [Module R P] [Module S T] [Module A L] [Module A J]
    (c : P →ₛₗ[σ] T) (hc : Bijective c) {u : M → T} (hu : IsBC σ u)
    {v : M → L} (hv : IsBC τ v) {w : P → J} (hw : IsBC τ w) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (J ≃ₗ[A] (Fin k → L)) := by
  let := σ.toAlgebra
  let := τ.toAlgebra
  let := (a.comp τ).toAlgebra
  have : Module.Finite R S := hfin
  have : Module.Flat R S := hfl
  have : Module.Flat A (A ⊗[R] S) := Module.Flat.baseChange R A S
  have : Module.Finite A (A ⊗[R] S) := by infer_instance
  have : Module.Free A (A ⊗[R] S) := Module.free_of_flat_of_isLocalRing
  let t := Algebra.TensorProduct.productMap (⟨a,fun _ => rfl⟩ : A →ₐ[R] B) (⟨b,comm⟩ : S →ₐ[R] B)
  have : Nontrivial (A ⊗[R] S) := ⟨0,1,fun e => zero_ne_one (α := B) (by simpa using congrArg t e)⟩
  let k := finrank A (A ⊗[R] S)
  let E : (A ⊗[R] S) ≃ₗ[A] (Fin k → A) := (Module.finBasis A _).equivFun
  let := Module.compHom T σ
  have : IsScalarTower R S T := ⟨fun r s t => show (σ r * s) • t = σ r • s • t from mul_smul ..⟩
  let c' : P →ₗ[R] T := ⟨c.toAddMonoidHom,c.map_smulₛₗ⟩
  have hu' : IsBC (algebraMap R S) u := hu
  have hv' : IsBC (algebraMap R A) v := hv
  have hw' : IsBC (algebraMap R A) w := hw
  let e : P ≃ₗ[R] (S ⊗[R] M) := (LinearEquiv.ofBijective c' hc).trans (hu'.equiv.symm.restrictScalars R)
  refine ⟨k, (Module.finrank_pos_iff_of_free ..).mpr inferInstance, ⟨?_⟩⟩
  exact hw'.equiv.symm.trans <| (LinearEquiv.baseChange R A _ _ e).trans <|
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A S M).trans <|
    (TensorProduct.comm A _ _).trans <| (TensorProduct.congr hv'.equiv E).trans <|
      TensorProduct.piScalarRight A A L (Fin k)

variable (f : Y ⟶ X) [IsFinite f] [AlgebraicGeometry.Flat f]
private lemma flatApp {U : X.Opens} (h : IsAffineOpen U) : (f.map𝒪.app U).Flat := by
  have e : f.map𝒪.app U = (Y.secEquiv (f ⁻¹ᵁ U)).toRingHom.comp
      ((f.app U).hom.comp (X.secEquiv U).symm.toRingHom) := by
    exact RingHom.ext fun s => (congrArg (f.map𝒪.app U)
      ((X.secEquiv U).apply_symm_apply s).symm).trans (f.secEquiv_app U _).symm
  have h' : (f.app U).hom.Flat := by
    rw [f.app_eq_appLE]; exact f.flat_appLE h (h.preimage f) _
  rw [e]
  exact ((RingHom.Flat.of_bijective (X.secEquiv U).symm.bijective).comp h').comp
    (.of_bijective (Y.secEquiv _).bijective)

lemma stalkCopies [AlgebraicGeometry.Surjective f] {M : ModSh.{0,0,0} X.𝒪} (hm : M.QC) (x : X) :
    ∃ k : ℕ, 0 < k ∧ Nonempty ((f.map𝒪.pushMod (f.map𝒪.pullMod M)) x ≃ₗ[X.𝒪 x] (Fin k → M x)) := by
  obtain ⟨y,rfl⟩ := f.surjective x
  obtain ⟨U,hU,hy,_⟩ := exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : X.Opens) from trivial)
  let u := f.map𝒪.unitMod M
  have hu : u.IsBC := f.map𝒪.isBC_unitMod M
  have hc := f.map𝒪.isPush_counitMod (f.map𝒪.pullMod M)
  have : IsLocalRing (X.𝒪 (f y)) := inferInstanceAs (IsLocalRing (X.Os (f y)))
  have : Nontrivial (Y.𝒪 y) := inferInstanceAs (Nontrivial (Y.Os y))
  exact copiesAux (f.map𝒪.app U) (X.𝒪.germ U (f y) ⟨hy⟩) (f.map𝒪 y)
    (Y.𝒪.germ (f ⁻¹ᵁ U) y ⟨hy⟩) (fun _ => rfl) (f.finite_map𝒪_app hU) (flatApp f hU)
    _ (hc.bijective_app U) (hm.isBC_appLE hU (hU.preimage f) u le_rfl (fun z _ => hu z))
    (hm.isBC_germ hU _ ⟨hy⟩) (((hu.qc hm).pushMod f).isBC_germ hU _ ⟨hy⟩)

#print axioms stalkCopies
end Q478.Twist58
