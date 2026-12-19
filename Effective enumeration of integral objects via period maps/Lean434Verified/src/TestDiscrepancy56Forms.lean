import TestDiscrepancy56Sharp

/-! Naturality of the *SectionFields* lattice of regular top forms, not a new
notion of canonical divisor. The maps below also work for non-smooth stalks. -/
noncomputable section
namespace Q478.Discrepancy56
open AlgebraicGeometry CategoryTheory Set
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 5000
set_option synthInstance.maxHeartbeats 400000

section Differential
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] (d : ℕ)

abbrev Forms (R : Type) [CommRing R] [Algebra ℂ R] (d : ℕ) := ⋀[R]^d Ω[R⁄ℂ]

def act (f : R →ₐ[ℂ] S) : Forms R d → Forms S d := by
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun z ↦
    (f.commutes z).symm)
  exact fun t ↦ exteriorPullback (S := S) d (KaehlerDifferential.map ℂ ℂ R S) t

lemma act_smul (f : R →ₐ[ℂ] S) (r : R) (t : Forms R d) :
    act d f (r • t) = f r • act d f t := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun z ↦
    (f.commutes z).symm)
  unfold act
  rw [map_smul, ← IsScalarTower.algebraMap_smul S r]
  rfl

lemma act_add (f : R →ₐ[ℂ] S) (s t : Forms R d) :
    act d f (s + t) = act d f s + act d f t := by unfold act; rw [map_add]

@[simp] lemma act_zero (f : R →ₐ[ℂ] S) : act d f 0 = 0 := by unfold act; rw [map_zero]

def wedge (v : Fin d → R) : Forms R d := exteriorPower.ιMulti R d (KaehlerDifferential.D ℂ R ∘ v)

lemma act_wedge (f : R →ₐ[ℂ] S) (v : Fin d → R) :
    act d f (wedge d v) = wedge d (f ∘ v) := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun z ↦
    (f.commutes z).symm)
  unfold act wedge exteriorPullback
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change exteriorPower.ιMulti S d (fun i ↦ KaehlerDifferential.map ℂ ℂ R S
    (KaehlerDifferential.D ℂ R (v i))) = _
  simp only [KaehlerDifferential.map_D]
  rfl

lemma forms_induction (P : Forms R d → Prop) (h : ∀ v, P (wedge d v)) (h0 : P 0)
    (hadd : ∀ s t, P s → P t → P (s + t)) (hsmul : ∀ (r : R) t, P t → P (r • t))
    (t : Forms R d) : P t := by
  have ht := exteriorPower.ιMulti_span_of_span R d Ω[R⁄ℂ]
    (KaehlerDifferential.span_range_derivation ℂ R)
  have hm := (show t ∈ (⊤ : Submodule R (Forms R d)) from trivial)
  rw [← ht] at hm
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    choose v hv using fun i ↦ (show ∃ r, KaehlerDifferential.D ℂ R r = w i from hw ⟨i, rfl⟩)
    rw [show w = KaehlerDifferential.D ℂ R ∘ v from (funext hv).symm]
    exact h v
  | zero => exact h0
  | add s t _ _ hs ht => exact hadd _ _ hs ht
  | smul r t _ ht => exact hsmul _ _ ht

lemma act_comp (f : R →ₐ[ℂ] S) (g : S →ₐ[ℂ] T) (t : Forms R d) :
    act d g (act d f t) = act d (g.comp f) t := by
  refine forms_induction d (fun u ↦ act d g (act d f u) = act d (g.comp f) u) ?_ ?_ ?_ ?_ t
  · intro v; rw [act_wedge, act_wedge, act_wedge]; rfl
  · simp
  · intro u v hu hv; rw [act_add, act_add, act_add, hu, hv]
  · intro r u hu; rw [act_smul, act_smul, act_smul, hu]; rfl

lemma act_id (t : Forms R d) : act d (AlgHom.id ℂ R) t = t := by
  refine forms_induction d (fun u ↦ act d (AlgHom.id ℂ R) u = u) ?_ ?_ ?_ ?_ t
  · intro v; rw [act_wedge]; rfl
  · simp
  · intro u v hu hv; rw [act_add, hu, hv]
  · intro r u hu; rw [act_smul, hu]; rfl

/-- A commutative square with the two horizontal isomorphisms identifies the
images of the two maps on forms. No freeness of either module is needed. -/
lemma act_lattice {L : Type} [CommRing L] [Algebra ℂ L]
    (i : R →ₐ[ℂ] T) (j : S →ₐ[ℂ] L) (a : R ≃ₐ[ℂ] S) (b : T ≃ₐ[ℂ] L)
    (sq : ∀ r, b (i r) = j (a r)) (t : Forms T d) :
    (∃ u, act d i u = t) ↔ (∃ v, act d j v = act d b.toAlgHom t) := by
  have hc : b.toAlgHom.comp i = j.comp a.toAlgHom := AlgHom.ext sq
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨act d a.toAlgHom u, by rw [act_comp, act_comp, hc]⟩
  · rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ : ∃ u, act d a.toAlgHom u = v := by
      exact ⟨act d a.symm.toAlgHom v, by rw [act_comp,
        show a.toAlgHom.comp a.symm.toAlgHom = AlgHom.id ℂ S from AlgHom.ext a.apply_symm_apply, act_id]⟩
    have he : act d b.toAlgHom (act d i u) = act d b.toAlgHom t := by
      rw [act_comp, hc, ← act_comp, hu, hv]
    have hf := congrArg (act d b.symm.toAlgHom) he
    simp only [act_comp d b.toAlgHom b.symm.toAlgHom,
      show b.symm.toAlgHom.comp b.toAlgHom = AlgHom.id ℂ T from AlgHom.ext b.symm_apply_apply,
      act_id] at hf
    exact ⟨u, hf⟩
end Differential

#print axioms act_lattice
end Q478.Discrepancy56
