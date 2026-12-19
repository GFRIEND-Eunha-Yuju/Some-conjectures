import DengArcCriterion
import DengPowerEvaluation

/-! # From sheaf tensors to the arc bound

A derivation preserving the local ring at a point defines a regular section
of the dual of the ordinary cotangent sheaf there. We only choose finitely
many coordinate germs, not a global extension of a tangent vector.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ Sp ℂ} [Smooth π]
    {H : X.Line} {m : ℕ}
local notation "η" => genericPoint X

/-- The local regularity test is on functions, rather than an asserted
extension of the generic functional to the cotangent sheaf. -/
theorem regular_derivation_section (hM : (cotangent π).VB) (x : X) :
    letI := π.spFn.toAlgebra
    ∀ (δ : Derivation ℂ X.Fn X.Fn) (v : cotDual hM η),
      (∀ a : X.Fn, v (cotangent.dx π η a) = δ a) →
      (∀ f ∈ X.fnLocal x, δ f ∈ X.fnLocal x) →
      ∃ s : (cotDual hM).Raw, (cotDual hM).RegAt x s ∧ s η = v := by
  let := π.spFn.toAlgebra
  intro δ v hv hδ
  obtain ⟨z,hz⟩ := (π.smoothAt x).exists_chart
  choose a ha ea using fun i => X.exists_regAt (z i)
  obtain rfl : z = fun i => a i x := (funext ea).symm
  have hg := ((hz.eventually a ha).filter_mono (genericPoint_specializes x)).self_of_nhds
  choose b hb using fun i => hδ (X.toFn x (a i x)) (X.toFn_mem ..)
  let w := (cotangent.basis hz).constr (X.Os x) b
  obtain ⟨s,hs,es⟩ := (cotDual hM).exists_regAt (x := x) w
  refine ⟨s,hs,(cotangent.basis hg).ext fun i => ?_⟩
  have hr := X.regAt_𝒪.mp (hM.fp.regAt_ihom_iff.mp hs _ (cotangent.regAt_dx π (ha i)))
  have hw : s x (cotangent.dx π x (a i x)) = b i := by
    rw [es, ← cotangent.basis_apply hz i]
    exact (cotangent.basis hz).constr_basis (X.Os x) b i
  rw [cotangent.basis_apply, hv]
  calc
    _ = X.toFn x (s x (cotangent.dx π x (a i x))) := hr.toFn.symm
    _ = δ (X.toFn x (a i x)) := by rw [hw]; exact hb i
    _ = _ := congrArg δ (ha i).toFn

local instance fn_module (M : ModSh.{0,0,0} X.𝒪) : Module X.Fn (M η) :=
  inferInstanceAs (Module (X.𝒪 η) (M η))

/-- Use every slot separately, so the proof also works for alternating
parts of ordinary tensor powers. -/
theorem arc_big_of_dual_form [IsProjective π] (hM : (cotangent π).VB) (hH : Big H)
    (ψ : ModSh.Multi (fun _ : Fin m => cotDual hM) (H⁻¹).toMod)
    (v : Fin m → cotDual hM η) (hv : ψ η v ≠ 0) :
    letI := π.spFn.toAlgebra
    ∀ e : Derivation ℂ X.Fn X.Fn ≃ₗ[X.Fn] (cotangent π η →ₗ[X.Fn] X.Fn),
      (∀ (d : Derivation ℂ X.Fn X.Fn) (a : X.Fn), e d (cotangent.dx π η a) = d a) → Big (canonical π) := by
  let := π.spFn.toAlgebra
  intro e he
  let ψ' : MultilinearMap X.Fn (fun _ : Fin m => (cotangent π η →ₗ[X.Fn] X.Fn)) X.Fn := ψ η
  let t : MultilinearMap X.Fn (fun _ : Fin m => Derivation ℂ X.Fn X.Fn) X.Fn :=
    ψ'.compLinearMap (fun _ => e.toLinearMap)
  apply arc_big_canonical hH t
  · intro hz
    apply hv
    have ht : t (fun i => e.symm (v i)) = ψ η v := by
      change ψ η (fun i => e (e.symm (v i))) = _
      simp only [LinearEquiv.apply_symm_apply]
    rw [← ht, hz]
    rfl
  · intro x d hd
    choose s hs es using fun i => regular_derivation_section hM x (d i) (e (d i)) (he _) (hd i)
    have hr := (LineBundle.toMod_regAt.mp (ψ.regAt (v := s) hs)).regular
    unfold LineBundle.Regular at hr
    rw [LineBundle.coeff_inv] at hr
    change (H.coeff x)⁻¹ * ψ' (fun i => s i η) ∈ X.fnLocal x at hr
    rw [funext es] at hr
    exact hr

#print axioms regular_derivation_section
#print axioms arc_big_of_dual_form
end Positive.Active.Deng
end
