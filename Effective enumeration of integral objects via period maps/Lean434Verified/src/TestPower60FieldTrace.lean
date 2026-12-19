import TestKodaira60Push
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Basic.Complex.Basic

/-! Normalized field trace for a finite dominant map of integral schemes. -/
noncomputable section
namespace Q478.Power60.FieldTrace
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 550000

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (π : X ⟶ Sp ℂ) (f : Y ⟶ X) [IsDominant f]

theorem finite_mapFn [IsFinite f] : f.mapFn.Finite := by
  let y := genericPoint Y
  have h : (f.mapOs y).QuasiFinite := f.quasiFiniteAt y
  have k : (Y.toFn y).QuasiFinite := RingHom.quasiFinite_algebraMap.mpr
    (inferInstance : Algebra.QuasiFinite (Y.Os y) Y.Fn)
  have e : f.mapFn.comp (X.toFn (f y)) = (Y.toFn y).comp (f.mapOs y) :=
    RingHom.ext (f.mapFn_toFn y)
  have q : f.mapFn.QuasiFinite := .of_comp (g := X.toFn (f y)) (e.symm ▸ k.comp h)
  let := f.mapFn.toAlgebra
  have : Algebra.QuasiFinite X.Fn Y.Fn := q
  exact Module.Finite.of_quasiFinite (R := X.Fn) (S := Y.Fn)

def tr (z : Y.Fn) : X.Fn :=
  let := f.mapFn.toAlgebra
  π.spFn ((Module.finrank X.Fn Y.Fn : ℂ)⁻¹) * Algebra.trace X.Fn Y.Fn z

lemma tr_add (z w : Y.Fn) : tr π f (z + w) = tr π f z + tr π f w := by
  unfold tr
  simp only [map_add, mul_add]

lemma tr_mul (a : X.Fn) (z : Y.Fn) : tr π f (f.mapFn a * z) = a * tr π f z := by
  let := f.mapFn.toAlgebra
  unfold tr
  dsimp only
  rw [show f.mapFn a * z = a • z from (Algebra.smul_def a z).symm, map_smul,
    smul_eq_mul, mul_left_comm]

lemma tr_base [IsFinite f] (a : X.Fn) : tr π f (f.mapFn a) = a := by
  let := f.mapFn.toAlgebra
  have : Module.Finite X.Fn Y.Fn := finite_mapFn f
  have hp : (Module.finrank X.Fn Y.Fn : ℂ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := X.Fn) (M := Y.Fn)).ne'
  unfold tr
  dsimp only
  rw [show f.mapFn a = algebraMap X.Fn Y.Fn a from rfl, Algebra.trace_algebraMap,
    nsmul_eq_mul, ← mul_assoc, ← map_natCast π.spFn, ← map_mul, inv_mul_cancel₀ hp,
    map_one, one_mul]

/-- The section need only be integral on a finite affine chart; no flatness. -/
private lemma trace_local {A R S K E : Type} [CommRing A] [CommRing R] [CommRing S]
    [Field K] [Field E] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
    [Algebra K E] [Module.Finite K E]
    (σ : R →+* S) (a : R →+* A) (b : S →+* E) (hf : σ.Finite)
    (hc : ∀ r, b (σ r) = algebraMap K E (algebraMap A K (a r))) (s : S) :
    ∃ u : A, algebraMap A K u = Algebra.trace K E (b s) := by
  let := σ.toAlgebra
  let := a.toAlgebra
  let := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let := ((algebraMap A E).comp a).toAlgebra
  have : IsScalarTower A K E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R A E := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite R S := hf
  let g : S →ₐ[R] E := ⟨b, hc⟩
  have h : _root_.IsIntegral R (b s) := (Algebra.IsIntegral.isIntegral (R := R) s).map g
  exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (h.tower_top (A := A)))

lemma tr_local [IsFinite f] (x : X) (hn : IsIntegrallyClosed (X.Os x))
    {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) (a : R →+* X.Os x)
    (b : S →+* Y.Fn) (hf : σ.Finite) (hc : ∀ r, b (σ r) = f.mapFn (X.toFn x (a r))) (s : S) :
    ∃ u : X.Os x, X.toFn x u = tr π f (b s) := by
  let := f.mapFn.toAlgebra
  have : Module.Finite X.Fn Y.Fn := finite_mapFn f
  obtain ⟨u,hu⟩ := trace_local (K := X.Fn) σ a b hf hc s
  refine ⟨π.spOs x ((Module.finrank X.Fn Y.Fn : ℂ)⁻¹) * u, ?_⟩
  rw [map_mul, π.toFn_spOs, ← X.algebraMap_fn x, hu]
  rfl

#print axioms finite_mapFn
#print axioms tr_base
#print axioms tr_local
end Q478.Power60.FieldTrace
