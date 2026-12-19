import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import Mathlib.RingTheory.Flat.Basic

/-! Persistence of a specified cohomology class under a flat base change
meeting the closed locus cut out by an ideal containing its annihilator. -/
noncomputable section
namespace Q478.Persistence59
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh TensorProduct
set_option autoImplicit false

/-- Tensor the exact sequence `ann(a) → A → V`, where the second arrow sends
`1` to `a`. Thus every scalar killing the image belongs to the extended ideal. -/
lemma annihilator_le_map {A B : Type} [CommRing A] [CommRing B]
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module A V] [Module B W]
    {σ : A →+* B} {u : V → W} (hu : IsBC σ u) (flat : σ.Flat)
    (a : V) (I : Ideal A) (ha : ∀ r : A, r • a = 0 → r ∈ I) :
    ∀ b : B, b • u a = 0 → b ∈ I.map σ := by
  let := σ.toAlgebra
  have : Module.Flat A B := flat
  let t := (LinearMap.lsmul A V).flip a
  have ex := Module.Flat.lTensor_exact B (LinearMap.exact_subtype_ker_map t)
  have h : IsBC (algebraMap A B) u := hu
  intro b hb
  have hz : t.lTensor B (b ⊗ₜ[A] (1 : A)) = 0 := by
    apply h.equiv.injective
    rw [LinearMap.lTensor_tmul, show t 1 = a from one_smul A a, h.equiv_tmul, hb, map_zero]
  obtain ⟨w, hw⟩ := (ex _).mp hz
  have mem (z : B ⊗[A] LinearMap.ker t) :
      TensorProduct.rid A B ((LinearMap.ker t).subtype.lTensor B z) ∈ I.map σ := by
    induction z with
    | tmul c r =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, Algebra.smul_def]
      exact Ideal.mul_mem_right c _ (Ideal.mem_map_of_mem σ (ha r.val r.property))
    | add x y hx hy =>
      rw [map_add, map_add]
      exact (I.map σ).add_mem hx hy
  have hw' := mem w
  rw [hw, TensorProduct.rid_tmul, one_smul] at hw'
  exact hw'

/-- The actual pullback of `a` is nonzero, in any degree. No finiteness of the
cohomology module, primeness of `I`, or faithful flatness is required. -/
theorem survives {A B : Type} [CommRing A] [CommRing B] {Z : Scheme.{0}}
    [CompactSpace Z] [QuasiSeparatedSpace Z] (f : Z ⟶ Sp A)
    {M : ModSh.{0,0,0} Z.𝒪} (hm : M.QC) (j : ℤ) (a : M.H j) (I : Ideal A)
    (ha : letI := M.scalar f.spSections; ∀ r : A, r • a = 0 → r ∈ I)
    (σ : A →+* B) (flat : σ.Flat) (hit : I.map σ ≠ ⊤) :
    ((pullback.fst f (Sp.map σ)).map𝒪.unitMod M).H j a ≠ 0 := by
  let p := pullback.fst f (Sp.map σ)
  let g := pullback.snd f (Sp.map σ)
  let N := p.map𝒪.pullMod M
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have hu := (QC.flatBC (IsPullback.of_hasPullback f (Sp.map σ)) flat).module
    (p.map𝒪.unitMod M) hm (p.map𝒪.isBC_unitMod M) j
  intro hzero
  apply hit
  apply top_unique
  intro b _
  exact annihilator_le_map hu flat a I ha b (by rw [hzero, smul_zero])

#print axioms annihilator_le_map
#print axioms survives
end Q478.Persistence59
