import GenusCartan40
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Complex scalar action on low Godement representatives

Use the same scalar action on cohomology as `ModSh.scalar`. In degree zero
multiplication is pointwise; in degree one it is the map on germs induced by
that pointwise operation. No scalar action on a bare germ is postulated.
-/

noncomputable section
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
namespace Positive.Godement42

variable {S : Site.{0}} {R : RingSh.{0} S} (M : ModSh.{0,0,0} R)
  (α : ℂ →+* R.Sections) (c : ℂ)

/-- Scalar multiplication of a discontinuous primitive, evaluated at a point. -/
theorem d0_smul_apply (t : M.Raw) (p : S.pt) :
    (M.smulEnd (α c)).ab.d0 t p = α c p () • t p := rfl

/-- Scalar multiplication of a 1-cochain acts by applying the stalk maps
inside the germ, not by treating the germ as a stalk of the original module. -/
theorem d1_smul_apply (z : M.ab.D1) (p : S.pt) :
    (M.smulEnd (α c)).ab.d1 z p =
      Site.G.map (fun q (v : M q) ↦ α c q () • v) (z p) := rfl

/-- The discontinuous coboundary commutes with multiplication. -/
theorem δ0_smul (t : M.Raw) :
    M.ab.δ0 (fun p ↦ α c p () • t p) = (M.smulEnd (α c)).ab.d1 (M.ab.δ0 t) :=
  (M.smulEnd (α c)).ab.δ0_d0 t

/-- The pointwise form also transports a primitive defined only on an open
set: it does not require an equality of cochains away from that set. -/
theorem δ0_smul_at {t : M.Raw} {z : M.ab.D1} {p : S.pt} (h : M.ab.δ0 t p = z p) :
    M.ab.δ0 (fun q ↦ α c q () • t q) p = (M.smulEnd (α c)).ab.d1 z p := by
  rw [δ0_smul M α c, d1_smul_apply, h, d1_smul_apply]

/-- Multiplication takes closed representatives to closed representatives. -/
theorem δ1_smul_eq_zero {z : M.ab.D1} (hz : M.ab.δ1 z = 0) :
    M.ab.δ1 ((M.smulEnd (α c)).ab.d1 z) = 0 := by
  rw [AbSh.Hom.δ1_d1, hz, map_zero]

/-- On a closed representative the induced map computes the given scalar
multiplication on the actual first cohomology group. -/
theorem clLow_smul {z : M.ab.D1} (hz : M.ab.δ1 z = 0) :
    letI := M.scalar α
    M.ab.clLow ((M.smulEnd (α c)).ab.d1 z) = c • M.ab.clLow z :=
  ((M.smulEnd (α c)).ab.H_clLow hz).symm.trans (M.smulEnd_H α c 1 _)

/-! `A.sky.D0` and `A.sky.sky.D0` are definitionally `A.D1` and `A.D2`.
Writing them as degree zero of the iterated skies lets typeclass search use
the library's scalar actions without adding any global instances. -/

theorem d0_smul (t : M.ab.D0) :
    letI := M.scalar α
    (M.smulEnd (α c)).ab.d0 t = c • t := rfl

theorem d1_smul (z : M.ab.sky.D0) :
    letI := M.scalar α
    (M.smulEnd (α c)).ab.d1 z = c • z := rfl

/-- Linear differential on the space of discontinuous 1-cochains. -/
def δ1Linear :
    letI := M.scalar α
    M.ab.sky.D0 →ₗ[ℂ] M.ab.sky.sky.D0 :=
  letI := M.scalar α
  { M.ab.δ1 with map_smul' := fun a z ↦ (M.smulEnd (α a)).ab.δ1_d1 z }

/-- Coboundary into the subspace of 1-cocycles. -/
def δ0Linear :
    letI := M.scalar α
    M.ab.D0 →ₗ[ℂ] (δ1Linear M α).ker :=
  letI := M.scalar α
  let d : M.ab.D0 →ₗ[ℂ] M.ab.sky.D0 :=
    { M.ab.δ0 with map_smul' := fun a t ↦ δ0_smul M α a t }
  d.codRestrict (δ1Linear M α).ker (fun t ↦ M.ab.δ1_δ0 t)

/-- The class map is linear on cocycles, not asserted to be linear on
arbitrary cochains. Its target is the genuine sheaf cohomology. -/
def clLowLinear :
    letI := M.scalar α
    (δ1Linear M α).ker →ₗ[ℂ] M.H 1 :=
  letI := M.scalar α
  { toFun := fun z ↦ M.ab.clLow z.val
    map_add' := fun z w ↦ AbSh.clLow_add (A := M.ab) (z := z.val) (z' := w.val)
      z.property w.property
    map_smul' := fun a z ↦ clLow_smul M α a (z := z.val) z.property }

theorem δ0Linear_apply (t : M.ab.D0) :
    (δ0Linear M α t).val = M.ab.δ0 t := rfl

theorem clLowLinear_apply :
    letI := M.scalar α
    ∀ z : (δ1Linear M α).ker, clLowLinear M α z = M.ab.clLow z.val := fun _ ↦ rfl

/-- The linear sequence is exact at the cocycles. -/
theorem exact_δ0Linear_clLowLinear :
    Function.Exact (δ0Linear M α) (clLowLinear M α) := by
  intro z
  rw [clLowLinear_apply, AbSh.clLow_eq_zero (A := M.ab) (z := z.val) z.property]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, Subtype.ext ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, rfl⟩

/-- Every first cohomology class admits a closed Godement representative. -/
theorem clLowLinear_surjective : Function.Surjective (clLowLinear M α) := by
  intro x
  obtain ⟨z, hz, hx⟩ := AbSh.clLow_surj (A := M.ab) x
  exact ⟨⟨z, hz⟩, hx⟩

end Positive.Godement42
