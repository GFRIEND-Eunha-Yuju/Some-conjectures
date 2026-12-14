import Q474.Geometry.LogOperators
import Q474.Geometry.DifferentialBasis

/-! A global logarithmic torus volume with its exact stalk evaluations. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

namespace Q474.Geometry

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  {π : X ⟶ Sp K} {D : Set X} {n : ℕ}
attribute [local instance] logGenericModule

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem full_log_det {F : Type} [Field F] [Algebra K F]
    (b : Module.Basis (Fin n) F Ω[F⁄K]) (x : Fin n → F)
    (hx : ∀ i, x i ≠ 0) (hgen : IntermediateField.adjoin K (Set.range x) = ⊤) :
    b.det (fun j => dlog K (x j)) ≠ 0 := by
  let v := fun i => dlog K (x i)
  obtain ⟨j, hj⟩ := exists_dlog_det b x hx hgen
  have hinj : Function.Injective j := by
    intro l m e
    by_contra h
    exact hj (b.det.map_eq_zero_of_eq (v ∘ j) (congrArg v e) h)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hinj)
  change b.det (v ∘ σ) ≠ 0 at hj
  change b.det v ≠ 0
  intro h
  apply hj
  rw [b.det.map_perm, h, smul_zero]

open logCotangent in
theorem exists_torus_volume [CompactSpace X] [QuasiSeparatedSpace X]
    (h : SNCN π D n) (f : Fin n → X.Raw)
    (hf : ∀ i, X.RegOn Dᶜ (f i)) (hunit : ∀ i y, y ∉ D → IsUnit (f i y)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
    ∃ s : X.Raw, (logCotangent π D).detLine.Reg s ∧ X.atGen s ≠ 0 ∧
      ∀ (x : X) (a b : Fin n → MonoidAt D x),
        (∀ j, X.toFn x (α D x (a j)) ≠ 0) →
        (∀ j, X.toFn x (α D x (b j)) ≠ 0) →
        (∀ j, X.atGen (f j) = X.toFn x (α D x (a j)) / X.toFn x (α D x (b j))) →
        s x = h.logCot.volume x
          (fun j => logCotangent.dlog π D x (a j) - logCotangent.dlog π D x (b j)) := by
  let _ := π.spFn.toAlgebra
  intro hgen
  let η := genericPoint X
  let _ := (π.spOs η).toAlgebra
  have hh (a : K) : logCotangent.dx π D η (π.spOs η a) = 0 := by
    have e := π.comp_spCoord (𝟙 _) a
    rw [Category.comp_id] at e
    rw [← logCotangent.inclusion_dx]
    rw [π.spOs_apply, e, π.rawMap_apply, cotangent.dx_rel, map_zero]
  obtain ⟨u, hu⟩ : ∃ u : Ω[X.Fn⁄K] →ₗ[X.Fn] logCotangent π D η,
      ∀ r, u (KaehlerDifferential.D K X.Fn r) = logCotangent.dx π D η r :=
    Diff.exists_ofKaehler (A := K) (B := X.Os η)
      (E := (logCotangent.family π D).diff.stalk η) hh
  obtain ⟨b, _, _, _⟩ := h.dim.genericVolume_det
  let vol : (logCotangent π D η) [⋀^Fin n]→ₗ[X.Fn] X.Fn := h.logCot.volume η
  let w := vol.compLinearMap u
  have hw (z : Fin n → Ω[X.Fn⁄K]) : w z = w b * b.det z :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b w) z
  have hw₀ : w b ≠ 0 := by
    obtain ⟨z, hz⟩ := h.snc.exists_logChart η (h.dim.rdim η)
    have he : w (KaehlerDifferential.D K X.Fn ∘ z) = (show X.Fn from h.volume η z) :=
      congrArg vol (funext fun i => hu (z i))
    have hd := h.snc.nc.isCartier
    have hn : boundarySection D η ≠ 0 :=
      nonZeroDivisors.ne_zero ((cuts_boundary hd).regular hd η)
    intro heq
    rw [hw, heq, zero_mul] at he
    exact hn ((h.volume_chart hz).symm.eq_zero_iff.mp he.symm)
  let z := fun j => OAI.NumberTheory.Vojta.Geometry.dlog K (X.atGen (f j))
  have allreg (x : X) : (logCotangent π D).detLine.Regular x (w z) := by
    rw [regular_iff]
    choose t ht he using fun i => unit_log_form_at h (hf i) (hunit i) x u hu
    exact ⟨_, h.logCot.regAt_volume ht, congrArg vol (funext he)⟩
  obtain ⟨s, hs, he⟩ := regular_everywhere_iff.mp allreg
  refine ⟨s, hs, ?_, fun x a b ha hb eq =>
    stalk_volume_eq_of_generic h x a b ha hb (fun i => X.atGen (f i)) eq s (hs x) u hu he⟩
  have hg := generic_off h.snc.nc.isClosed h.snc.nc.isCartier
  rw [he, hw]
  exact mul_ne_zero hw₀ (full_log_det b (fun i => X.atGen (f i))
    (fun i => (show IsUnit (X.atGen (f i)) from hunit i _ hg).ne_zero) hgen)

end Q474.Geometry
