import Q474.Geometry.Big
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-! Extend logarithmic minors of arbitrary invertible functions on the interior. -/
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry
open scoped nonZeroDivisors

namespace Q474.Geometry

variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K]
  {π : X ⟶ Sp K} {D : Set X} {n : ℕ} {ι : Type}

theorem generic_off (hc : IsClosed D) (hd : (boundaryIdeal D).IsCartier) :
    genericPoint X ∉ D :=
  (isUnit_boundarySection hc hd).mp
    ((isUnit_iff_ne_zero (a := X.atGen (boundarySection D))).mpr
      (nonZeroDivisors.ne_zero ((cuts_boundary hd).regular hd (genericPoint X))))

theorem boundary_fraction [CompactSpace X] [QuasiSeparatedSpace X]
    (hc : IsClosed D) (hd : (boundaryIdeal D).IsCartier)
    {f : X.Raw} (hf : X.RegOn Dᶜ f) (hu : ∀ y ∉ D, IsUnit (f y)) (x : X) :
    ∃ a b : X.Raw, X.RegAt x a ∧ X.RegAt x b ∧
      (∀ y ∉ D, IsUnit (a y)) ∧ (∀ y ∉ D, IsUnit (b y)) ∧
      X.atGen f = X.atGen a / X.atGen b := by
  have hs := (cuts_boundary hd).reg
  have off (y : X) : y ∈ X.unitOpen (boundarySection D) ↔ y ∉ D :=
    hs.mem_unitOpen.trans (isUnit_boundarySection hc hd)
  have hg := generic_off hc hd
  obtain ⟨m, w, hw, he, _⟩ :=
    (hs.eventually_extend_func (t := f) (fun y hy => hf y ((off y).mp hy))).exists
  obtain ⟨v, hv⟩ := ((boundaryLine D)^m).exists_frame' x
  let a := (v⁻¹).val * w
  let b := (v⁻¹).val * (boundarySection D)^m
  have hb (y : X) (hy : y ∉ D) : IsUnit (b y) :=
    (Pi.isUnit_iff.mp (v⁻¹).isUnit y).mul (((isUnit_boundarySection hc hd).mpr hy).pow m)
  have eq (y : X) (hy : y ∉ D) : a y = b y * f y := by
    dsimp only [a, b, Pi.mul_apply, Pi.pow_apply]
    rw [he y ((off y).mpr hy), mul_assoc]
  refine ⟨a, b, hv.frame_iff'.mp (hw x), hv.frame_iff'.mp ((hs.pow m) x), ?_, hb, ?_⟩
  · intro y hy
    rw [eq y hy]
    exact (hb y hy).mul (hu y hy)
  · have nz : IsUnit (X.atGen b) := hb _ hg
    exact (eq_div_iff nz.ne_zero).mpr ((mul_comm _ _).trans (eq _ hg).symm)

noncomputable local instance logGenericModule (π : X ⟶ Sp K) (D : Set X) :
    Module X.Fn (logCotangent π D (genericPoint X)) :=
  inferInstanceAs (Module (X.Os (genericPoint X)) (logCotangent π D (genericPoint X)))

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem log_form_at (π : X ⟶ Sp K) (D : Set X) (x : X)
    {a : X.Raw} (ha : X.RegAt x a) (hunit : ∀ y ∉ D, IsUnit (a y))
    (hne : X.atGen a ≠ 0) :
    letI := π.spFn.toAlgebra
    ∀ u : Ω[X.Fn⁄K] →ₗ[X.Fn] logCotangent π D (genericPoint X),
    (∀ r, u (KaehlerDifferential.D K X.Fn r) = logCotangent.dx π D (genericPoint X) r) →
    ∃ t : (logCotangent π D).Raw, (logCotangent π D).RegAt x t ∧
      t (genericPoint X) = u (dlog K (X.atGen a)) := by
  let _ := π.spFn.toAlgebra
  intro u hu
  let m : logCotangent.MonoidAt D x :=
    ⟨a x, (LogSch.mem_divisorialSub X Dᶜ ha).mpr (.of_forall hunit)⟩
  obtain ⟨s, hs, he⟩ := (boundaryLog D).exists_regAt m
  have hr : X.RegAt x ((boundaryLog D).raw s) :=
    X.regAt_𝒪.mp (PrelogSh.raw_regAt hs)
  have e : (boundaryLog D).raw s x = a x := by rw [PrelogSh.raw_apply, he]; rfl
  have eg : X.atGen a = X.atGen ((boundaryLog D).raw s) := by
    rw [← ha.toFn, ← hr.toFn, e]
  refine ⟨_, logCotangent.regAt_dlog π D hs, ?_⟩
  have ed : logCotangent.dx π D (genericPoint X) (X.atGen a) =
      X.atGen a • logCotangent.dlog π D (genericPoint X) (s (genericPoint X)) := by
    rw [eg]
    exact logCotangent.dx_α π D (s (genericPoint X))
  rw [dlog, map_smul, hu, ed, inv_smul_smul₀ hne]

theorem unit_log_form_at [CompactSpace X] [QuasiSeparatedSpace X]
    (h : SNCN π D n) {f : X.Raw} (hf : X.RegOn Dᶜ f) (hunit : ∀ y ∉ D, IsUnit (f y))
    (x : X) :
    letI := π.spFn.toAlgebra
    ∀ u : Ω[X.Fn⁄K] →ₗ[X.Fn] logCotangent π D (genericPoint X),
    (∀ r, u (KaehlerDifferential.D K X.Fn r) = logCotangent.dx π D (genericPoint X) r) →
    ∃ t : (logCotangent π D).Raw, (logCotangent π D).RegAt x t ∧
      t (genericPoint X) = u (dlog K (X.atGen f)) := by
  let _ := π.spFn.toAlgebra
  intro u hu
  have hd := h.snc.nc.isCartier
  have hc := h.snc.nc.isClosed
  have hg := generic_off hc hd
  obtain ⟨a, b, ha, hb, hua, hub, eq⟩ := boundary_fraction hc hd hf hunit x
  have na : X.atGen a ≠ 0 := (show IsUnit (X.atGen a) from hua _ hg).ne_zero
  have nb : X.atGen b ≠ 0 := (show IsUnit (X.atGen b) from hub _ hg).ne_zero
  obtain ⟨s, hs, es⟩ := log_form_at π D x ha hua na u hu
  obtain ⟨t, ht, et⟩ := log_form_at π D x hb hub nb u hu
  refine ⟨s - t, ((logCotangent π D).sheets.regAtAddSubgroup x).sub_mem hs ht, ?_⟩
  rw [Pi.sub_apply, es, et, eq, dlog_div K na nb, map_sub]

/-- Every logarithmic minor gives a global determinant section. The same
nonzero scalar compares all their generic values to Kähler determinants. -/
theorem pluckerSections [CompactSpace X] [QuasiSeparatedSpace X]
    (h : SNCN π D n) (f : ι → X.Raw) (hf : ∀ i, X.RegOn Dᶜ (f i))
    (hunit : ∀ i y, y ∉ D → IsUnit (f i y)) :
    letI := π.spFn.toAlgebra
    ∃ (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄K]) (c : X.Fn), c ≠ 0 ∧
      ∀ j : Fin n → ι, ∃ s : X.Raw, (logCotangent π D).detLine.Reg s ∧
        X.atGen s = c * b.det (fun i => dlog K (X.atGen (f (j i)))) := by
  let _ := π.spFn.toAlgebra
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
  refine ⟨b, w b, ?_, fun j => regular_everywhere_iff.mp (fun x => ?_)⟩
  · obtain ⟨z, hz⟩ := h.snc.exists_logChart η (h.dim.rdim η)
    have he : w (KaehlerDifferential.D K X.Fn ∘ z) = (show X.Fn from h.volume η z) :=
      congrArg vol (funext fun i => hu (z i))
    have hd := h.snc.nc.isCartier
    have hn : boundarySection D η ≠ 0 :=
      nonZeroDivisors.ne_zero ((cuts_boundary hd).regular hd η)
    intro heq
    rw [hw, heq, zero_mul] at he
    exact hn ((h.volume_chart hz).symm.eq_zero_iff.mp he.symm)
  · choose t ht he using fun i => unit_log_form_at h (hf (j i)) (hunit (j i)) x u hu
    rw [← hw, regular_iff]
    refine ⟨_, h.logCot.regAt_volume ht, ?_⟩
    exact congrArg vol (funext he)

omit [IsIntegral X] in
/-- Transport bigness to the canonical bundle with reduced boundary. -/
theorem big_logCanonical_of_detLine (h : SNCN π D n)
    (hb : Big (logCotangent π D).detLine) : Big (logCanonical π D) :=
  h.logCanonical_iso.big_iff.mpr hb

end Q474.Geometry
