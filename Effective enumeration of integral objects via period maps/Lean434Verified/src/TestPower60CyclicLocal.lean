import TestPower60Cyclic
import TestPower60FermatBasis
import OAI.NumberTheory.Transcendence.Geo.Point.Params
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! In a frame `u` the root scheme is the pullback of `z ↦ z^m` on the affine
line by the function `u⁻ᵐ s`. The test scheme need not be affine or reduced. -/
noncomputable section
namespace Q478.Power60.Cyclic
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X Y T : Scheme.{0}} {M : X.Line} {m : ℕ} {s : X.Raw}

/-- Affine line over the integers. -/
abbrev A1 := (SFT.Params Unit ℤ).X

def z : A1.Raw := SFT.Params.x ℤ ()

def classify {a : X.Raw} (ha : X.RegOn Set.univ a) : X ⟶ A1 :=
  SFT.Params.lift (specZIsTerminal.from X) (fun _ ↦ a) (fun _ ↦ ha)

lemma classify_z {a : X.Raw} (ha : X.RegOn Set.univ a) : (classify ha).rawMap z = a :=
  SFT.Params.rawMap_lift _ _ _ ()

lemma line_ext {f g : T ⟶ A1} (h : f.rawMap z = g.rawMap z) : f = g :=
  SFT.Params.hom_ext (specZIsTerminal.hom_ext _ _) (fun _ ↦ h)

/-- The affine power morphism, on the nose on coordinate rings. -/
def power (m : ℕ) : A1 ⟶ A1 :=
  Sp.map (MvPolynomial.expand m : MvPolynomial Unit ℤ →ₐ[ℤ] _).toRingHom

lemma power_z (m : ℕ) : (power m).rawMap z = z ^ m := by
  unfold power z SFT.Params.x
  rw [Sp.rawMap_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.expand_X, map_pow]

lemma power_cover (hm : 0 < m) : IsFinite (power m) ∧ Flat (power m) ∧ Surjective (power m) := by
  let A := MvPolynomial Unit ℤ
  let φ := (MvPolynomial.expand m : A →ₐ[ℤ] A).toRingHom
  obtain ⟨hf, hff⟩ := Fermat.finite_faithfullyFlat (RingEquiv.refl A) (RingEquiv.refl A)
    hm φ (fun _ ↦ rfl)
  obtain ⟨hl, hs⟩ := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff
  change IsFinite (Spec.map (CommRingCat.ofHom φ)) ∧ Flat (Spec.map (CommRingCat.ofHom φ)) ∧
    Surjective (Spec.map (CommRingCat.ofHom φ))
  exact ⟨(IsFinite.SpecMap_iff _).mpr hf, Flat.SpecMap_iff.mpr hl, (surjective_iff _).mpr hs⟩

variable {u : X.Rawˣ}

/-- Coordinates in a frame after pullback to any test scheme. -/
lemma in_frame (hu : M.Reg u.val) (f : T ⟶ X) {a : T.Raw} (ha : (f.lineMap M).Reg a) :
    T.RegOn Set.univ (f.rawMap (↑(u⁻¹)) * a) := by
  have hv : (f.lineMap M).Reg (Units.map f.rawMap.toMonoidHom u).val := hu.pull f
  intro x _
  have h := (hv x).frame_iff'.mp (ha x)
  rw [← map_inv] at h
  exact h

lemma coefficient (hu : M.Reg u.val) (hs : (M ^ m).Reg s) :
    X.RegOn Set.univ ((↑(u⁻¹) : X.Raw) ^ m * s) := by
  have hv : (M ^ m).Reg (u ^ m).val := by simpa only [Units.val_pow_eq_pow_val] using hu.pow m
  intro x _
  simpa only [← inv_pow, Units.val_pow_eq_pow_val] using (hv x).frame_iff'.mp (hs x)

/-- A Cartesian affine power chart represents roots *in the prescribed line*.
`p` and `q` are the actual projections of the chart, so subsequent arguments may use them. -/
theorem represents_chart (hu : M.Reg u.val) (hs : (M ^ m).Reg s)
    {p : Y ⟶ X} {q : Y ⟶ A1} (sq : IsPullback p q (classify (coefficient hu hs)) (power m)) :
    Represents M m s p (q.rawMap z * p.rawMap u.val) := by
  let c := classify (coefficient hu hs)
  have hc : c.rawMap z = (↑(u⁻¹) : X.Raw) ^ m * s := classify_z _
  have e : q.rawMap z ^ m = p.rawMap ((↑(u⁻¹) : X.Raw) ^ m * s) := by
    rw [← hc, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, show p ≫ c = _ from sq.w,
      Scheme.Hom.comp_rawMap, RingHom.comp_apply, power_z, map_pow]
  refine ⟨⟨(hu.pull p).left_mul' (fun x ↦ (SFT.Params.reg_x ℤ () _ trivial).map q x), ?_⟩, ?_⟩
  · rw [mul_pow, e, ← map_pow, ← map_mul, mul_comm _ (u.val ^ m), ← mul_assoc, ← mul_pow,
      Units.mul_inv, one_pow, one_mul]
  intro T f a ha
  let b := classify (in_frame hu f ha.reg)
  have hb : b.rawMap z = f.rawMap (↑(u⁻¹)) * a := classify_z _
  have w : f ≫ c = b ≫ power m := by
    apply line_ext
    rw [Scheme.Hom.comp_rawMap, Scheme.Hom.comp_rawMap, RingHom.comp_apply, RingHom.comp_apply,
      hc, power_z, map_pow, hb, mul_pow, ha.pow, map_mul, map_pow]
  refine ⟨sq.lift f b w, ⟨sq.lift_fst .., ?_⟩, ?_⟩
  · rw [map_mul, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, sq.lift_snd,
      ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, sq.lift_fst, hb,
      mul_comm _ (f.rawMap u.val), ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  · rintro g ⟨eg, hg⟩
    apply sq.hom_ext
    · rw [sq.lift_fst, eg]
    · rw [sq.lift_snd]
      apply line_ext
      rw [hb, ← hg, map_mul, Scheme.Hom.comp_rawMap, RingHom.comp_apply,
        ← RingHom.comp_apply g.rawMap p.rawMap, ← Scheme.Hom.comp_rawMap, eg,
        mul_comm _ (f.rawMap u.val), ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- Local representability without a positivity requirement. Positivity is used only for
finiteness, flatness and surjectivity. -/
theorem exists_framed (hu : M.Reg u.val) (hs : (M ^ m).Reg s) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X) (t : Y.Raw), Represents M m s p t ∧
      (0 < m → IsFinite p ∧ Flat p ∧ Surjective p) := by
  let c := classify (coefficient hu hs)
  refine ⟨_, _, _, represents_chart hu hs (IsPullback.of_hasPullback c (power m)), ?_⟩
  intro hm
  obtain ⟨hf, hl, he⟩ := power_cover hm
  exact ⟨inferInstance, inferInstance, inferInstance⟩

#print axioms power_cover
#print axioms represents_chart
#print axioms exists_framed
end Q478.Power60.Cyclic
