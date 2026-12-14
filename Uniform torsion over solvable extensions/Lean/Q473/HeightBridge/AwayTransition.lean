import Q473.HeightBridge.AwayClearing
import Q473.HeightBridge.ProjectiveRatios

/-! Coordinate changes for homogeneous denominators of different degrees. -/

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem power_transfer {R : Type} [CommRing R] (a b c f g h : R) (d e r : ℕ)
    (hf : IsUnit f) (ha : a * g ^ r = h ^ e) (hb : b * f ^ e = g ^ d)
    (hc : c * f ^ r = h ^ d) : a ^ d * b ^ r = c ^ e := by
  apply ((hf.pow e).pow r).mul_left_inj.mp
  calc
    a ^ d * b ^ r * (f ^ e) ^ r = a ^ d * (b * f ^ e) ^ r := by rw [mul_pow, mul_assoc]
    _ = (a * g ^ r) ^ d := by
      rw [hb, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d r]
    _ = (c * f ^ r) ^ e := by
      rw [ha, hc, ← pow_mul, ← pow_mul, Nat.mul_comm e d]
    _ = c ^ e * (f ^ e) ^ r := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r e]

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedRing 𝒜]
    {f g h t : S} {d e r : ℕ}

theorem localizationElem_spec (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) :
    (Away.isLocalizationElem hf hg).val * algebraMap S (Localization.Away f) f ^ e =
      algebraMap S (Localization.Away f) g ^ d := by
  rw [← map_pow, ← map_pow, Away.isLocalizationElem, Away.val_mk, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

theorem localizationElem_restrict (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e)
    (hh : h ∈ 𝒜 r) (ht : t = f*g) :
    (awayMap 𝒜 hg ht (Away.isLocalizationElem hf hh)).val *
        algebraMap S (Localization.Away t) f ^ r =
      algebraMap S (Localization.Away t) h ^ d := by
  rw [val_awayMap]
  let u := Localization.awayLift (algebraMap S (Localization.Away t)) f
    (isUnit_of_dvd_unit (map_dvd _ ⟨_, ht⟩) (IsLocalization.Away.algebraMap_isUnit t))
  have v := congrArg u (localizationElem_spec 𝒜 hf hh)
  simpa only [map_mul, map_pow, u, Localization.awayLift, IsLocalization.Away.lift_eq] using v

theorem localizationElem_transfer (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 r) :
    awayMap 𝒜 hf (mul_comm f g) (Away.isLocalizationElem hg hh) ^ d *
      awayMap 𝒜 hg (show f*g = f*g from rfl) (Away.isLocalizationElem hf hg) ^ r =
      awayMap 𝒜 hg rfl (Away.isLocalizationElem hf hh) ^ e := by
  apply val_injective
  rw [val_mul, val_pow, val_pow, val_pow]
  refine power_transfer _ _ _ (algebraMap S (Localization.Away (f*g)) f)
    (algebraMap S (Localization.Away (f*g)) g) (algebraMap S (Localization.Away (f*g)) h)
    d e r ?_ (localizationElem_restrict 𝒜 hg hf hh (mul_comm f g))
    (localizationElem_restrict 𝒜 hf hg hg rfl) (localizationElem_restrict 𝒜 hf hg hh rfl)
  exact isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right f g))
    (IsLocalization.Away.algebraMap_isUnit (f*g))

variable [IsIntegral (Proj 𝒜)]

def genericElem (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) [Nonempty (Proj.basicOpen 𝒜 f)] :
    (Proj 𝒜).functionField := genericAway 𝒜 f (Away.isLocalizationElem hf hg)

theorem genericElem_mem (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) [Nonempty (Proj.basicOpen 𝒜 f)]
    (x : Proj 𝒜) (hx : x ∈ Proj.basicOpen 𝒜 f) :
    genericElem 𝒜 hf hg ∈ ChartRings.stalkRing (Proj 𝒜) x :=
  ChartRings.germ_mem (Proj 𝒜) (W := Proj.basicOpen 𝒜 f)
    ((Proj.awayToSection 𝒜 f).hom (Away.isLocalizationElem hf hg)) x hx

theorem genericElem_transfer (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 r)
    [Nonempty (Proj.basicOpen 𝒜 f)] [Nonempty (Proj.basicOpen 𝒜 g)] :
    genericElem 𝒜 hg hh ^ d * genericElem 𝒜 hf hg ^ r = genericElem 𝒜 hf hh ^ e := by
  have hmem (v : S) [Nonempty (Proj.basicOpen 𝒜 v)] :
      genericPoint (Proj 𝒜) ∈ Proj.basicOpen 𝒜 v :=
    ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (Proj.basicOpen 𝒜 v).isOpen).mpr
      (by simpa using ‹Nonempty (Proj.basicOpen 𝒜 v)›)
  letI : Nonempty (Proj.basicOpen 𝒜 (f*g)) := by
    rw [Proj.basicOpen_mul]
    exact ⟨⟨_, hmem f, hmem g⟩⟩
  have z := congrArg (genericAway 𝒜 (f*g)) (localizationElem_transfer 𝒜 hf hg hh)
  rw [map_mul, map_pow, map_pow, map_pow, genericAway_restrict_any,
    genericAway_restrict_any, genericAway_restrict_any] at z
  exact z

theorem genericElem_self (hf : f ∈ 𝒜 d) [Nonempty (Proj.basicOpen 𝒜 f)] :
    genericElem 𝒜 hf hf = 1 := by
  have e : Away.isLocalizationElem hf hf = 1 := by
    apply val_injective
    apply ((IsLocalization.Away.algebraMap_isUnit f (S := Localization.Away f)).pow d).mul_left_inj.mp
    rw [localizationElem_spec, val_one, one_mul]
  rw [genericElem, e, map_one]

theorem genericElem_ratio (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    [Nonempty (Proj.basicOpen 𝒜 f)] :
    genericElem 𝒜 hf hg = genericAway 𝒜 f (degreeOneRatio 𝒜 hf hg) := by
  apply congrArg (genericAway 𝒜 f)
  apply val_injective
  apply (IsLocalization.Away.algebraMap_isUnit f (S := Localization.Away f)).mul_left_inj.mp
  simpa only [pow_one, degreeOneRatio_spec] using localizationElem_spec 𝒜 hf hg

end Q473.Height
