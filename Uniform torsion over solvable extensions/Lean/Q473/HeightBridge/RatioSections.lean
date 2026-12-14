import Q473.HeightBridge.ChartCoordinates
import Q473.HeightBridge.RegularGerms

/-! Coordinate ratios and the transition identity inside the function field of Proj. -/

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace Q473.Height
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedRing 𝒜] {f g h t : S}

def degreeOneRatio (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) : Away 𝒜 f :=
  Away.mk 𝒜 hf 1 g (by simpa using hg)

theorem degreeOneRatio_spec (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    (degreeOneRatio 𝒜 hf hg).val * algebraMap S (Localization.Away f) f =
      algebraMap S (Localization.Away f) g := by
  rw [degreeOneRatio, Away.val_mk, Localization.mk_eq_mk']
  have e := IsLocalization.mk'_spec (Localization.Away f) g
    (⟨f ^ 1, by use 1⟩ : Submonoid.powers f)
  simpa only [pow_one] using e

theorem degreeOneRatio_restrict (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1)
    (ht : t = f * h) :
    (awayMap 𝒜 hh ht (degreeOneRatio 𝒜 hf hg)).val * algebraMap S (Localization.Away t) f =
      algebraMap S (Localization.Away t) g := by
  rw [val_awayMap]
  let u := Localization.awayLift (algebraMap S (Localization.Away t)) f
    (isUnit_of_dvd_unit (map_dvd _ ⟨_, ht⟩) (IsLocalization.Away.algebraMap_isUnit t))
  have e := congrArg u (degreeOneRatio_spec 𝒜 hf hg)
  rw [map_mul] at e
  simpa only [u, Localization.awayLift, IsLocalization.Away.lift_eq] using e

theorem degreeOneRatio_mul (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1) :
    awayMap 𝒜 hg (show f*g = f*g from rfl) (degreeOneRatio 𝒜 hf hg) *
      awayMap 𝒜 hf (mul_comm f g) (degreeOneRatio 𝒜 hg hh) =
    awayMap 𝒜 hg rfl (degreeOneRatio 𝒜 hf hh) := by
  apply val_injective
  rw [val_mul]
  apply (IsLocalization.Away.algebraMap_isUnit (f*g) (S := Localization.Away (f*g))).mul_left_inj.mp
  rw [map_mul, mul_mul_mul_comm, degreeOneRatio_restrict, degreeOneRatio_restrict,
    ← mul_assoc, degreeOneRatio_restrict]
  exact mul_comm _ _

variable [IsIntegral (Proj 𝒜)]

def genericAway (f : S) [Nonempty (Proj.basicOpen 𝒜 f)] :
    Away 𝒜 f →+* (Proj 𝒜).functionField :=
  (algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 f) (Proj 𝒜).functionField).comp
    (Proj.awayToSection 𝒜 f).hom

set_option backward.isDefEq.respectTransparency false in
theorem genericAway_restrict (hg : g ∈ 𝒜 1) (ht : t = f*g)
    [Nonempty (Proj.basicOpen 𝒜 f)] [Nonempty (Proj.basicOpen 𝒜 t)] (a : Away 𝒜 f) :
    genericAway 𝒜 t (awayMap 𝒜 hg ht a) = genericAway 𝒜 f a := by
  let i := homOfLE (Proj.basicOpen_mono 𝒜 f t ⟨g, ht⟩)
  have he : (Proj.awayToSection 𝒜 t) (awayMap 𝒜 hg ht a) =
      (Proj 𝒜).presheaf.map i.op ((Proj.awayToSection 𝒜 f) a) :=
    congrArg (fun l : CommRingCat.of (Away 𝒜 f) ⟶ Γ(Proj 𝒜, Proj.basicOpen 𝒜 t) =>
      l.hom a) (Proj.awayMap_awayToSection 𝒜 hg ht)
  unfold genericAway
  rw [RingHom.comp_apply, RingHom.comp_apply, he]
  exact ChartRings.generic_restriction (Proj 𝒜) i _

theorem genericAway_ratio_mul (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hh : h ∈ 𝒜 1)
    [Nonempty (Proj.basicOpen 𝒜 f)] [Nonempty (Proj.basicOpen 𝒜 g)] :
    genericAway 𝒜 f (degreeOneRatio 𝒜 hf hg) * genericAway 𝒜 g (degreeOneRatio 𝒜 hg hh) =
      genericAway 𝒜 f (degreeOneRatio 𝒜 hf hh) := by
  have hmem (v : S) [Nonempty (Proj.basicOpen 𝒜 v)] :
      genericPoint (Proj 𝒜) ∈ Proj.basicOpen 𝒜 v := by
    obtain ⟨p⟩ := ‹Nonempty (Proj.basicOpen 𝒜 v)›
    exact ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (Proj.basicOpen 𝒜 v).isOpen).mpr
      ⟨p.val, trivial, p.property⟩
  letI : Nonempty (Proj.basicOpen 𝒜 (f*g)) := by
    rw [Proj.basicOpen_mul]
    exact ⟨⟨_, hmem f, hmem g⟩⟩
  have e := congrArg (genericAway 𝒜 (f*g)) (degreeOneRatio_mul 𝒜 hf hg hh)
  rw [map_mul, genericAway_restrict, genericAway_restrict, genericAway_restrict] at e
  exact e

end Q473.Height
