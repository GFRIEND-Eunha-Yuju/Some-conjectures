import Q473.HeightBridge.RatioSections

/-!
# Clearing a denominator on the overlap of two standard opens

If the degrees of f and g are d and e, restriction from D₊(f) to D₊(fg)
localizes at g^d / f^e. A section on the overlap therefore extends to
D₊(f) after multiplication by a sufficiently large power of this element.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace Q473.Height

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k S : Type} [Field k] [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedRing 𝒜] [IsIntegral (Proj 𝒜)]
    {d e : ℕ} {f g t : S}

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a degree-zero fraction preserves its generic value. -/
theorem genericAway_restrict_any (hg : g ∈ 𝒜 e) (ht : t = f * g)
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

theorem genericAway_mem_stalk [Nonempty (Proj.basicOpen 𝒜 f)] (a : Away 𝒜 f) :
    ∀ x ∈ Proj.basicOpen 𝒜 f, genericAway 𝒜 f a ∈ ChartRings.stalkRing (Proj 𝒜) x :=
  ChartRings.germ_mem (Proj 𝒜) (W := Proj.basicOpen 𝒜 f) (Proj.awayToSection 𝒜 f a)

variable (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hd : 0 < d) (he : 0 < e)
    [Nonempty (Proj.basicOpen 𝒜 f)] [Nonempty (Proj.basicOpen 𝒜 g)]
    (w : (Proj 𝒜).functionField)
    (hw : ∀ x ∈ Proj.basicOpen 𝒜 f, x ∈ Proj.basicOpen 𝒜 g →
      w ∈ ChartRings.stalkRing (Proj 𝒜) x)

include hd he hw in
/-- Clear the localization denominator, retaining the resulting section. -/
theorem away_clearing_eq :
    ∃ (m : ℕ) (a : Away 𝒜 f),
      w * (genericAway 𝒜 f (Away.isLocalizationElem hf hg)) ^ m = genericAway 𝒜 f a := by
  have hmem (v : S) [Nonempty (Proj.basicOpen 𝒜 v)] :
      genericPoint (Proj 𝒜) ∈ Proj.basicOpen 𝒜 v := by
    obtain ⟨p⟩ := ‹Nonempty (Proj.basicOpen 𝒜 v)›
    exact ((genericPoint_spec (Proj 𝒜)).mem_open_set_iff (Proj.basicOpen 𝒜 v).isOpen).mpr
      ⟨p.val, trivial, p.property⟩
  let _ : Nonempty (Proj.basicOpen 𝒜 (f * g)) := by
    rw [Proj.basicOpen_mul]
    exact ⟨⟨_, hmem f, hmem g⟩⟩
  have hreg : ∀ x ∈ Proj.basicOpen 𝒜 (f * g), w ∈ ChartRings.stalkRing (Proj 𝒜) x := by
    rw [Proj.basicOpen_mul]
    exact fun x hx => hw x hx.1 hx.2
  obtain ⟨s, hs⟩ := ChartRings.mem_range_of_forall_stalk (Proj 𝒜)
    (Proj.basicOpen 𝒜 (f * g)) w hreg
  let iso := Proj.basicOpenIsoAway 𝒜 (f * g) (SetLike.mul_mem_graded hf hg) (add_pos hd he)
  let z : Away 𝒜 (f * g) := iso.inv s
  have hz : genericAway 𝒜 (f * g) z = w := by
    change algebraMap Γ(Proj 𝒜, Proj.basicOpen 𝒜 (f * g)) (Proj 𝒜).functionField
      ((iso.inv ≫ iso.hom) s) = w
    rw [iso.inv_hom_id]
    exact hs
  let _ := (awayMap 𝒜 hg (show f * g = f * g from rfl)).toAlgebra
  let _ : IsLocalization.Away (Away.isLocalizationElem hf hg) (Away 𝒜 (f * g)) :=
    Away.isLocalization_mul hf hg rfl hd.ne'
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, h⟩ :=
    IsLocalization.surj (Submonoid.powers (Away.isLocalizationElem hf hg)) z
  change z * awayMap 𝒜 hg rfl (Away.isLocalizationElem hf hg ^ m) =
    awayMap 𝒜 hg rfl a at h
  rw [map_pow] at h
  have hgen := congrArg (genericAway 𝒜 (f * g)) h
  rw [map_mul, map_pow, hz, genericAway_restrict_any, genericAway_restrict_any] at hgen
  exact ⟨m, a, hgen⟩

include hd he hw in
theorem away_clearing :
    ∃ m : ℕ, ∀ x ∈ Proj.basicOpen 𝒜 f,
      w * (genericAway 𝒜 f (Away.isLocalizationElem hf hg)) ^ m ∈
        ChartRings.stalkRing (Proj 𝒜) x := by
  obtain ⟨m, a, ha⟩ := away_clearing_eq 𝒜 hf hg hd he w hw
  refine ⟨m, ?_⟩
  rw [ha]
  exact genericAway_mem_stalk 𝒜 a

include hd he hw in
/-- All larger exponents work, so finitely many choices can be synchronized. -/
theorem away_clearing_eventually :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ x ∈ Proj.basicOpen 𝒜 f,
      w * (genericAway 𝒜 f (Away.isLocalizationElem hf hg)) ^ m ∈
        ChartRings.stalkRing (Proj 𝒜) x := by
  obtain ⟨m, hm⟩ := away_clearing 𝒜 hf hg hd he w hw
  refine Filter.eventually_atTop.mpr ⟨m, ?_⟩
  intro r hr x hx
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add, ← mul_assoc]
  exact (ChartRings.stalkRing (Proj 𝒜) x).mul_mem (hm x hx)
    ((ChartRings.stalkRing (Proj 𝒜) x).pow_mem
      (genericAway_mem_stalk 𝒜 (Away.isLocalizationElem hf hg) x hx) s)

end Q473.Height
