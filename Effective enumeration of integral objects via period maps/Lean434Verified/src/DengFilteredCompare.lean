import DengFilteredReadings

/-! # Comparing filtered readings with coordinate zero-weight germs

The storage space may be much larger than the graded piece. Coordinates need
only recover values of local lifts, and need not depend holomorphically on the
point. The holomorphicity test is on decoded sections. Norms are compared on
the punctured germ, not at the boundary or on the whole storage space. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng.FilteredReadings
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    {ι E H : Type} [AddCommGroup E] [Module ℂ E] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {C : FilteredReadings D U ι E H} {s s' : OffOn D U → E} {p : OffOn D U}

/-- The pointwise constraints on a value, without any claim of a holomorphic lift. -/
def valueSpace (C : FilteredReadings D U ι E H) (p : OffOn D U) : Submodule ℂ E :=
  ⨅ i, ⨅ h : C.domain i p, ((C.step i p).map (C.proj i p)).comap (C.read i p h)

theorem LiftAt.mem_valueSpace (hs : C.LiftAt s p) : s p ∈ C.valueSpace p := by
  simp only [valueSpace, Submodule.mem_iInf]
  intro i hi
  obtain ⟨v, _, hv⟩ := hs i hi
  exact ⟨v p, hv.self_of_nhds hi⟩

theorem LiftAt.congr (hs : C.LiftAt s p) (he : s =ᶠ[𝓝 p] s') : C.LiftAt s' p := by
  intro i hi
  obtain ⟨v, hv, hv'⟩ := hs i hi
  refine ⟨v, hv, ?_⟩
  filter_upwards [hv', he] with q hq heq h
  rw [← heq]
  exact hq h

private theorem nearby {P : OffOn D U → Prop} (h : ∀ᶠ p in punctOn D y U, P p) :
    ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, P p := by
  simp only [punctOn, punct, comap_comap, away, eventually_comap] at h ⊢
  exact eventually_nhds_nhdsWithin.mpr h

/-- Changing a representative preserves the lift tests and the bounds at all nearby centres. -/
theorem Weight.congr (hs : C.Weight s y) (he : s =ᶠ[punctOn D y U] s') : C.Weight s' y := by
  have hnear := nearby he
  constructor
  · have ht := (punct_nhds D y).comp (punctOn_val D y U)
    filter_upwards [hs.1, ht.eventually hnear] with p hp h
    apply hp.congr
    simp only [punctOn, punct, comap_comap, away, eventually_comap, eventually_nhdsWithin_iff] at h
    filter_upwards [(hol_val_val p).continuousAt.tendsto.eventually h] with q hq
    exact hq q.val.property q rfl
  filter_upwards [hs.2, hnear] with z hz hez a
  apply (hz a).mono
  filter_upwards [hez] with q hq
  exact le_of_eq (congrArg (fun v ↦ ‖C.metric q v‖) hq.symm)

theorem mem_stalk_iff : (↑s : Germ (punctOn D y U) E) ∈ C.stalk y ↔ C.Weight s y := by
  constructor
  · rintro ⟨t, ht, he⟩
    exact ht.congr (Germ.coe_eq.mp he)
  · exact fun hs ↦ ⟨s, hs, rfl⟩

section GermAction
-- Universe-polymorphic version of the same scalar restriction for the two germ spaces.
local instance {A : Type*} [AddCommGroup A] [Module ℂ A] :
    Module (HolOs y) (Germ (punctOn D y U) A) := Module.compHom _ (punctureHom D y U)

private def germAction {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (y : Y.ratPt) (f : OffOn D U → A →ₗ[ℂ] B) :
    Germ (punctOn D y U) A →ₗ[HolOs y] Germ (punctOn D y U) B where
  toFun := Germ.map₂ (fun (L : A →ₗ[ℂ] B) v ↦ L v) ↑f
  map_add' g g' := by
    refine Germ.inductionOn₂ g g' ?_
    intro u v
    change (↑(fun p ↦ f p (u p + v p)) : Germ (punctOn D y U) B) =
      ↑(fun p ↦ f p (u p) + f p (v p))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p ↦ map_add (f p) _ _)
  map_smul' a g := by
    refine Germ.inductionOn g ?_
    intro u
    change (↑(fun p ↦ f p (a.rep p.val.val • u p)) : Germ (punctOn D y U) B) =
      ↑(fun p ↦ a.rep p.val.val • f p (u p))
    exact Germ.coe_eq.mpr (Eventually.of_forall fun p ↦ map_smul (f p) _ _)
end GermAction

variable {κ : Type*} {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
    [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
    {t : OffOn D U → κ → ℂ}

/-- Local comparison data. No growth hypothesis, map of stalks or ambient inverse is part
of the data. The two metric targets can even be different types. -/
structure Comparison (C : FilteredReadings D U ι E H)
    (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) (y : Y.ratPt) where
  encode : OffOn D U → E →ₗ[ℂ] (κ → ℂ)
  decode : OffOn D U → (κ → ℂ) →ₗ[ℂ] E
  encode_decode : ∀ᶠ p in punctOn D y U, ∀ v, encode p (decode p v) = v
  decode_lift : ∀ s, ∀ᶠ p in punctOn D y U, C.LiftAt s p → decode p (encode p (s p)) = s p
  hol_iff : ∀ t : OffOn D U → κ → ℂ, ∀ᶠ p in punctOn D y U,
    C.LiftAt (fun q ↦ decode q (t q)) p ↔ ∀ k, HolAt (fun q ↦ t q k) p
  norm_decode : ∀ᶠ p in punctOn D y U, ∀ v, ‖C.metric p (decode p v)‖ = ‖m p v‖

namespace Comparison

/-- It suffices to invert on a prescribed moving subspace containing the lifted values.
For `W := C.valueSpace` the membership test is `LiftAt.mem_valueSpace`. -/
def ofSubspace (W : OffOn D U → Submodule ℂ E) (A : OffOn D U → E →ₗ[ℂ] (κ → ℂ))
    (B : OffOn D U → (κ → ℂ) →ₗ[ℂ] E)
    (hm : ∀ s, ∀ᶠ p in punctOn D y U, C.LiftAt s p → s p ∈ W p)
    (hl : ∀ᶠ p in punctOn D y U, ∀ v ∈ W p, B p (A p v) = v)
    (hr : ∀ᶠ p in punctOn D y U, ∀ v, A p (B p v) = v)
    (hh : ∀ t : OffOn D U → κ → ℂ, ∀ᶠ p in punctOn D y U,
      C.LiftAt (fun q ↦ B q (t q)) p ↔ ∀ k, HolAt (fun q ↦ t q k) p)
    (hn : ∀ᶠ p in punctOn D y U, ∀ v, ‖C.metric p (B p v)‖ = ‖m p v‖) : Comparison C m y where
  encode := A
  decode := B
  encode_decode := hr
  decode_lift s := by
    filter_upwards [hm s, hl] with p hp hi hs using hi _ (hp hs)
  hol_iff := hh
  norm_decode := hn

/-- Alternatively give only the frame map. The chosen left inverse is used only on its range. -/
def ofFrame (B : OffOn D U → (κ → ℂ) →ₗ[ℂ] E)
    (hi : ∀ᶠ p in punctOn D y U, Function.Injective (B p))
    (hm : ∀ s, ∀ᶠ p in punctOn D y U, C.LiftAt s p → s p ∈ LinearMap.range (B p))
    (hh : ∀ t : OffOn D U → κ → ℂ, ∀ᶠ p in punctOn D y U,
      C.LiftAt (fun q ↦ B q (t q)) p ↔ ∀ k, HolAt (fun q ↦ t q k) p)
    (hn : ∀ᶠ p in punctOn D y U, ∀ v, ‖C.metric p (B p v)‖ = ‖m p v‖) : Comparison C m y := by
  have hr : ∀ᶠ p in punctOn D y U, ∀ v, (B p).leftInverse (B p v) = v := by
    filter_upwards [hi] with p hp using LinearMap.leftInverse_apply_of_inj
      (LinearMap.ker_eq_bot.mpr hp)
  refine ofSubspace (fun p ↦ LinearMap.range (B p)) (fun p ↦ (B p).leftInverse) B hm ?_ hr hh hn
  filter_upwards [hr] with p hp v hv
  obtain ⟨w, rfl⟩ := hv
  rw [hp]

variable (c : Comparison C m y)

/-- Exact comparison of the two tests, with the same representative at every centre. -/
theorem weight_decode_iff (t : OffOn D U → κ → ℂ) :
    C.Weight (fun p ↦ c.decode p (t p)) y ↔ WeightNear m y t := by
  unfold Weight WeightNear
  refine and_congr (eventually_congr (c.hol_iff t)) (eventually_congr ?_)
  filter_upwards [nearby c.norm_decode] with z hz
  refine forall_congr' fun a ↦ ⟨fun h ↦ h.mono ?_, fun h ↦ h.mono ?_⟩
  · filter_upwards [hz] with p hp using (hp (t p)).symm.le
  · filter_upwards [hz] with p hp using (hp (t p)).le

/-- A coordinate test alone would lose the part of a stored value outside the frame. -/
theorem weight_iff (s : OffOn D U → E) : C.Weight s y ↔
    (∀ᶠ p in punctOn D y U, s p ∈ LinearMap.range (c.decode p)) ∧
    WeightNear m y (fun p ↦ c.encode p (s p)) := by
  constructor
  · intro hs
    have he : (fun p ↦ c.decode p (c.encode p (s p))) =ᶠ[punctOn D y U] s := by
      filter_upwards [hs.1, c.decode_lift s] with p hp h using h hp
    exact ⟨he.mono fun p hp ↦ ⟨_, hp⟩, (c.weight_decode_iff _).mp (hs.congr he.symm)⟩
  rintro ⟨hm, ht⟩
  apply ((c.weight_decode_iff _).mpr ht).congr
  filter_upwards [hm, c.encode_decode] with p hp hi
  obtain ⟨v, hv⟩ := hp
  rw [← hv, hi]

theorem weight_encode (hs : C.Weight s y) : WeightNear m y (fun p ↦ c.encode p (s p)) :=
  ((c.weight_iff s).mp hs).2

def toWeightStalk : C.stalk y →ₗ[HolOs y] weightStalk m y :=
  ((germAction y c.encode).comp (C.stalk y).subtype).codRestrict (weightStalk m y) (by
    rintro ⟨_, s, hs, rfl⟩
    exact ⟨_, c.weight_encode hs, rfl⟩)

def ofWeightStalk : weightStalk m y →ₗ[HolOs y] C.stalk y :=
  ((germAction y c.decode).comp (weightStalk m y).subtype).codRestrict (C.stalk y) (by
    rintro ⟨_, t, ht, rfl⟩
    exact ⟨_, (c.weight_decode_iff t).mpr ht, rfl⟩)

/-- Coordinate change on zero-weight germs over the full analytic local ring. -/
def stalkEquiv : C.stalk y ≃ₗ[HolOs y] weightStalk m y := by
  refine LinearEquiv.ofLinearMap c.toWeightStalk c.ofWeightStalk ?_ ?_
  · apply LinearMap.ext
    rintro ⟨_, t, ht, rfl⟩
    apply Subtype.ext
    change (↑(fun p ↦ c.encode p (c.decode p (t p))) : Germ (punctOn D y U) (κ → ℂ)) = ↑t
    exact Germ.coe_eq.mpr (c.encode_decode.mono fun p hp ↦ hp (t p))
  · apply LinearMap.ext
    rintro ⟨_, s, hs, rfl⟩
    apply Subtype.ext
    change (↑(fun p ↦ c.decode p (c.encode p (s p))) : Germ (punctOn D y U) E) = ↑s
    apply Germ.coe_eq.mpr
    filter_upwards [hs.1, c.decode_lift s] with p hp h using h hp

/-- The actual section generator in the existing coordinate stalk. -/
def generator (hs : C.Weight s y) : weightStalk m y :=
  ⟨_, _, c.weight_encode hs, rfl⟩

theorem stalkEquiv_rep (hs : C.Weight s y) :
    c.stalkEquiv ⟨↑s, s, hs, rfl⟩ = c.generator hs := rfl

theorem stalkEquiv_rep_val (hs : C.Weight s y) :
    (c.stalkEquiv ⟨↑s, s, hs, rfl⟩).val = ↑(fun p ↦ c.encode p (s p)) := rfl

theorem stalkEquiv_symm_rep_val (ht : WeightNear m y t) :
    (c.stalkEquiv.symm ⟨↑t, t, ht, rfl⟩).val = ↑(fun p ↦ c.decode p (t p)) := rfl

/-- Compatibility with the section map on all scalar germs, not just the unit. -/
theorem stalkEquiv_line (hs : C.Weight s y) :
    c.stalkEquiv.toLinearMap.comp (line hs) = weightLine (c.generator hs) := by
  apply LinearMap.ext
  intro a
  exact map_smul c.stalkEquiv a (⟨↑s, s, hs, rfl⟩ : C.stalk y)

theorem line_injective_iff (hs : C.Weight s y) :
    Function.Injective (line hs) ↔ Function.Injective (weightLine (c.generator hs)) := by
  rw [← c.stalkEquiv_line hs]
  exact ⟨fun h ↦ c.stalkEquiv.injective.comp h, fun h a b he ↦ h (congrArg c.stalkEquiv he)⟩

end Comparison
end Positive.Active.Deng.FilteredReadings
end
