import Q473.HeightBridge.HyperplaneSheaf
import Q473.HeightBridge.HyperplaneGerms

/-! Global sections of the quotient sheaf and locally liftable families of
classes modulo the stalk ideals are canonically linearly equivalent. -/

open CategoryTheory TopologicalSpace Opposite
namespace Q473.Height.HyperplaneGerms
noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    {X : TopCat.{0}} (R : X → Subring F) (constants : ∀ p c, algebraMap k F c ∈ R p)
    (G : X → F) (d : ℕ)

local notation "S₀" => hyperplaneSheaf k R constants G d
local notation "Z₀" => globalSections k R constants G d
local notation "M₀" => regular k R constants G d
local notation "C₀" => localClass k R constants G d
local notation "N₀" => vanishing k R constants G d
local notation "W₀" => sections k R constants G d

private def value (z : Z₀) (p : X) : F :=
  Classical.choose (represents_exists k R constants G d z p)

local notation "v₀" => value k R constants G d

private theorem value_spec (z : Z₀) (p : X) :
    RepresentsAt k R constants G d z p (v₀ z p) :=
  Classical.choose_spec (represents_exists k R constants G d z p)

private theorem value_congr {z : Z₀} {p : X} {s : F}
    (h : RepresentsAt k R constants G d z p s) :
    (v₀ z p - s) / G p ^ d * G p ∈ R p := by
  obtain ⟨U, hp, r, hr, rfl⟩ := h
  exact represents_restrict k R constants G d (value_spec k R constants G d z p) U hp r hr

private def germMap : Z₀ →ₗ[k] ((X → F) ⧸ N₀) where
  toFun z := (N₀).mkQ (v₀ z)
  map_add' z w := by
    rw [← map_add]
    apply (Submodule.Quotient.eq N₀).mpr
    intro p
    exact value_congr k R constants G d (represents_add k R constants G d
      (value_spec k R constants G d z p) (value_spec k R constants G d w p))
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    apply (Submodule.Quotient.eq N₀).mpr
    intro p
    exact value_congr k R constants G d (represents_smul k R constants G d c
      (value_spec k R constants G d z p))

private theorem value_lifts (z : Z₀) :
    v₀ z ∈ localLifts k R constants G d := by
  intro p
  obtain ⟨U, hp, r, hr, _⟩ := value_spec k R constants G d z p
  refine ⟨U, U.isOpen, hp, r.val, fun q hq => ⟨r.property q hq, ?_⟩⟩
  exact represents_restrict k R constants G d (value_spec k R constants G d z q) U hq r hr

def toGerms : Z₀ →ₗ[k] ↥W₀ :=
  (germMap k R constants G d).codRestrict W₀
    (fun z => ⟨v₀ z, value_lifts k R constants G d z, rfl⟩)

theorem toGerms_injective : Function.Injective (toGerms k R constants G d) := by
  apply (injective_iff_map_eq_zero (toGerms k R constants G d)).mpr
  intro z hz
  have he : (N₀).mkQ (v₀ z) = 0 := congrArg (fun w : ↥W₀ => w.val) hz
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
  apply local_ext S₀ ⊤
  intro p _
  obtain ⟨U, hp, r, hr, _⟩ := value_spec k R constants G d z p
  refine ⟨U, le_top, hp, ?_⟩
  rw [map_zero, hr, ← map_zero (C₀ U), localClass_eq]
  intro q hq
  have ht := represents_restrict k R constants G d (value_spec k R constants G d z q)
    U hq r hr
  have hm := (R q).sub_mem (he q) ht
  rw [sub_div, sub_mul, sub_sub_cancel] at hm
  change (r.val - 0) / G q ^ d * G q ∈ R q
  rwa [sub_zero]

theorem toGerms_surjective : Function.Surjective (toGerms k R constants G d) := by
  classical
  rintro ⟨_, w, hw, rfl⟩
  have localRep (p : X) : ∃ U : Opens X, p ∈ U ∧ ∃ r : ↥(M₀ U),
      ∀ q ∈ U, (w q - r.val) / G q ^ d * G q ∈ R q := by
    obtain ⟨V, hV, hp, s, h⟩ := hw p
    exact ⟨⟨V,hV⟩, hp, ⟨s, fun q hq => (h q hq).1⟩, fun q hq => (h q hq).2⟩
  choose U cover r hr using localRep
  have compat (p q : X) :
      restrictOpen S₀ (show U p ⊓ U q ≤ U p from inf_le_left) (C₀ (U p) (r p)) =
      restrictOpen S₀ (show U p ⊓ U q ≤ U q from inf_le_right) (C₀ (U q) (r q)) := by
    rw [localClass_res, localClass_res, localClass_eq]
    intro x hx
    have h := (R x).sub_mem (hr q x hx.2) (hr p x hx.1)
    rwa [← sub_mul, ← sub_div, sub_sub_sub_cancel_left] at h
  obtain ⟨z,hz⟩ := glue_top S₀ U cover (fun p => C₀ (U p) (r p)) compat
  refine ⟨z, Subtype.ext ?_⟩
  change (N₀).mkQ (v₀ z) = (N₀).mkQ w
  apply (Submodule.Quotient.eq N₀).mpr
  intro p
  have he := represents_restrict k R constants G d (value_spec k R constants G d z p)
    (U p) (cover p) (r p) (hz p)
  have h := (R p).sub_mem he (hr p p (cover p))
  rwa [← sub_mul, ← sub_div, sub_sub_sub_cancel_right] at h

/-- The equivalence uses stalk ideals, so no reduction of the divisor occurs. -/
def globalSectionsEquiv : Z₀ ≃ₗ[k] ↥W₀ :=
  LinearEquiv.ofBijective (toGerms k R constants G d)
    ⟨toGerms_injective k R constants G d, toGerms_surjective k R constants G d⟩

end
end Q473.Height.HyperplaneGerms
