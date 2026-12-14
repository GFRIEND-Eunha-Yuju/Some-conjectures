import Q473.HeightBridge.HyperplanePresheaf
import Q473.HeightBridge.SheafCover
import Q473.HeightBridge.SheafifyModule

/-! The quotient sheaf of two successive Cartier twists.
The sheafification unit gives the local representatives of its sections.
-/

open CategoryTheory TopologicalSpace Opposite
namespace Q473.Height.HyperplaneGerms
noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    {X : TopCat.{0}} (R : X → Subring F) (constants : ∀ p c, algebraMap k F c ∈ R p)
    (G : X → F) (d : ℕ)

local notation "P₀" => twistPresheaf k R constants G d

/-- The sheafification of the quotient of rational sections of O(dH)
by rational sections of O((d-1)H). -/
abbrev hyperplaneSheaf : X.Sheaf (ModuleCat.{0} k) := moduleSheaf P₀

local notation "S₀" => hyperplaneSheaf k R constants G d
local notation "M₀" => regular k R constants G d

abbrev globalSections := ↥((S₀).1.obj (op ⊤))

def localClass (U : Opens X) :
    ↥(M₀ U) →ₗ[k] ↥((S₀).1.obj (op U)) :=
  ((ηModule P₀).app (op U)).hom.comp (twistClass k R constants G d U)

local notation "C₀" => localClass k R constants G d

theorem localClass_eq (U : Opens X) (r s : ↥(M₀ U)) :
    C₀ U r = C₀ U s ↔ r.val - s.val ∈ killed k R constants G d U := by
  constructor
  · intro h p hp
    obtain ⟨V, i, hpV, he⟩ := ηModule_sep P₀ U
      (twistClass k R constants G d U r) (twistClass k R constants G d U s) h p hp
    rw [twistClass_res, twistClass_res] at he
    exact (twistClass_eq k R constants G d V _ _).mp he p hpV
  · intro he
    exact congrArg ((ηModule P₀).app (op U)) ((twistClass_eq k R constants G d U r s).mpr he)

theorem localClass_res {U V : Opens X} (i : V ≤ U) (r : ↥(M₀ U)) :
    restrictOpen S₀ i (C₀ U r) = C₀ V ⟨r.val, fun p hp => r.property p (i hp)⟩ := by
  have h := congrArg (fun f : (P₀).obj (op U) ⟶ (S₀).1.obj (op V) =>
    f (twistClass k R constants G d U r)) ((ηModule P₀).naturality (homOfLE i).op).symm
  simp only [ConcreteCategory.comp_apply, twistClass_res] at h
  exact h

/-- A representative defined on some neighbourhood of the point. -/
def RepresentsAt (z : globalSections k R constants G d) (p : X) (s : F) : Prop :=
  ∃ U : Opens X, p ∈ U ∧ ∃ r : ↥(M₀ U),
    restrictOpen S₀ (show U ≤ ⊤ from le_top) z = C₀ U r ∧ r.val = s

local notation "E₀" => RepresentsAt k R constants G d

theorem represents_exists (z : globalSections k R constants G d) (p : X) :
    ∃ s, E₀ z p s := by
  obtain ⟨U, hp, v, hv⟩ := ηModule_local P₀ z p
  obtain ⟨r, rfl⟩ := twistClass_surjective k R constants G d U v
  exact ⟨r.val, U, hp, r, hv.symm, rfl⟩

theorem represents_restrict {z : globalSections k R constants G d} {p : X} {s : F}
    (h : E₀ z p s) (U : Opens X) (hp : p ∈ U) (r : ↥(M₀ U))
    (hr : restrictOpen S₀ (show U ≤ ⊤ from le_top) z = C₀ U r) :
    (s - r.val) / G p ^ d * G p ∈ R p := by
  obtain ⟨V, hpV, t, ht, rfl⟩ := h
  have he : restrictOpen S₀ (show V ⊓ U ≤ V from inf_le_left) (C₀ V t) =
      restrictOpen S₀ (show V ⊓ U ≤ U from inf_le_right) (C₀ U r) := by
    rw [← ht, ← hr, restrictOpen_comp, restrictOpen_comp]
  rw [localClass_res, localClass_res, localClass_eq] at he
  exact he p ⟨hpV, hp⟩

theorem represents_add {z w : globalSections k R constants G d} {p : X} {s t : F}
    (h : E₀ z p s) (h' : E₀ w p t) : E₀ (z + w) p (s + t) := by
  obtain ⟨U, hp, r, hr, rfl⟩ := h
  obtain ⟨V, hp', r', hr', rfl⟩ := h'
  let a : ↥(M₀ (U ⊓ V)) := ⟨r.val, fun q hq => r.property q hq.1⟩
  let b : ↥(M₀ (U ⊓ V)) := ⟨r'.val, fun q hq => r'.property q hq.2⟩
  refine ⟨U ⊓ V, ⟨hp, hp'⟩, a + b, ?_, rfl⟩
  have h₁ := congrArg (restrictOpen S₀ (show U ⊓ V ≤ U from inf_le_left)) hr
  have h₂ := congrArg (restrictOpen S₀ (show U ⊓ V ≤ V from inf_le_right)) hr'
  rw [restrictOpen_comp, localClass_res] at h₁ h₂
  rw [map_add, map_add]
  exact congrArg₂ (· + ·) h₁ h₂

theorem represents_smul (c : k) {z : globalSections k R constants G d} {p : X} {s : F}
    (h : E₀ z p s) : E₀ (c • z) p (c • s) := by
  obtain ⟨U, hp, r, hr, rfl⟩ := h
  refine ⟨U, hp, c • r, ?_, rfl⟩
  rw [map_smul, map_smul, hr]

end
end Q473.Height.HyperplaneGerms
