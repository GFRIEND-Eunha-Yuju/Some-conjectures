import TestWall58Exact

/-! The sheaf of rational functions of an integral scheme in the stalk model
of `ModSh`.  The scalar action is the actual specialization to the generic point. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory Module OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
variable (X : Scheme.{0}) [IsIntegral X]

lemma scalar_locally_constant {x : X} {a : X.Raw} (ha : X.RegAt x a) :
    ∀ᶠ y in 𝓝 x, algebraMap (X.presheaf.stalk y) X.functionField (a y) =
      algebraMap (X.presheaf.stalk x) X.functionField (a x) := by
  obtain ⟨U, hx, t, he⟩ := ha
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  filter_upwards [U.isOpen.mem_nhds hx] with y hy
  rw [he y hy, he x hx]
  exact (X.algebraMap_germ_eq_germToFunctionField hy t).trans
    (X.algebraMap_germ_eq_germToFunctionField hx t).symm

local instance fieldModule (x : X) : Module (X.𝒪 x) X.functionField :=
  inferInstanceAs (Module (X.presheaf.stalk x) X.functionField)

def fieldGerms : ModSh.GermData X.𝒪 (fun _ ↦ X.functionField) where
  RegAt x s := ∀ᶠ y in 𝓝 x, s y = s x
  congr := by
    intro x s t hs he
    filter_upwards [hs, he] with y h h'
    exact h'.symm.trans (h.trans he.self_of_nhds)
  eventually := by
    intro x s hs
    filter_upwards [eventually_eventually_nhds.mpr hs, hs] with y hy he
    exact hy.mono fun z hz ↦ hz.trans he.symm
  exists_regAt := fun v ↦ ⟨fun _ ↦ v, Eventually.of_forall fun _ ↦ rfl, rfl⟩
  local_eq := by
    intro x s t hs ht he
    filter_upwards [hs,ht] with y h h'
    exact h.trans (he.trans h'.symm)
  zero := Eventually.of_forall fun _ ↦ rfl
  add := by
    intro x s t hs ht
    filter_upwards [hs, ht] with y h k using congrArg₂ (· + ·) h k
  neg := by
    intro x s hs
    filter_upwards [hs] with y h using congrArg Neg.neg h
  smul := by
    intro x a s ha hs
    filter_upwards [scalar_locally_constant X (X.regAt_𝒪.mp ha), hs] with y h k
    exact congrArg₂ (· * ·) h k

abbrev ratSheaf : ModSh.{0,0,0} X.𝒪 := (fieldGerms X).modSh

theorem field_const (s : (ratSheaf X).Sections) (x : X) :
    s x () = s (genericPoint X) () := by
  have hg : (ratSheaf X).sheets.Global (fun y ↦ s y ()) := s.isGlobal
  have hs := (fieldGerms X).regAt_modSh.mp (hg.regAt x)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp hs
  exact (hu (((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open ho hx)).symm

theorem const_global (f : X.functionField) : (ratSheaf X).sheets.Global (fun _ ↦ f) :=
  Sheets.global_of_regAt fun _ ↦ (fieldGerms X).regAt_modSh.mpr (Eventually.of_forall fun _ ↦ rfl)

lemma core_of_const (A : ∀ x, Submodule (X.𝒪 x) (ratSheaf X x))
    (f : X.functionField) (h : ∀ x, f ∈ A x) (x : X) :
    f ∈ (ModSh.Sub.core (M := ratSheaf X) A) x := by
  apply (ModSh.Sub.mem_core A x f).mpr
  have e := (Sheets.global_iff_coact ..).mp (const_global X f) x
  rw [e]
  exact Site.G.pred_global x h

#print axioms field_const
#print axioms core_of_const
end Q478.Wall58
