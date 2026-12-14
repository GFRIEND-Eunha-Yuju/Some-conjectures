import Q473.HeightBridge.ChartRings

/-! Regularity at every stalk is equivalent to extending over the open. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.Height.ChartRings

set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) [IsIntegral X]

/-- Restriction preserves the generic value of a regular function. -/
theorem generic_restriction {W V : X.Opens} [Nonempty W] [Nonempty V]
    (i : W ⟶ V) (s : Γ(X, V)) :
    X.germToFunctionField W (X.presheaf.map i.op s) = X.germToFunctionField V s := by
  unfold Scheme.germToFunctionField
  exact X.presheaf.germ_res_apply i _ _ s

/-- Use a representative of a local germ and intersect its domain with U. -/
theorem local_representative (U : X.Opens) (z : X.functionField)
    (x : U) (h : z ∈ stalkRing X x.val) :
    ∃ W : X.Opens, x.val ∈ W ∧ W ≤ U ∧
      ∃ (hg : genericPoint X ∈ W) (s : Γ(X, W)),
        X.presheaf.germ W (genericPoint X) hg s = z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨V, hx, r, hr⟩ := X.presheaf.exists_germ_eq a
  let _ : Nonempty V := ⟨⟨x.val, hx⟩⟩
  have hV : X.germToFunctionField V r = z := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hx r, hr]
    exact ha
  have hxW : x.val ∈ V ⊓ U := ⟨hx, x.property⟩
  have hg : genericPoint X ∈ V ⊓ U :=
    ((genericPoint_spec X).mem_open_set_iff (V ⊓ U).isOpen).mpr
      (by simp; exact ⟨x.val, hx, x.property⟩)
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  refine ⟨V ⊓ U, hxW, inf_le_right, hg, X.presheaf.map i.op r, ?_⟩
  exact (X.presheaf.germ_res_apply i _ hg r).trans hV

/-- Every rational function regular at every point of a nonempty open
is represented by a section on that open. Integrality gives agreement
of the local representatives by injectivity at the generic point. -/
theorem mem_range_of_forall_stalk (U : X.Opens) [Nonempty U] (z : X.functionField)
    (h : ∀ x ∈ U, z ∈ stalkRing X x) :
    z ∈ (algebraMap Γ(X, U) X.functionField).range := by
  classical
  choose W hx hle hg s hs using
    (fun x : U => local_representative X U z x (h x.val x.property))
  let i : ∀ x : U, W x ⟶ U := fun x => homOfLE (hle x)
  have cover : U ≤ iSup W := by
    intro x hxU
    exact Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩
  have compat : TopCat.Presheaf.IsCompatible X.presheaf W s := by
    intro x y
    have gp : genericPoint X ∈ W x ⊓ W y := ⟨hg x, hg y⟩
    apply germ_injective_of_isIntegral X (genericPoint X) gp
    let l : (W x ⊓ W y) ⟶ W x := homOfLE inf_le_left
    let r : (W x ⊓ W y) ⟶ W y := homOfLE inf_le_right
    exact ((X.presheaf.germ_res_apply l _ gp (s x)).trans (hs x)).trans
      ((X.presheaf.germ_res_apply r _ gp (s y)).trans (hs y)).symm
  obtain ⟨r, hr, _⟩ := X.sheaf.existsUnique_gluing' W U i cover s compat
  obtain ⟨x⟩ := ‹Nonempty U›
  refine ⟨r, ?_⟩
  have he := X.presheaf.germ_res_apply (i x) _ (hg x) r
  have hrx : X.presheaf.map (i x).op r = s x := hr x
  rw [hrx] at he
  exact he.symm.trans (hs x)

theorem mem_range_iff_forall_stalk (U : X.Opens) [Nonempty U] (z : X.functionField) :
    z ∈ (algebraMap Γ(X, U) X.functionField).range ↔ ∀ x ∈ U, z ∈ stalkRing X x := by
  constructor
  · rintro ⟨s, rfl⟩
    exact germ_mem X s
  · exact mem_range_of_forall_stalk X U z

end Q473.Height.ChartRings
