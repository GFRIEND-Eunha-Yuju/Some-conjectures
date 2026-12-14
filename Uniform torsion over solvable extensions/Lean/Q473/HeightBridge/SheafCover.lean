import Mathlib

/-! Restriction, local equality and gluing for a sheaf of modules. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace Q473.Height.HyperplaneGerms

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {X : TopCat.{0}} (S : X.Sheaf (ModuleCat.{0} k))

def restrictOpen {U V : Opens X} (h : V ≤ U) :
    ↥(S.1.obj (op U)) →ₗ[k] ↥(S.1.obj (op V)) :=
  (S.1.map (homOfLE h).op).hom

theorem restrictOpen_comp {U V W : Opens X} (h : V ≤ U) (g : W ≤ V)
    (x : ↥(S.1.obj (op U))) :
    restrictOpen S g (restrictOpen S h x) = restrictOpen S (g.trans h) x :=
  congrArg (fun f : S.1.obj (op U) ⟶ S.1.obj (op W) => f.hom x)
    (S.1.map_comp (homOfLE h).op (homOfLE g).op).symm

/-- Pointwise neighbourhoods on which two sections agree cover their domain. -/
theorem local_ext (U : Opens X) (x y : ↥(S.1.obj (op U)))
    (h : ∀ p ∈ U, ∃ (V : Opens X) (i : V ≤ U),
      p ∈ V ∧ restrictOpen S i x = restrictOpen S i y) : x = y := by
  classical
  choose V i hV he using fun p : U => h p.val p.property
  have cover : U ≤ iSup V := by
    intro p hp
    exact Opens.mem_iSup.mpr ⟨⟨p, hp⟩, hV ⟨p, hp⟩⟩
  exact TopCat.Sheaf.eq_of_locally_eq' S V U (fun p => homOfLE (i p)) cover x y he

/-- Pairwise compatible sections on one chosen neighbourhood of each point
give a global section. -/
theorem glue_top (U : X → Opens X) (cover : ∀ p, p ∈ U p)
    (x : ∀ p, ↥(S.1.obj (op (U p))))
    (h : ∀ p q, restrictOpen S (show U p ⊓ U q ≤ U p from inf_le_left) (x p) =
      restrictOpen S (show U p ⊓ U q ≤ U q from inf_le_right) (x q)) :
    ∃ y : ↥(S.1.obj (op ⊤)), ∀ p, restrictOpen S (show U p ≤ ⊤ from le_top) y = x p := by
  have htop : ⊤ ≤ iSup U := by
    intro p _
    exact Opens.mem_iSup.mpr ⟨p, cover p⟩
  exact (TopCat.Sheaf.existsUnique_gluing' S U ⊤ (fun _ => homOfLE le_top) htop x h).exists

end Q473.Height.HyperplaneGerms
