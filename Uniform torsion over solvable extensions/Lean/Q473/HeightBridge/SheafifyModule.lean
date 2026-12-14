import Mathlib

/-! Local representatives and local equality for sheafification in modules. -/

namespace Q473.Height.HyperplaneGerms

noncomputable section

open CategoryTheory TopologicalSpace Opposite

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {X : TopCat.{0}} (P : X.Presheaf (ModuleCat.{0} k))

/-- The associated sheaf of modules on the open sets of X. -/
abbrev moduleSheaf : X.Sheaf (ModuleCat.{0} k) :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).obj P

/-- The unit of the sheafification adjunction. -/
abbrev ηModule : P ⟶ (moduleSheaf P).1 :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) P

/-- Near every point a global section comes from the original presheaf. -/
theorem ηModule_local (z : ↥((moduleSheaf P).1.obj (op ⊤))) (p : X) :
    ∃ U : Opens X, p ∈ U ∧ ∃ r : ↥(P.obj (op U)),
      (ηModule P).app (op U) r =
        (moduleSheaf P).1.map (homOfLE (show U ≤ ⊤ from le_top)).op z := by
  have hs : TopCat.Presheaf.IsLocallySurjective (ηModule P) :=
    CategoryTheory.Presheaf.isLocallySurjective_toSheafify' (Opens.grothendieckTopology X) P
  obtain ⟨U, _, ⟨r, hr⟩, hp⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff (ηModule P)).mp hs ⊤ z p trivial
  exact ⟨U, hp, r, hr⟩

/-- The equalizer sieve of two representatives with equal images is covering. -/
theorem ηModule_sep (U : Opens X) (r s : ↥(P.obj (op U)))
    (h : (ηModule P).app (op U) r = (ηModule P).app (op U) s) (p : X) (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ⟶ U), p ∈ V ∧ P.map i.op r = P.map i.op s := by
  have hi : CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      (ηModule P) :=
    CategoryTheory.Presheaf.isLocallyInjective_toSheafify' (Opens.grothendieckTopology X) P
  obtain ⟨V, i, he, hpV⟩ := hi.equalizerSieve_mem (X := op U) r s h p hp
  exact ⟨V, i, hpV, he⟩

end
end Q473.Height.HyperplaneGerms
