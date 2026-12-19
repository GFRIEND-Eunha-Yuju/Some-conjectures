import TestTop60Cartier

/-! Identify two subobjects with identical stalk images, then divide a sheaf
arrow by a Cartier section. The quotient is regular as a twisted arrow, not
just a choice of pointwise isomorphisms. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry Function OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option maxHeartbeats 280000

variable {X : Scheme.{0}} {M N P : ModSh.{0,0,0} X.𝒪}

private lemma common_image (f : M.Hom P) (g : N.Hom P)
    (hf : ∀ x, Injective (f x)) (hg : ∀ x, Injective (g x))
    (he : ∀ x, ∀ z : P x, (∃ u, f x u = z) ↔ ∃ v, g x v = z) :
    ∃ e : M.Equiv N, ∀ x u, g x (e x u) = f x u := by
  let f' := f.codRestrict g.range (fun x u ↦ (he x _).mp ⟨u,rfl⟩)
  let g' := g.codRestrict g.range (fun _ v ↦ ⟨v,rfl⟩)
  have hf' : ∀ x, Bijective (f' x) := by
    intro x
    refine ⟨fun _ _ h ↦ hf x (congrArg Subtype.val h), ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨u,rfl⟩ := (he x z).mpr hz
    exact ⟨u,rfl⟩
  have hg' : ∀ x, Bijective (g' x) := by
    intro x
    refine ⟨fun _ _ h ↦ hg x (congrArg Subtype.val h), ?_⟩
    rintro ⟨_,v,rfl⟩
    exact ⟨v,rfl⟩
  let ef := ModSh.Equiv.ofBijective f' hf'
  let eg := ModSh.Equiv.ofBijective g' hg'
  exact ⟨ef.trans eg.symm, fun x u ↦ congrArg Subtype.val ((eg x).apply_symm_apply (ef x u))⟩

/-- The same twist on both sides places the two arrows into a common target.
The comparison recovers the original map and fixes the direction of the twist. -/
lemma divide_twist (f : M.Hom N) {L : X.Line} {a : X.Raw} (ha : L.Reg a)
    (hi : ∀ x : X, Injective (f x) ∧ Injective (fun y : N x ↦ a x • y) ∧
      ∀ z : N x, (∃ u, f x u = z) ↔ ∃ y : N x, a x • y = z) :
    ∃ e : (M.twist L).Equiv N, e.toHom.comp (M.smulMap a ha) = f := by
  obtain ⟨e,he⟩ := common_image (f.twist L) (N.smulMap a ha)
    (fun x ↦ (hi x).1) (fun x ↦ (hi x).2.1) (fun x ↦ (hi x).2.2)
  refine ⟨e, ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun u ↦ ?_)⟩
  change e x (a x • (u : M.twist L x)) = f x u
  exact (map_smul (e x) (a x) u).trans (he x u)

end Q478.Top60
