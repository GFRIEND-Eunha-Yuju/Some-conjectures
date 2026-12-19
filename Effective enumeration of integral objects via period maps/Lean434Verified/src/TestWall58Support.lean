import TestWall58Quotient

/-! Local description of divisorial stalks and support of the wall. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
variable (V : ComplexVariety) (hn : V.IsNormal) (D C : WeilDivisor V.scheme)

lemma mem_stalk_iff (x : V.scheme) (f : V.scheme.functionField) :
    f ∈ divSub V hn D x ↔ ∀ᶠ y in 𝓝 x, boundedAt V D y f := by
  have e := (Sheets.global_iff_coact ..).mp (const_global V.scheme f) x
  let t : (TopSite V.scheme).ptOver (⊤ : TopologicalSpace.Opens V.scheme) x := ⟨trivial⟩
  rw [divSub, ModSh.Sub.mem_core, e, Site.G.global_eq_germ _ t, Site.G.pred_germ_iff]
  constructor
  · rintro ⟨U,h,_,_,hu⟩
    exact (TopSite.eventually_mem (U := U) h.down).mono fun y hy ↦ hu y ⟨hy⟩
  · intro h
    obtain ⟨U,hx,hu⟩ := TopSite.exists_open_forall h
    exact ⟨U,⟨hx⟩,le_top.hom,rfl,fun y hy ↦ hu y hy.down⟩

lemma equal_at (U : V.scheme.Opens) (he : ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → D E = C E)
    (x : V.scheme) (hx : x ∈ U) : divSub V hn D x ≤ divSub V hn C x := by
  intro f hf
  rw [mem_stalk_iff] at hf ⊢
  filter_upwards [hf, U.isOpen.mem_nhds hx] with y hy hu
  refine hy.imp id fun h E hE ↦ ?_
  rw [← he E (hE.symm ▸ hu)]
  exact h E hE

lemma wall_zero (h : ∀ E, C E ≤ D E) (U : V.scheme.Opens)
    (he : ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → D E = C E)
    (x : V.scheme) (hx : x ∈ U) (s : wall V hn D C h x) : s = 0 := by
  obtain ⟨a,rfl⟩ := (exact_wall V hn D C h).surj x s
  apply ((exact_wall V hn D C h).exact x a).mpr
  exact ⟨⟨a.val, equal_at V hn D C U he x hx a.property⟩,rfl⟩

theorem wall_vertical (h : ∀ E, C E ≤ D E) {X : Scheme.{0}} (π : V.scheme ⟶ X) (b : X)
    (hb : IsClosed ({b} : Set X)) (he : ∀ E : PrimeDivisor V.scheme, D E ≠ C E → π E.1 = b)
    (x : V.scheme) (hx : π x ≠ b) (s : wall V hn D C h x) : s = 0 := by
  let U : V.scheme.Opens := ⟨π ⁻¹' ({b} : Set X)ᶜ, hb.isOpen_compl.preimage π.continuous⟩
  exact wall_zero V hn D C h U (fun E hE ↦ by_contra fun hc ↦ hE (he E hc)) x hx s

#print axioms mem_stalk_iff
#print axioms wall_zero
#print axioms wall_vertical
end Q478.Wall58
