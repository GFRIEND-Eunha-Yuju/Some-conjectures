import PositiveCornerUnique
open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
variable {n E : Type} [DecidableEq n] [Fintype n] [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem corner_glue (B : Pairing n) (f : E → Filtration n) {S U : Set E}
    (hu : IsOpen U) (hs : U ⊆ closure S)
    (hl : ∀ x ∈ U, ∃ g : E → Filtration n, ∀ᶠ y in 𝓝 x,
      B.Positive (g y) ∧ Horizontal g y ∧ (y ∈ S → f y = g y)) :
    ∃ G : E → Filtration n, ∀ x ∈ U, B.Positive (G x) ∧ Horizontal G x ∧
      (x ∈ S → f x = G x) ∧
      ∀ g : E → Filtration n, (∀ᶠ y in 𝓝 x, B.Positive (g y) ∧ Horizontal g y ∧
        (y ∈ S → f y = g y)) → G =ᶠ[𝓝 x] g := by
  classical
  choose g hg using hl
  let G := fun x => if h : x ∈ U then g x h x else f x
  have hd : Dense (S ∪ Uᶜ) := by
    intro x
    by_cases hx : x ∈ U
    · exact closure_mono Set.subset_union_left (hs hx)
    · exact subset_closure (Or.inr hx)
  have uniq (x : E) (hx : x ∈ U) (k : E → Filtration n)
      (hk : ∀ᶠ y in 𝓝 x, B.Positive (k y) ∧ Horizontal k y ∧ (y ∈ S → f y = k y)) :
      G =ᶠ[𝓝 x] k := by
    filter_upwards [hu.mem_nhds hx,hk.eventually_nhds] with y hy hn
    rw [show G y = g y hy y by simp [G,hy]]
    suffices e : g y hy =ᶠ[𝓝 y] k from e.eq_of_nhds
    apply corner_agree hd ((hg y hy).mono fun _ h => ⟨h.1,h.2.1⟩)
      (hn.mono fun _ h => ⟨h.1,h.2.1⟩)
    filter_upwards [hg y hy,hn,hu.mem_nhds hy] with z hz hv hzu
    intro h
    have hzS : z ∈ S := h.resolve_right (not_not.mpr hzu)
    exact (hz.2.2 hzS).symm.trans (hv.2.2 hzS)
  refine ⟨G,fun x hx => ?_⟩
  have he := uniq x hx _ (hg x hx)
  have ha := (hg x hx).self_of_nhds
  exact ⟨he.eq_of_nhds.symm ▸ ha.1,ha.2.1.congr he.symm,
    fun h => (ha.2.2 h).trans he.eq_of_nhds.symm,uniq x hx⟩

#print axioms corner_glue
end Positive

