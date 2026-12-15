import PositiveGaloisDescend
import PositiveGaloisSaturated

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith MvPolynomial
namespace Positive
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2600
set_option backward.isDefEq.respectTransparency false
variable (K : IntermediateField ℚ ℂ) [NumberField K] {k : ℕ}

theorem galois_equations_iff (f : Eqns k) :
    GaloisStable K f ↔ ∃ g : List (MvPolynomial (Fin k) K),
      points (g.map (MvPolynomial.map (inclQbar K).toRingHom)) = points f := by
  refine ⟨galois_equations K f, ?_⟩
  rintro ⟨g, hg⟩ σ x hx
  rw [← hg] at hx ⊢
  refine ((mem_galoisCut σ _ x).mp ?_).2
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hx p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have e : σ.val.symm.toRingHom.comp (inclQbar K).toRingHom = (inclQbar K).toRingHom := by
    apply RingHom.ext
    intro a
    exact (mem_GK K).mp (σ⁻¹).property (inclQbar K a) a.property
  rw [MvPolynomial.map_map, e]
  exact hx _ (List.mem_map_of_mem hr)

variable {K} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {U A B : Type} [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
  {d w : ℕ} (T : Chart D U A B d w k)
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

theorem saturated_over_base {f : Eqns k} (hf : Valid T b f) :
    ∃ g : List (MvPolynomial (Fin k) K),
      let u := g.map (MvPolynomial.map (inclQbar K).toRingHom)
      Valid T b u ∧ Saturated T u ∧ points u ⊆ points f := by
  obtain ⟨u, hv, hs, hg, hsub⟩ := stable_saturated T b hf
  obtain ⟨g, he⟩ := galois_equations K u hg
  refine ⟨g, ?_⟩
  dsimp only
  unfold Valid Saturated
  rw [he]
  exact ⟨hv, hs, hsub⟩

#print axioms galois_equations_iff
#print axioms saturated_over_base
end
end Positive
