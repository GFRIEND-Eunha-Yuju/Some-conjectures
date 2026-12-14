import OAI.NumberTheory.Vojta.Geometry.Birational.Existence
import OAI.NumberTheory.Vojta.Geometry.Birational.IsomorphismLocus
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
In the dimension descent the interior of the projective closure can itself
be singular. Only the inverse image of the exterior is marked. The smaller
open used to lift points is allowed to depend on the closed exception.
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {X Y : Scheme.{0}}

/-- No proper closed subset of the source of a separated birational morphism
of integral schemes can have an image containing the generic point. -/
theorem genericPoint_notMem_birat_image [IsIntegral X] [IsIntegral Y]
    {p : Y ⟶ X} [IsSeparated p] (hb : Birat p)
    {E : Set Y} (hc : IsClosed E) (he : E ≠ Set.univ) :
    genericPoint X ∉ p '' E := by
  let W : Y.Opens := ⟨Eᶜ, hc.isOpen_compl⟩
  have hd : Dense (W : Set Y) := W.isOpen.dense (Set.nonempty_compl.mpr he)
  obtain ⟨V, hv, _, hsub⟩ := hb.exists_dense_open_preimage_subset hd
  obtain ⟨x, hx⟩ := hv.nonempty
  have hg := (genericPoint_specializes x).mem_open V.isOpen hx
  rintro ⟨y, hy, hpy⟩
  have h : y ∈ p ⁻¹ᵁ V := show p y ∈ V by rw [hpy]; exact hg
  exact (show y ∉ E from hsub h) hy

attribute [local instance] IsProjective.isProper

/-- Under a projective resolution the image of an upstairs exception can
be discarded together with the singular locus and the original exterior.
Every scheme-valued point outside this union lifts uniquely, with image
avoiding both the marked boundary and the chosen exception. -/
theorem openModel [IsIntegral X] {k : Type} [Field k] [CharZero k]
    (π : X ⟶ Sp k) [IsProjective π] (T : X.Opens) (ht : (T : Set X).Nonempty) :
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
      Resolves π (T : Set X)ᶜ p ∧ IsProjective p ∧
      IsIso (p ∣_ (π.smoothLocus ⊓ T)) ∧
      ∀ E : Set Y, IsClosed E → E ≠ Set.univ →
        let F := ((π.smoothLocus ⊓ T : X.Opens) : Set X)ᶜ ∪ p '' E
        IsClosed F ∧ F ≠ Set.univ ∧ ¬ (T : Set X) ⊆ F ∧
          ∀ (Z : Scheme.{0}) (z : Z ⟶ X), Set.range z ⊆ Fᶜ →
            ∃! w : Z ⟶ Y, w ≫ p = z ∧ ∀ a : Z, w a ∉ E ∪ p ⁻¹' (T : Set X)ᶜ := by
  have hne : (T : Set X)ᶜ ≠ Set.univ := by
    obtain ⟨x, hx⟩ := ht
    intro h
    exact (show x ∈ (T : Set X)ᶜ by rw [h]; trivial) hx
  obtain ⟨Y, p, hr, hi⟩ := exists_resolves_projective π T.isOpen.isClosed_compl hne
  have hproj : IsProjective p := (IsProjective.comp_iff p π).mp hr.projective
  have := hr.integral
  let U := π.smoothLocus ⊓ T
  have hiso : IsIso (p ∣_ U) := by
    have eqT : (⟨((T : Set X)ᶜ)ᶜ, T.isOpen.isClosed_compl.isOpen_compl⟩ : X.Opens) = T := by
      ext x
      change x ∈ ((T : Set X)ᶜ)ᶜ ↔ x ∈ (T : Set X)
      simp
    rw [eqT] at hi
    exact hi
  have hloc : U ≤ isoLocus p := isIso_restrict_iff.mp hiso
  refine ⟨Y, p, hr, hproj, hiso, ?_⟩
  intro E hc he
  let F := (U : Set X)ᶜ ∪ p '' E
  have hT : genericPoint X ∈ T := by
    obtain ⟨x, hx⟩ := ht
    exact (genericPoint_specializes x).mem_open T.isOpen hx
  have hU : genericPoint X ∈ U := ⟨π.genericPoint_mem_smoothLocus_of_perfectField, hT⟩
  have hg : genericPoint X ∉ F :=
    fun h => h.elim (fun h' => h' hU) (genericPoint_notMem_birat_image hr.birat hc he)
  refine ⟨U.isOpen.isClosed_compl.union (p.isClosedMap _ hc),
    Set.nonempty_compl.mp ⟨genericPoint X, hg⟩, fun h => hg (h hT), ?_⟩
  intro Z z hz
  have hzU : ∀ a : Z, z a ∈ U := by
    intro a
    by_contra h
    exact hz (Set.mem_range_self a) (Or.inl h)
  have hsub : Set.range z ⊆ isoLocus p := by
    rintro _ ⟨a, rfl⟩
    exact hloc (hzU a)
  obtain ⟨w, hw, hu⟩ := existsUnique_lift_of_range_subset_isoLocus z hsub
  refine ⟨w, ⟨hw, ?_⟩, fun v hv => hu v hv.1⟩
  intro a
  have eq : p (w a) = z a := by rw [← Scheme.Hom.comp_apply, hw]
  rintro (h | h)
  · exact hz (Set.mem_range_self a) (Or.inr ⟨w a, h, eq⟩)
  · exact h (show p (w a) ∈ T by rw [eq]; exact (hzU a).2)

end Q474.Geometry
