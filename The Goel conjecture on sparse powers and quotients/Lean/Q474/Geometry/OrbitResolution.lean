import Q474.Geometry.BigResolution
import OAI.NumberTheory.Transcendence.Geo.Smooth.Dimension
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Lift points of the character quotient, descend its exceptional set
along a dominant morphism, and combine the bounds over all strata. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K F : Type} [Field K] [Field F] {W X Y : Scheme.{0}}

/-- Passing from scheme morphisms to points does not change their field.
The last two equalities preserve the structure morphism and all coordinates. -/
theorem point_lift_off_exception (π : X ⟶ Sp K) (p : Y ⟶ X) (E : Set Y)
    (Z : Set X)
    (lift : ∀ (S : Scheme.{0}) (x : S ⟶ X), Set.range x ⊆ Zᶜ →
      ∃! y : S ⟶ Y, y ≫ p = x ∧ ∀ a : S, y a ∉ E)
    (x : X.pt F) (hx : x.support ∉ Z) :
    ∃! y : Y.pt F, p.pt y = x ∧ y.support ∉ E ∧
      (p ≫ π).pt y = π.pt x ∧ ∀ s : X.Raw, y.eval (p.rawMap s) = x.eval s := by
  have h : Set.range x.hom ⊆ Zᶜ := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a (IsLocalRing.closedPoint F)]
    exact hx
  obtain ⟨w, ⟨hw, he⟩, hw'⟩ := lift (Sp F) x.hom h
  let y : Y.pt F := ⟨w⟩
  have hy : p.pt y = x := Scheme.pt.ext hw
  refine ⟨y, ⟨hy, he _, ?_, ?_⟩, ?_⟩
  · rw [Scheme.pt.pt_comp, hy]
  · intro s
    rw [← Scheme.pt.eval_pt, hy]
  · intro z hz
    apply Scheme.pt.ext
    refine hw' z.hom ⟨congrArg Scheme.pt.hom hz.1, ?_⟩
    intro a
    rw [Subsingleton.elim a (IsLocalRing.closedPoint F)]
    exact hz.2.1

variable [CharZero K] [Algebra K F] [IsIntegral X]
  {α κ : Type} [Fintype α] [Fintype κ]

set_option maxHeartbeats 2200000 in
/-- Start with a dominant projection of a stratum to the closure of its
character quotient. An upstairs exception pulls back to a proper closed
subset of the original stratum, even when the projection has positive
dimensional fibres. -/
theorem projected_orbit_model (π : X ⟶ Sp K) [IsProjective π]
    (q : W ⟶ X) [IsDominant q] (T : X.Opens) (ht : (T : Set X).Nonempty)
    (x : α → F) (hx : ∀ i, x i ≠ 0)
    (e : minimalDifferenceLattice (genericEquations K x) ≃ₗ[ℤ] (κ → ℤ))
    (f : κ → X.Raw) (hf : ∀ i, X.RegOn T (f i))
    (hu : ∀ i z, z ∈ T → IsUnit (f i z)) :
    letI := π.spFn.toAlgebra
    ∀ σ : X.Fn →ₐ[K] F,
    (⊤ : IntermediateField K X.Fn).map σ =
      IntermediateField.adjoin K (Set.range (projectedCoordinates e x hx)) →
    (∀ i, σ (X.atGen (f i)) = projectedCoordinates e x hx i) →
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
      Resolves π (T : Set X)ᶜ p ∧ IsProjective p ∧
      Big (logCanonical (p ≫ π) (p ⁻¹' (T : Set X)ᶜ)) ∧
      ∀ E : Set Y, IsClosed E → E ≠ Set.univ →
        ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧
          ∀ {L : Type} [Field L] (z : W.pt L), z.support ∉ Z →
            ∃! y : Y.pt L, p.pt y = q.pt z ∧ y.support ∉ E ∪ p ⁻¹' (T : Set X)ᶜ ∧
              (p ≫ π).pt y = (q ≫ π).pt z ∧
              ∀ i, y.eval (p.rawMap (f i)) = z.eval (q.rawMap (f i)) := by
  let _ := π.spFn.toAlgebra
  intro σ hrange hcoord
  let t := fun i => X.atGen (f i)
  have hcomp : σ ∘ t = projectedCoordinates e x hx := funext hcoord
  have hgen : IntermediateField.adjoin K (Set.range t) = ⊤ := by
    apply IntermediateField.map_injective σ
    rw [IntermediateField.adjoin_map, ← Set.range_comp, hcomp, hrange]
  have hrig : NoEulerDirection (genericEquations K t) := by
    rw [← genericEquations_algHom σ t, hcomp]
    exact projected_generic_no_euler x hx e
  obtain ⟨Y, p, hr, hp, hb, lift⟩ := exists_big_open_model π T ht f hf hu hgen hrig
  refine ⟨Y, p, hr, hp, hb, ?_⟩
  intro E hc he
  obtain ⟨Z, hz, hn, _, h⟩ := lift E hc he
  obtain ⟨w, hw⟩ := q.denseRange.exists_mem_open hz.isOpen_compl (Set.nonempty_compl.mpr hn)
  refine ⟨q ⁻¹' Z, hz.preimage q.continuous, Set.nonempty_compl.mp ⟨w, hw⟩, ?_⟩
  intro L _ z hZ
  have hz' : (q.pt z).support ∉ Z := by rw [Scheme.pt.support_pt]; exact hZ
  obtain ⟨y, ⟨hy, hy', hπ, hf'⟩, hu'⟩ :=
    point_lift_off_exception π p _ Z h (q.pt z) hz'
  refine ⟨y, ⟨hy, hy', ?_, ?_⟩, ?_⟩
  · rw [hπ, Scheme.pt.pt_comp]
  · intro i
    rw [hf', Scheme.pt.eval_pt]
  · intro y' h'
    refine hu' y' ⟨h'.1, h'.2.1, ?_, ?_⟩
    · rw [Scheme.pt.pt_comp, h'.1]
    · intro s
      rw [← Scheme.pt.eval_pt, h'.1]

open TopologicalSpace Scheme.IdealSheafData

omit [IsIntegral X] [CharZero K] in
/-- A stratum represented by a closed immersion is tested on its own
points. No extension of the ground field is needed even for singular
or non-geometrically irreducible strata. -/
theorem orbit_bound_by_descent [NoetherianSpace X]
    (z : ℕ → X.pt K) (Z : Set X) (hz : IsClosed Z)
    (step : ∀ {Y : Scheme.{0}} [IsIntegral Y] (i : Y ⟶ X) [IsClosedImmersion i],
      Set.range i ⊆ Z →
      ∃ T : Set Y, IsClosed T ∧ T ≠ Set.univ ∧
        ∃ b : ℕ, ∀ m (y : Y.pt K), i.pt y = z m → y.support ∉ T → m ≤ b) :
    ∃ b : ℕ, ∀ m, (z m).support ∈ Z → m ≤ b := by
  suffices ∀ A : Closeds X, (A : Set X) ⊆ Z →
      ∃ b : ℕ, ∀ m, (z m).support ∈ A → m ≤ b from this ⟨Z, hz⟩ le_rfl
  intro A
  induction A using WellFoundedLT.induction with
  | ind A ih =>
    intro ha
    by_cases hem : ¬ (A : Set X).Nonempty
    · exact ⟨0, fun _ h => (hem ⟨_, h⟩).elim⟩
    replace hem := not_not.mp hem
    by_cases hp : IsPreirreducible (A : Set X)
    · obtain ⟨Y, i, hi, hcl, he⟩ :
          ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧
            Set.range i = (A : Set X) :=
        ⟨_, (vanishingIdeal A).subschemeι, integral_vanishingIdeal
          (show IsIrreducible (A : Set X) from ⟨hem, hp⟩), inferInstance, by simp⟩
      obtain ⟨T, hc, hn, b, hb⟩ := step i (he.le.trans ha)
      have hs : i '' T ⊆ (A : Set X) := (Set.image_subset_range i T).trans he.le
      have hlt : (⟨i '' T, i.isClosedEmbedding.isClosedMap T hc⟩ : Closeds X) < A := by
        refine lt_of_le_not_ge hs ?_
        intro h
        apply hn
        apply Set.eq_univ_of_forall
        intro y
        obtain ⟨w, hw, hw'⟩ := h (he.le (Set.mem_range_self y))
        exact i.isClosedEmbedding.injective hw' ▸ hw
      obtain ⟨d, hd⟩ := ih _ hlt (hs.trans ha)
      refine ⟨max b d, ?_⟩
      intro m hm
      obtain ⟨y, hy⟩ := he.ge hm
      obtain ⟨w, hw⟩ := IsClosedImmersion.exists_lift_of_reduced (z m).hom i (by
        rintro _ ⟨a, rfl⟩
        rw [Subsingleton.elim a (IsLocalRing.closedPoint K)]
        exact ⟨y, hy⟩)
      have hw' : i.pt (⟨w⟩ : Y.pt K) = z m := Scheme.pt.ext hw
      by_cases ht : y ∈ T
      · exact (hd m ⟨y, ht, hy⟩).trans (le_max_right _ _)
      · refine (hb m ⟨w⟩ hw' ?_).trans (le_max_left _ _)
        rw [← hw', Scheme.pt.support_pt] at hy
        rwa [← i.isClosedEmbedding.injective hy]
    · rw [isPreirreducible_iff_isClosed_union_isClosed] at hp
      push Not at hp
      obtain ⟨C, D, hc, hd, hcov, hC, hD⟩ := hp
      lift C to Closeds X using hc
      lift D to Closeds X using hd
      obtain ⟨b, hb⟩ := ih (A ⊓ C) (inf_lt_left.mpr hC) (Set.inter_subset_left.trans ha)
      obtain ⟨d, hd'⟩ := ih (A ⊓ D) (inf_lt_left.mpr hD) (Set.inter_subset_left.trans ha)
      refine ⟨max b d, ?_⟩
      intro m hm
      rcases hcov hm with h | h
      · exact (hb m ⟨hm, h⟩).trans (le_max_left _ _)
      · exact (hd' m ⟨hm, h⟩).trans (le_max_right _ _)

end Q474.Geometry
