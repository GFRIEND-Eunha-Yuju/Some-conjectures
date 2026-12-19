import CechPointFixed

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open scoped Topology

namespace Bridge434.Cech
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem positive_orbit_eventually (K : IntermediateField ℚ ℂ) [NumberField K]
    {W : Scheme.{0}} (x : Spec (CommRingCat.of qbar) ⟶ W)
    (T : Set (Spec (CommRingCat.of qbar) ⟶ W)) (ht : T.Finite)
    (hx : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x ∈ T) :
    ∀ᶠ σ : GK K in 𝓝 1, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x := by
  classical
  obtain ⟨A, i, hi, hy, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x (IsLocalRing.closedPoint qbar)) (U := ⊤) (by simp)
  have hr : Set.range x ⊆ Set.range i := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map x.continuous).mem_open
      i.opensRange.2 hy
  let u := IsOpenImmersion.lift i x hr
  have hu : u ≫ i = x := IsOpenImmersion.lift_fac i x hr
  let φ := Spec.preimage u
  have hφ : Spec.map φ = u := Spec.map_preimage _
  have hall : ∀ᶠ σ : GK K in 𝓝 1, ∀ y ∈ T,
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = y → y = x := by
    apply (Filter.eventually_all_finite ht).mpr
    intro y _
    by_cases h : ∃ τ : GK K, Spec.map (CommRingCat.ofHom τ.val.toRingHom) ≫ x = y
    · obtain ⟨τ, rfl⟩ := h
      by_cases he : ∀ a : A, τ.val (φ.hom a) = φ.hom a
      · have hf : φ ≫ CommRingCat.ofHom τ.val.toRingHom = φ := by
          ext a
          exact congrArg (fun t : qbar => (t : ℂ)) (he a)
        apply Filter.Eventually.of_forall
        intro σ _
        rw [← hu, ← Category.assoc, ← hφ, ← Spec.map_comp, hf]
      push Not at he
      obtain ⟨a, ha⟩ := he
      filter_upwards [eventually_fix K (φ.hom a)] with σ hσ
      intro hst
      have hm : Spec.map (φ ≫ CommRingCat.ofHom σ.val.toRingHom) =
          Spec.map (φ ≫ CommRingCat.ofHom τ.val.toRingHom) := by
        apply (cancel_mono i).mp
        rw [Spec.map_comp, Spec.map_comp, hφ, Category.assoc, Category.assoc, hu]
        exact hst
      have hf : φ ≫ CommRingCat.ofHom σ.val.toRingHom =
          φ ≫ CommRingCat.ofHom τ.val.toRingHom :=
        congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hm)
      have hv : σ.val (φ.hom a) = τ.val (φ.hom a) :=
        congrArg (fun f => f.hom a) hf
      exact (ha (hv.symm.trans hσ)).elim
    · exact Filter.Eventually.of_forall fun σ hσ => (h ⟨σ, hσ⟩).elim
  filter_upwards [hall] with σ hσ
  exact hσ _ (hx σ) rfl

#print axioms positive_orbit_eventually
end Bridge434.Cech

