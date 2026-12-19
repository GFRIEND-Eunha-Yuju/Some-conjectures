import HermiteStabilizer
import CechPointFixed

open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External
open scoped Topology
namespace Bridge434.Cech
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2000

noncomputable def positivePointAction (K : IntermediateField ℚ ℂ) [NumberField K]
    (W : Scheme.{0}) : MulAction (GK K) (Spec (CommRingCat.of qbar) ⟶ W) where
  smul σ x := Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x
  one_smul x := by
    have he : Spec.map (CommRingCat.ofHom (1 : GK K).val.toRingHom) =
        𝟙 (Spec (CommRingCat.of qbar)) := Spec.map_id _
    change Spec.map (CommRingCat.ofHom (1 : GK K).val.toRingHom) ≫ x = x
    rw [he, Category.id_comp]
  mul_smul σ τ x := by
    change Spec.map (CommRingCat.ofHom (σ * τ).val.toRingHom) ≫ x =
      Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom τ.val.toRingHom) ≫ x
    rw [← Category.assoc, ← Spec.map_comp]
    rfl

theorem positive_orbit_fixed (K : IntermediateField ℚ ℂ) [NumberField K]
    (B n : ℕ) (hB : (NumberField.discr K).natAbs ≤ B)
    {W : Scheme.{0}} (x : Spec (CommRingCat.of qbar) ⟶ W)
    (T : Set (Spec (CommRingCat.of qbar) ⟶ W)) (ht : T.Finite) (hn : Nat.card T ≤ n)
    (hx : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x ∈ T)
    (hu : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal K ι, g.val ∈ inertia p →
        Spec.map (CommRingCat.ofHom (resK K ι g).val.toRingHom) ≫ x = x)
    (ho : ∀ᶠ σ : GK K in 𝓝 1, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ x = x) :
    ∀ σ : GQ, σ ∈ GK (commonField B (n * Module.finrank ℚ K)) →
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x = x := by
  letI := positivePointAction K W
  have hi : (MulAction.stabilizer (GK K) x).index ≤ n := by
    rw [MulAction.index_stabilizer]
    have hs : MulAction.orbit (GK K) x ⊆ T := by
      rintro _ ⟨σ, rfl⟩
      exact hx σ
    letI := ht.fintype
    exact (Nat.card_le_card_of_injective (Set.inclusion hs) (Set.inclusion_injective hs)).trans hn
  have hopen : IsOpen (MulAction.stabilizer (GK K) x : Set (GK K)) :=
    Subgroup.isOpen_of_mem_nhds _ ho
  intro σ hσ
  obtain ⟨τ, hτ, he⟩ := common_fixes_relative K B n hB
    (MulAction.stabilizer (GK K) x) hopen hi hu hσ
  change τ.val = σ at he
  subst σ
  exact hτ

#print axioms positive_orbit_fixed
end Bridge434.Cech
