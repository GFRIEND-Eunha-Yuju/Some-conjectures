import CechOpenPlace
import IntPadic

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local

namespace Bridge434.Cech
noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

variable (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
    (p : Nat.Primes) (ι : qbar →+* Qpbar p)

def intNecessaryRing : 𝓞 K →+* integers (Qpbar p) :=
  ((emb K ι).comp (algebraMap (𝓞 K) K)).codRestrict (integers (Qpbar p)) fun a => by
    apply mem_integers.mpr
    change ‖emb K ι (a : K)‖ ≤ 1
    rw [← abv_finPlace]
    exact (finPlace K ι).abv_le_one a

theorem intNecessaryClosed :
    Spec.map (CommRingCat.ofHom (intNecessaryRing K p ι))
      (IsLocalRing.closedPoint (integers (Qpbar p))) =
        (⟨(finPlace K ι).asIdeal, inferInstance⟩ : PrimeSpectrum (𝓞 K)) := by
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  change intNecessaryRing K p ι a ∈ IsLocalRing.maximalIdeal (integers (Qpbar p)) ↔
    a ∈ (finPlace K ι).asIdeal
  rw [mem_maximalIdeal_iff_norm, ← FinPlace.abv_lt_one_iff, abv_finPlace]
  rfl

theorem intNecessaryBase (hv : ¬ ∀ a ∈ s, a ∈ (finPlace K ι).asIdeal) :
    ∃ x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ (placeOpen K s).toScheme,
      x ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (intNecessaryRing K p ι)) ∧
      ∀ f : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme,
        f ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) →
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ x =
          Spec.map (CommRingCat.ofHom (emb K ι)) ≫ f := by
  let t := Spec.map (CommRingCat.ofHom (intNecessaryRing K p ι))
  have hc : t (IsLocalRing.closedPoint (integers (Qpbar p))) ∈ Set.range (placeOpen K s).ι := by
    unfold t
    rw [intNecessaryClosed K p ι]
    exact (placeOpen_iff K s (finPlace K ι)).mp hv
  have hr : Set.range t ⊆ Set.range (placeOpen K s).ι := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map t.continuous).mem_open
      (placeOpen K s).ι.opensRange.2 hc
  have ht := IsOpenImmersion.lift_fac (placeOpen K s).ι t hr
  refine ⟨IsOpenImmersion.lift (placeOpen K s).ι t hr, ht, ?_⟩
  intro f hf
  apply (cancel_mono (placeOpen K s).ι).mp
  rw [Category.assoc, ht, Category.assoc, hf]
  unfold t
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

open Q478.External OAI.NumberTheory.EffectiveVojta

theorem intNecessaryBase_fixed
    (x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ (placeOpen K s).toScheme)
    (hx : x ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (intNecessaryRing K p ι)))
    (g : localInertia K ι) :
    Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ x = x := by
  have he : (inertiaMap g.val).comp (intNecessaryRing K p ι) = intNecessaryRing K p ι := by
    apply RingHom.ext
    intro a
    apply Subtype.ext
    let j := (IntermediateField.inclusion (nf_le_qbar K)).toRingHom
    change g.val (ι (j (a : K))) = ι (j (a : K))
    have hfix := (mem_GK K).mp ((mem_localGal K ι).mp g.property.2)
      (j (a : K)) (a : K).property
    exact (resQ_apply ι g.val (j (a : K))).symm.trans (congrArg ι hfix)
  apply (cancel_mono (placeOpen K s).ι).mp
  rw [Category.assoc, hx, ← Spec.map_comp]
  exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) he

#print axioms intNecessaryBase
#print axioms intNecessaryBase_fixed
end
end Bridge434.Cech
