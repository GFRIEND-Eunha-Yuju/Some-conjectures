import IntNecessaryOver
import EtaleGeometricFrame
import FrameBaseChange
import FieldJointTable

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
  {p : Nat.Primes} (ι : qbar →+* Qpbar p)
  {Y : Scheme.{0}} {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {a : Y ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a] {d : Datum D a}
  (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
  (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))

theorem positive_local_over (g : localInertia K ι) :
    Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) ≫ jointBase K ≫ b =
      jointBase K ≫ b := by
  have h : Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) ≫ jointBase K =
      jointBase K := by
    unfold jointBase jointMap
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact congrArg (fun y : qbar => (y : ℂ))
      ((mem_GK K).mp ((mem_localGal K ι).mp g.property.2) (inclQbar K x) x.property)
  rw [← Category.assoc, h]

include hb in
theorem positive_local_frame (δ : Datum D a) (hv : ¬ ∀ u ∈ s, u ∈ (finPlace K ι).asIdeal) :
    ∃ (G : δ.Frame (jointBase K ≫ b))
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      Spec.map (CommRingCat.ofHom ι) ≫ G.anchor =
        Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z ∧
      ∀ g : localInertia K ι, G.restrict _ (positive_local_over K s ι b g) = G := by
  obtain ⟨u, hu, hs⟩ := intNecessaryBase K s p ι hv
  have hy : Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ u =
      Spec.map (CommRingCat.ofHom ι) ≫ jointBase K ≫ b := by
    rw [hs b hb, ← Category.assoc]
    exact congrArg (fun t => t ≫ b)
      (Spec.map_comp (CommRingCat.ofHom (inclQbar K).toRingHom) (CommRingCat.ofHom ι))
  obtain ⟨H, z, hz, hH⟩ := Datum.Frame.intNecessary_at ι δ u
    (intNecessaryBase_fixed K s p ι u hu) _ hy
  obtain ⟨G, hG⟩ := (Datum.Frame.geometric_bijective ι δ (jointBase K ≫ b)).surjective H
  change G.restrict (Spec.map (CommRingCat.ofHom ι)) rfl = H at hG
  subst H
  refine ⟨G, z, (G.anchor_pull _ rfl).symm.trans hz, ?_⟩
  intro g
  obtain ⟨_, hsur, hflat⟩ := field_fpqc ι
  have he : Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (resQ ι g.val).toRingHom) =
      Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ι) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r)) (comp_resQ ι g.val)
  apply Datum.Frame.fixed_of_base_change G _ _ _ (positive_local_over K s ι b g) he
  exact hH g _

#print axioms positive_local_frame
end
end Q478.External
