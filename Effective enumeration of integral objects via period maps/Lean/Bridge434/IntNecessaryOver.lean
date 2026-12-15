import IntNecessaryBase
import IntNecessaryLift
import IntLocalRestrict

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Q478.External
namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2300
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable {K M : IntermediateField ℚ ℂ} [NumberField K] [NumberField M] [Algebra K M]
  (hi : ∀ y : K, (algebraMap K M y : ℂ) = (y : ℂ))
  {p : Nat.Primes} (ι : qbar →+* Qpbar p)

include hi in
theorem intNecessary_comp :
    Spec.map (CommRingCat.ofHom (emb M ι)) ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) =
      Spec.map (CommRingCat.ofHom (emb K ι)) := by
  have h : (emb M ι).comp (algebraMap K M) = emb K ι := by
    apply RingHom.ext
    intro x
    change ι (inclQbar M (algebraMap K M x)) = ι (inclQbar K x)
    exact congrArg ι (Subtype.ext (hi x))
  rw [← Spec.map_comp]
  exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) h

theorem intNecessary_at {S Y : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
    {a : Y ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
    (u : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ S)
    (hu : ∀ g : localInertia K ι, Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ u = u)
    (y : Spec (CommRingCat.of (Qpbar p)) ⟶ S)
    (hy : Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ u = y) :
    ∃ (G : d.Frame y) (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      G.anchor = Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z ∧
      ∀ (g : localInertia K ι) hb,
        G.restrict (Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom)) hb = G := by
  subst y
  obtain ⟨z,_,_,G,hs,hG⟩ := intNecessary_lift K ι d u hu
  exact ⟨G,z ≫ d.obj,hs,fun g _ => hG g⟩

include hi in
theorem intNecessary_over (s : List (𝓞 K)) {Y : Scheme.{0}}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
    {a : Y ⟶ (placeOpen K s).toScheme} [Etale a] [Surjective a] (d : Datum D a)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
    (hb : b ≫ (placeOpen K s).ι = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))
    (hv : ¬ ∀ a ∈ s, a ∈ (finPlace K ι).asIdeal) :
    ∃ (G : d.Frame (Spec.map (CommRingCat.ofHom (emb M ι)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b))
      (z : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U),
      G.anchor = Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ z ∧
      ∀ (g : localInertia K ι) h,
        G.restrict (Spec.map (CommRingCat.ofHom g.val.toRingEquiv.toRingHom)) h = G := by
  obtain ⟨u,hu,hs⟩ := intNecessaryBase K s p ι hv
  apply intNecessary_at ι d u (intNecessaryBase_fixed K s p ι u hu)
  rw [hs b hb, ← Category.assoc, intNecessary_comp hi ι]

#print axioms intNecessary_over
end
end Bridge434.Cech.Datum.Frame
