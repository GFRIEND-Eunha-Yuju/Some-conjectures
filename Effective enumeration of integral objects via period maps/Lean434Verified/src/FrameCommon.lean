import FrameAction
import FrameInertia
import CechStabilizer
import GaloisMatch
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open Q478.External
namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {b : Spec (CommRingCat.of qbar) ⟶ S}

theorem frame_common_fixed (K : IntermediateField ℚ ℂ) [NumberField K]
    (B n : ℕ) (hB : (NumberField.discr K).natAbs ≤ B)
    (F : d.Frame b)
    (hb : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ b = b)
    (hx : ∀ σ : GK K, Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ F.anchor = F.anchor)
    [Finite {G : d.Frame b // G.anchor = F.anchor}]
    (hn : Nat.card {G : d.Frame b // G.anchor = F.anchor} ≤ n)
    (hl : ∀ (p : Nat.Primes), B < p.val → ∀ (ι : qbar →+* Qpbar p),
      ∀ g : localGal K ι, g.val ∈ inertia p →
      ∃ x : Spec (CommRingCat.of (integers (Qpbar p))) ⟶ D.U,
        Spec.map (CommRingCat.ofHom (inertiaMap g.val)) ≫ x = x ∧
        Spec.map (CommRingCat.ofHom ι) ≫ F.anchor =
          Spec.map (CommRingCat.ofHom (algebraMap (integers (Qpbar p)) (Qpbar p))) ≫ x)
    (σ : GK K) (hσ : σ.val ∈ GK (commonField B (n * Module.finrank ℚ K))) :
    F.restrict _ (hb σ) = F := by
  letI : MulAction (GK K) {G : d.Frame b // G.anchor = F.anchor} := fiberAction K hb hx
  let t : {G : d.Frame b // G.anchor = F.anchor} := ⟨F,rfl⟩
  have ho : IsOpen (MulAction.stabilizer (GK K) t : Set (GK K)) := by
    convert frame_stabilizer_open K b F hb using 1
    ext τ
    exact ⟨fun h => congrArg Subtype.val (show τ • t = t from h), fun h => Subtype.ext h⟩
  refine congrArg Subtype.val (finite_arrows_fixed K B n hB hn t ho ?_ σ hσ)
  intro p hp ι g hg
  obtain ⟨x,hx',he⟩ := hl p hp ι g hg
  exact Subtype.ext (inertia_frame_fixed ι g.val hg x hx' F he (hb (resK K ι g)))

#print axioms frame_common_fixed
end Bridge434.Cech.Datum.Frame
