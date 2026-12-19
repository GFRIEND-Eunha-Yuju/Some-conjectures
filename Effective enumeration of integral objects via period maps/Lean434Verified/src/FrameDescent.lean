import FrameCommon
import IntSchemeFixed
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

theorem frame_common_descent (K : IntermediateField ℚ ℂ) [NumberField K]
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
    : let M := commonField B (n * Module.finrank ℚ K)
      let π := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)
      ∃ (y : Spec (CommRingCat.of M) ⟶ S) (h : π ≫ y = b),
        ∃! G : d.Frame y, G.restrict π h = F := by
  let M := commonField B (n * Module.finrank ℚ K)
  let π := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)
  haveI : Nonempty {G : d.Frame b // G.anchor = F.anchor} := ⟨⟨F,rfl⟩⟩
  have hn' : 1 ≤ n := Nat.card_pos.trans_le hn
  have incl : K ≤ M := lift_le_common K K le_rfl B _ (by
    simpa using Nat.mul_le_mul_right (Module.finrank ℚ K) hn') hB (fun _ _ _ => rfl)
  have sub : GK M ≤ GK K := fun σ hσ => (mem_GK K).mpr fun x h =>
    (mem_GK M).mp hσ x (incl h)
  obtain ⟨y, hy, _⟩ := int_scheme_fixed_unique M b (fun σ hσ => hb ⟨σ,sub hσ⟩)
  refine ⟨y, hy, ?_⟩
  subst b
  apply descend_galois_fixed M F
  intro σ
  exact frame_common_fixed K B n hB F hb hx hn hl ⟨σ.val,sub σ.property⟩ σ.property

#print axioms frame_common_descent
end Bridge434.Cech.Datum.Frame
