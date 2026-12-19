import FrameDescent
import FrameDiscr
import IntPadicAnchor
import EtaleFrameUniform

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta Q478.External
namespace Bridge434.Cech.Datum.Frame
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {b : Spec (CommRingCat.of qbar) ⟶ S}

theorem affine_frame_descent (K : IntermediateField ℚ ℂ) [NumberField K]
    (α : K) (c : Coeff) (hc : c.Represents α) (values : List Coeff)
    {R : Type} [CommRing R] (φ : R →+* K)
    {T : Set R} (hT : Algebra.adjoin ℤ T = ⊤)
    (hv : ∀ s ∈ T, ∃ v ∈ values, φ s = v.eval α)
    (i : Spec (CommRingCat.of R) ⟶ D.U) (F : d.Frame b)
    (hs : F.anchor = Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar K)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ) ≫ i)
    (B n : ℕ)
    (hp : badPrimeJointBound ([(c,values)],0) ≤ B)
    [Finite {G : d.Frame b // G.anchor = F.anchor}]
    (hn : Nat.card {G : d.Frame b // G.anchor = F.anchor} ≤ n) :
    let M := commonField B (n * Module.finrank ℚ K)
    let π := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)
    ∃ (y : Spec (CommRingCat.of M) ⟶ S) (h : π ≫ y = b),
      ∃! G : d.Frame y, G.restrict π h = F := by
  have hx (σ : GK K) : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ F.anchor = F.anchor := by
    rw [hs, ← Category.assoc, galois_match_base K σ]
  have hb (σ : GK K) : Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫ b = b := by
    rw [← F.anchor_over, ← Category.assoc, hx]
  have hB : (NumberField.discr K).natAbs ≤ B := by
    apply (coded_discr α c hc).trans
    apply le_trans _ hp
    simp only [badPrimeJointBound, badPrimeListBound, List.foldr_cons, List.foldr_nil, badBound]
    omega
  exact frame_common_descent K B n hB F hb hx hn
    (intPadic_anchor _ 0 B hp K K le_rfl α c hc values (by simp) φ hT hv (D := D) i F.anchor hs)

#print axioms affine_frame_descent
end Bridge434.Cech.Datum.Frame


