import FrameAffine
import EtaleFrameCard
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

theorem arrow_table_descent (K : IntermediateField ℚ ℂ) [NumberField K]
    (α : K) (c : Coeff) (hc : c.Represents α) (values : List Coeff)
    {R : Type} [CommRing R] (φ : R →+* K)
    {T : Set R} (hT : Algebra.adjoin ℤ T = ⊤)
    (hv : ∀ s ∈ T, ∃ v ∈ values, φ s = v.eval α)
    (i : Spec (CommRingCat.of R) ⟶ D.U) (F : d.Frame b)
    (hs : F.anchor = Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar K)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom φ) ≫ i)
    (B n : ℕ)
    (hp : badPrimeJointBound ([(c,values)],0) ≤ B)
    (r : Fin n ≃ {u : Spec (CommRingCat.of qbar) ⟶ D.R // u ≫ D.t = F.anchor}) (N : ℕ) (hn : n ≤ N) :
    let M := commonField B (N * Module.finrank ℚ K)
    let π := Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)
    ∃ (y : Spec (CommRingCat.of M) ⟶ S) (h : π ≫ y = b),
      ∃! G : d.Frame y, G.restrict π h = F := by
  let f : {G : d.Frame b // G.anchor = F.anchor} → Fin n := fun G =>
    let a := (F.anchorFiberEquiv (z := F.anchor) rfl).symm G
    r.symm ⟨a.val,a.property.2⟩
  have hf : Function.Injective f := by
    intro G H h
    apply (F.anchorFiberEquiv (z := F.anchor) rfl).symm.injective
    apply Subtype.ext
    have hh := congrArg Subtype.val (r.symm.injective h)
    exact hh
  haveI := Finite.of_injective f hf
  apply affine_frame_descent K α c hc values φ hT hv i F hs B N hp
  exact le_trans (by simpa using Nat.card_le_card_of_injective f hf) hn

#print axioms arrow_table_descent
end Bridge434.Cech.Datum.Frame

