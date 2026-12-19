import GaloisMatchField
import GaloisMatchDiag
import GaloisMatchFpqc
import GaloisMatchCover

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace Bridge434.Cech.Datum.Frame

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1600

variable {S A : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} {d : Datum D a}
  (M : IntermediateField ℚ ℂ) [NumberField M]
  {b : Spec (CommRingCat.of M) ⟶ S}

variable (F : d.Frame ((Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)) ≫ b))
  (fixed : ∀ σ : GK M, F.restrict (Spec.map (CommRingCat.ofHom σ.val.toRingHom))
    (by rw [← Category.assoc, galois_match_base M σ]) = F)

include fixed in
theorem matching_of_galois_fixed : F.Matching := by
  intro W i j x hi hj e
  apply Q478.GaloisMatch.eq_of_fromSpecResidueField _ _ D.t
  · rw [F.target, F.target]
  intro w
  let r := W.fromSpecResidueField w
  obtain ⟨σ, hσ⟩ := galois_match_field M (r ≫ i) (r ≫ j)
    (by rw [Category.assoc, Category.assoc, e])
  have hr : (r ≫ i) ≫ (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)) ≫ b = (r ≫ x) ≫ a := by
    rw [Category.assoc, hi, Category.assoc]
  have hval := congrArg (fun G : d.Frame ((Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)) ≫ b) => G.val (r ≫ i) (r ≫ x) hr) (fixed σ)
  dsimp only [restrict] at hval
  rw [F.natural, F.natural]
  refine hval.symm.trans ?_
  congr 1
  exact hσ.symm

include fixed in
theorem descend_galois_fixed [GroupoidLaws D] :
    ∃! G : d.Frame b, G.restrict (Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)) rfl = F := by
  obtain ⟨hq, hs, hf⟩ := field_fpqc (IntermediateField.inclusion (nf_le_qbar M)).toRingHom
  exact F.fpqc_sheaf (matching_of_galois_fixed M F fixed)

#print axioms descend_galois_fixed
end Bridge434.Cech.Datum.Frame



