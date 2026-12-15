import PositiveResolveRETFull
import PositiveNFFinite
open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem proper_factor {T N : SchFT ℂ} (q : T ⟶ N) [IsProper q.hom] [Smooth T.π] :
    ∃ (B : SchFT ℂ) (v : T ⟶ B) (p : B ⟶ N), v ≫ p = q ∧
      IsFinite p.hom ∧ IsProper v.hom ∧ IntegralLLP v.hom ∧
      ∀ {s : (Sp ℂ).pt ℂ} (b : B.pt s), ConnectedSpace ↥((v.pt : T.pt s → B.pt s) ⁻¹' {b}) := by
  have hs : Smooth (q.hom ≫ N.π) := by rw [q.over]; infer_instance
  have hf := nf_fromNormalization q.hom N.π
  have ht : IsSFT (q.hom.fromNormalization ≫ N.π) := by constructor <;> infer_instance
  let B : SchFT ℂ := ⟨q.hom.normalization,q.hom.fromNormalization ≫ N.π⟩
  let p : B ⟶ N := ⟨q.hom.fromNormalization,rfl⟩
  let v : T ⟶ B := ⟨q.hom.toNormalization,by
    change q.hom.toNormalization ≫ q.hom.fromNormalization ≫ N.π = _
    rw [← Category.assoc, q.hom.toNormalization_fromNormalization, q.over]⟩
  have hv : IsProper (q.hom.toNormalization ≫ q.hom.fromNormalization) := by
    rw [q.hom.toNormalization_fromNormalization]
    infer_instance
  have hp : IsProper v.hom := IsProper.of_comp q.hom.toNormalization q.hom.fromNormalization
  have hl : IntegralLLP v.hom := IntegralLLP.toNormalization q.hom
  exact ⟨B,v,p,SFT.Hom.ext q.hom.toNormalization_fromNormalization,hf,hp,hl,
    fun {s} b => retFiber v s b (resolveFiberFull v.hom hl b.val)⟩

#print axioms proper_factor
end Positive
