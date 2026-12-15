import GaloisMatchCocycle

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech.Datum.Frame
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

def naturalAction (K M : Type) [Field K] [Field M] [Algebra K M]
    {S A : Scheme.{0}} {D : Atlas S} {a : A ⟶ S} (d : Datum D a)
    (b : Spec (CommRingCat.of K) ⟶ S) :
    MulAction (M ≃ₐ[K] M) (d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ b)) where
  smul σ F := F.restrict _ (galois_over (b := b) σ)
  one_smul F := by
    change F.restrict _ (galois_over (b := b) (1 : M ≃ₐ[K] M)) = F
    have e : Spec.map (CommRingCat.ofHom (1 : M ≃ₐ[K] M).toRingHom) =
        𝟙 (Spec (CommRingCat.of M)) := Spec.map_id _
    exact Eq.trans (by congr 1) F.restrict_id
  mul_smul σ τ F := by
    change F.restrict _ (galois_over (b := b) (σ * τ)) =
      (F.restrict _ (galois_over (b := b) τ)).restrict _ (galois_over (b := b) σ)
    rw [restrict_comp]
    congr 1
    rw [← Spec.map_comp] <;> rfl

#print axioms naturalAction
end
end Bridge434.Cech.Datum.Frame
