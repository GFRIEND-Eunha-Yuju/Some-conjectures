import EtaleGeometricFinite
import EtaleGeometricFrame

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech.Datum.Frame

set_option maxHeartbeats 800000

theorem geometric_finite {k : Type} [Field k] [IsAlgClosed k]
    {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [QuasiCompact D.t]
    {a : A ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
    (b : Spec (CommRingCat.of k) ⟶ S) : Finite (d.Frame b) := by
  obtain ⟨z, rfl⟩ := Q478.External.etale_surjective_lift (K := k) a b
  haveI := Q478.External.etale_geometric_finite D.t (z ≫ d.obj)
  exact Finite.of_injective (d.localTrivialization z) (d.localTrivialization z).injective

theorem geometric_card {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω]
    (i : k →+* Ω) {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D] [QuasiCompact D.t]
    {a : A ⟶ S} [Etale a] [Surjective a] (d : Datum D a)
    (b : Spec (CommRingCat.of k) ⟶ S) :
    Finite (d.Frame (Spec.map (CommRingCat.ofHom i) ≫ b)) ∧
    Nat.card (d.Frame (Spec.map (CommRingCat.ofHom i) ≫ b)) = Nat.card (d.Frame b) := by
  haveI := geometric_finite d b
  let e := Equiv.ofBijective _ (geometric_bijective i d b)
  exact ⟨Finite.of_injective e.symm e.symm.injective, Nat.card_congr e.symm⟩

#print axioms geometric_card
end Bridge434.Cech.Datum.Frame
