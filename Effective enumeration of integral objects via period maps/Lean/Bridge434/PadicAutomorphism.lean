import PadicAtlas
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
noncomputable section
variable {p : Nat.Primes}

def inertiaMap (g : GQp p) : integers (Qpbar p) →+* integers (Qpbar p) :=
  MulSemiringAction.toRingHom (GQp p) (integers (Qpbar p)) g

theorem inertiaMap_residue (g : GQp p) (hg : g ∈ inertia p) :
    (IsLocalRing.residue _).comp (inertiaMap g) =
      IsLocalRing.residue (integers (Qpbar p)) := by
  ext x
  change IsLocalRing.residue _ (g • x) = _
  rw [IsLocalRing.ResidueField.residue_smul]
  exact mem_inertia.mp hg _

theorem inertiaMap_field (g : GQp p) :
    (algebraMap (integers (Qpbar p)) (Qpbar p)).comp (inertiaMap g) =
      g.toRingEquiv.toRingHom.comp (algebraMap (integers (Qpbar p)) (Qpbar p)) := by
  rfl

#print axioms inertiaMap_residue
end
end Q478.External
