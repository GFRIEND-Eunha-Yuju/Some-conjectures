import CechAtlas
import EtaleGeometricFinite

open AlgebraicGeometry CategoryTheory Bridge434.Cech
namespace ZeroJoin

theorem finite_arrows {S : Scheme.{0}} (D : Atlas S) [QuasiCompact D.t]
    {k : Type} [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ D.U) :
    Finite {a : Spec (CommRingCat.of k) ⟶ D.R // a ≫ D.t = x} :=
  Q478.External.etale_geometric_finite D.t x

end ZeroJoin
