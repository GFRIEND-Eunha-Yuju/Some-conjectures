import OAI.NumberTheory.Transcendence.Geo.Spread.Unif
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation

open Filter CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Spread

namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Preorder I] [IsDirectedOrder I] {c : I}
    {S : Tower (WithTop I)} [S.Good]
    {X N Z : ∀ i : Scope c, SFT (S.obj i.idx)}
    {UX : Unif S X} {UN : Unif S N} {UZ : Unif S Z}
    {f : ∀ i, X i ⟶ Z i} {p : ∀ i, N i ⟶ Z i}

theorem spread_iso (hf : UX.Hom UZ f) (hp : UN.Hom UZ p)
    (h : IsIso (pullback.snd (p ⊤).hom (f ⊤).hom)) :
    ∀ᶠ i in stages (Scope c), IsIso (pullback.snd (p i).hom (f i).hom) := by
  have hfp (i : Scope c) : IsFP (p i).hom := Unif.hom_fp i (p i) UN
  have hc := Tower.Cartesian.pb_snd hf.cartesian.natural hp.cartesian
  have : (Tower.pb hp.cartesian.natural hf.cartesian.natural).Good :=
    hc.good_of_qcqs
      (fun i => inferInstanceAs (QuasiCompact (pullback.snd (p i).hom (f i).hom)))
      (fun i => inferInstanceAs (QuasiSeparated (pullback.snd (p i).hom (f i).hom)))
  exact hc.spread (@IsIso Scheme.{0} _)
    (fun i => inferInstanceAs (LocallyOfFinitePresentation
      (pullback.snd (p i).hom (f i).hom))) h

#print axioms spread_iso
end Positive
