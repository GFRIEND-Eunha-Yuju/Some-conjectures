import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import OAI.NumberTheory.Transcendence.Geo.Point.Local

open AlgebraicGeometry CategoryTheory Limits
namespace Positive
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

variable {S S' X X' : Scheme.{0}} {π : X ⟶ S} {π' : X' ⟶ S'}
  {b : X' ⟶ X} {f : S' ⟶ S}

private theorem irred_after_field_lift (sq : IsPullback b π' π f)
    [GeometricallyIrreducible π'] {L Ω : Type} [Field L] [Field Ω]
    {y : Sp L ⟶ S} {Z : Scheme.{0}} {a : Z ⟶ X} {p : Z ⟶ Sp L}
    (sy : IsPullback a p π y) (r : Sp Ω ⟶ Sp L) (t : Sp Ω ⟶ S')
    (w : r ≫ y = t ≫ f) : IrreducibleSpace Z := by
  have hs : Surjective r := ⟨fun z => ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ z⟩⟩
  have he : IsPullback (pullback.fst p r ≫ a) (pullback.snd p r) π (t ≫ f) := by
    rw [← w]
    exact (IsPullback.of_hasPullback p r).paste_horiz sy
  let d := sq.lift (pullback.fst p r ≫ a) (pullback.snd p r ≫ t)
    (by rw [Category.assoc (pullback.snd p r) t f]; exact he.w)
  have hd : IsPullback d (pullback.snd p r) π' t := by
    refine IsPullback.of_right ?_ (sq.lift_snd ..) sq
    unfold d
    rw [sq.lift_fst]
    exact he
  have hI : IrreducibleSpace ↥(pullback p r) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace t d _ hd
  exact (pullback.fst p r).surjective.irreducibleSpace (pullback.fst p r).continuous

theorem descend_irred_surjective (sq : IsPullback b π' π f)
    [Surjective f] [GeometricallyIrreducible π'] : GeometricallyIrreducible π := by
  constructor
  intro L _ y Z a p sy
  obtain ⟨z,_⟩ := (pullback.fst y f).surjective (IsLocalRing.closedPoint L)
  let u := (pullback y f).fromSpecResidueField z
  exact irred_after_field_lift sq sy (u ≫ pullback.fst y f) (u ≫ pullback.snd y f)
    (by rw [Category.assoc,Category.assoc,pullback.condition])

theorem descend_irred {F M : Type} [Field F] [Field M] {σ : F →+* M}
    {ρ : X ⟶ Sp F} {ρ' : X' ⟶ Sp M}
    (sq : IsPullback b ρ' ρ (Sp.map σ)) [GeometricallyIrreducible ρ'] :
    GeometricallyIrreducible ρ := by
  have hs : Surjective (Sp.map σ) :=
    ⟨fun z => ⟨IsLocalRing.closedPoint M, Subsingleton.elim _ z⟩⟩
  exact descend_irred_surjective sq

end Positive
