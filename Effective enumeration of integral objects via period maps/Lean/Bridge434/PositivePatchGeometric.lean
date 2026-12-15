import PositivePatchImages
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible

open AlgebraicGeometry OAI.NumberTheory.EffectiveVojta
open CategoryTheory hiding IsPreconnected
namespace Positive
set_option maxHeartbeats 800000

private theorem geom_an_connected {Y S : Scheme.{0}} (q : Y ⟶ S)
    [LocallyOfFiniteType q] [GeometricallyIrreducible q] (b : S.pt ℂ) :
    ConnectedSpace (q.An b) := by
  have hi : IrreducibleSpace ↥(Limits.pullback q b.hom) :=
    GeometricallyIrreducible.geometrically_irreducibleSpace _ _ _ (.of_hasPullback q b.hom)
  exact (q.connected_an_fiber b).mpr inferInstance

private theorem geom_open_connected {X Y S : Scheme.{0}} [Subsingleton S]
    (π : X ⟶ S) [LocallyOfFiniteType π] [GeometricallyIrreducible π]
    (i : Y ⟶ X) [IsOpenImmersion i] (u : Y) (b : S.pt ℂ) :
    ConnectedSpace ((i ≫ π).An b) := by
  have hs : Surjective (i ≫ π) := ⟨fun y => ⟨u, Subsingleton.elim _ y⟩⟩
  have hg : GeometricallyIrreducible (i ≫ π) := inferInstance
  exact geom_an_connected (i ≫ π) b

private theorem geom_open_preconnected {X Y S : Scheme.{0}} [Subsingleton S]
    (π : X ⟶ S) [LocallyOfFiniteType π] [GeometricallyIrreducible π]
    (i : Y ⟶ X) [IsOpenImmersion i] (b : S.pt ℂ) :
    IsPreconnected ((π.anSupport b) ⁻¹' Set.range i) := by
  rcases isEmpty_or_nonempty ↥Y with h | h
  · have he : Set.range i = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro _ ⟨y,_⟩
      exact h.false y
    rw [he,Set.preimage_empty]
    exact isPreconnected_empty
  have hc := geom_open_connected π i (Classical.choice h) b
  rw [← i.range_an_support (π := i ≫ π) (π' := π) (s := b) rfl]
  exact isPreconnected_range (i.continuous_an rfl)

private theorem patch_coord_continuous {K : Type} [Field K]
    {X : Scheme.{0}} {π : X ⟶ Sp K} (P : Patch π) (b : (Sp K).pt ℂ) :
    ContinuousOn (fun x : π.An b => P.ev x.val) ((π.anSupport b) ⁻¹' (P.U : Set X)) := by
  intro x hx
  have h : ContinuousAt (fun y : π.An b => P.ev y.val) x := by
    refine continuousAt_pi.mpr fun i => ?_
    exact (Scheme.pt.continuousAt_eval (x := x.val) (P.reg i _ hx)).comp
      continuous_subtype_val.continuousAt
  exact h.continuousWithinAt

theorem patch_geometric {M : IntermediateField ℚ ℂ} [NumberField M]
    {X : Scheme.{0}} {π : X ⟶ Sp M} [LocallyOfFiniteType π]
    [GeometricallyIrreducible π] (P : Patch π) : IsPreconnected (complexImage P) := by
  let b := Sp.pt (algebraMap M ℂ)
  have h := geom_open_preconnected π P.aff.fromSpec b
  rw [P.aff.range_fromSpec] at h
  have he : complexImage P =
      (fun y : π.An b => P.ev y.val) '' ((π.anSupport b) ⁻¹' (P.U : Set X)) := by
    ext z
    constructor
    · rintro ⟨y,hy,hu,rfl⟩
      exact ⟨⟨y,hy⟩,hu,rfl⟩
    · rintro ⟨y,hu,rfl⟩
      exact ⟨y.val,y.property,hu,rfl⟩
  rw [he]
  exact h.image _ (patch_coord_continuous P b)

end Positive
