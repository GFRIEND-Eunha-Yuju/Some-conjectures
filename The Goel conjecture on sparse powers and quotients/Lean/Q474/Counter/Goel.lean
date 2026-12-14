import Q474.Counter.AtlasCode
import Q474.Counter.AtlasPass
import Q474.Counter.AtlasBound
import Q474.Geometry.LineSemi
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
set_option synthInstance.maxSize 6000
variable {K α : Type} [Field K] [Fintype α] {k m n : ℕ}


set_option maxHeartbeats 6500000 in
theorem effective_patch_graph : EffectivePatchGraph := by
  have bound := atlas_bound (effective_torus_nonzero effective_prime_open)
  unfold EffectivePatchGraph
  eff_intro' α K a rel w n p d hgen ha hr hw hind hp hd hpos
  eff_obtain k er := can_equiv_fin (Bool × Option α)
  · eff
  eff_obtain m eb := can_equiv_fin (Option (Option α))
  · eff
  let r := er.symm
  let b := eb.symm
  eff_have : getE (fun i => r i)
  · unfold r; eff
  eff_have : getE (fun i => r.symm i)
  · unfold r; eff
  eff_have : getE (fun i => b.symm i)
  · unfold b; eff
  obtain ⟨e,he',hπ,hφ,hmem⟩ := torus_open (K := K) (α := Option α)
  have he : e ≫ (target (orbitShape b) (base (Sp K))).π = Sp.map singleZeroRingHom := by
    change e ≫ prod.fst ≫ 𝟙 (Sp K) = _
    rw [Category.comp_id,hπ]
  let P := fun (Y U : SchFT K) (j : U ⟶ Y) => ∃ z : AtlasCode U Y r b,
    atlasPass r b e he p j z
  have cover : ∃ z : DisplayedMap K, P z.1.obj z.2.1.obj z.2.2 :=
    (displayedMap_exists P).mpr (atlas_exists r b e he hφ hmem p hp hd)
  eff_have : enumerate (DisplayedMap K)
  · unfold DisplayedMap
    eff
  eff_have : ESCH K U Y, enumerate (AtlasCode U Y r b)
  · eff_intro' U Y
    eff_apply enumerate_atlas α K U Y k m r b <;> eff
  eff_have : ESCH K U Y, INPUT (j : U ⟶ Y) (z : AtlasCode U Y r b),
      semi (atlasPass r b e he p j z)
  · eff_intro' U Y j z
    eff_apply semi_atlasPass α K U Y a rel k m r b n p j z hgen ha hr e he hφ <;> eff
  eff_obtain y hy := can_search _ _ cover
  · eff
  · eff_intro y
    unfold P
    eff_apply can_semi_exists <;> eff
  unfold P at hy
  eff_obtain z hz := can_search _ _ hy
  · eff
  · eff
  eff_apply bound α K y.2.1.obj y.1.obj a rel k m r b n p y.2.2 z w d hgen ha hr e he hφ
    hw hind (fun i => (hp i).ne_zero) hpos hz <;> eff

open Q474.Arithmetic.StackField
theorem goel_original_answers : OriginalAnswers :=
  answers_of_graph effective_patch_graph

end
end Q474.Counter
