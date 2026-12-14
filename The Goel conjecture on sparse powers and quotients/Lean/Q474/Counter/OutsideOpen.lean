import Q474.Geometry.ContactEquations
import Q474.Geometry.EffectiveGraph
import OAI.NumberTheory.EffectiveVojta.HomogeneousExceptionalEquation

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Geometry Q474.Decision Q474.Decision.FieldCode
namespace Q474.Counter
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData ambientIdeal_data
  effective_graph_polynomial
set_option synthInstance.maxSize 4000

set_option maxHeartbeats 2500000 in
theorem effective_outside :
    Can (EFIELD K, ESCH K Y, INPUT (s : Shape) (f : Y ⟶ target s (base (Sp K)))
      (i : Fin s.n) (a : K) (p : Poly), ALL (hf : IsClosedImmersion f.hom),
      getE (((shapeEmbedding f hf).patch i).outside a p)) := by
  eff_intro' K Y s f i a p hf
  eff_have : getE (p.homogenizeAndExtend i)
  · eff_apply (eff_iff_computable.mpr Cut.primrec_homogeneous.to_comp) (i.val,p)
    eff
  obtain ⟨hh,he⟩ := ProjectiveEmbedding.cuts_iff.mp
    ((shapeEmbedding f hf).cuts_homogenizeAndExtend a i p)
  erw [shape_inclusion] at he
  change _ = f.hom ⁻¹' ((ambientIdeal s [(p.homogenizeAndExtend i).val a s.n] hh).support :
    Set (target s (base (Sp K))).X) at he
  eff_have : setData Y ((((shapeEmbedding f hf).patch i).outside a p : Set Y.X)ᶜ)
  · rw [he]
    eff
  eff_apply SubAPI.ofSet K Y _ _ <;> try eff
  eff_change setData Y (((shapeEmbedding f hf).patch i).outside a p : Set Y.X)
  rw [← compl_compl (((shapeEmbedding f hf).patch i).outside a p : Set Y.X)]
  eff

set_option maxHeartbeats 2500000 in
theorem effective_double_outside :
    Can (EFIELD K, ESCH K Y, INPUT (s : Shape) (f : Y ⟶ target s (base (Sp K)))
      (i : Fin s.n) (a : K) (p q : Poly) (W : Y.X.Opens), ALL (hf : IsClosedImmersion f.hom),
      getE (W ⊓ (((shapeEmbedding f hf).patch i).outside a p ⊓
        ((shapeEmbedding f hf).patch i).outside a q))) := by
  eff_intro' K Y s f i a p q W hf
  eff_have : getE (((shapeEmbedding f hf).patch i).outside a p)
  · eff_apply effective_outside K Y s f i a p hf <;> eff
  eff_have : getE (((shapeEmbedding f hf).patch i).outside a q)
  · eff_apply effective_outside K Y s f i a q hf <;> eff
  eff_apply SubAPI.ofSet K Y _ _ <;> try eff
  eff_change setData Y ((W : Set Y.X) ∩ ((((shapeEmbedding f hf).patch i).outside a p : Set Y.X) ∩
    (((shapeEmbedding f hf).patch i).outside a q : Set Y.X)))
  eff

end
end Q474.Counter
