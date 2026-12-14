import Q474.Geometry.QueryBound
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode Q474.Arithmetic

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData
set_option synthInstance.maxSize 3000

set_option maxHeartbeats 5000000 in
theorem effective_prime_open_of_queries (C : QueryCertificate) (sound : QuerySound C)
    (complete : QueryComplete C) (test : QuerySemi C) : EffectivePrimeOpen := by
  unfold EffectivePrimeOpen
  eff_intro' ι k a rel g hgen ha hr hg hind s hn hp
  eff_apply projection_search ι k a rel g s hgen ha hr hg hind hn hp (queryTest C a rel s)
    (queryTest.complete C sound complete a rel hgen ha hr g s)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff_intro' U V p t f J i hu hv hs hproj hf he
    unfold queryTest
    eff_apply can_semi_exists
    · eff_apply projection_queries k t.n <;> eff
    eff_intro z
    eff_apply (semi_queryHit C sound test) ι k a rel s hgen ha hr U V p t f J i hu hv hs hproj hf he z <;> eff
  · eff_intro' U V p t f J i hu hv hs hproj hf he h
    eff_apply (queryTest_bound C sound test) ι k a rel g s hgen ha hr hg hind U V p t f J i
      hu hv hs hproj hf he h <;> eff

theorem effective_torus_nonzero_of_queries (C : QueryCertificate) (sound : QuerySound C)
    (complete : QueryComplete C) (test : QuerySemi C) : EffectiveTorusNonzero :=
  effective_torus_nonzero (effective_prime_open_of_queries C sound complete test)

end
end Q474.Geometry



