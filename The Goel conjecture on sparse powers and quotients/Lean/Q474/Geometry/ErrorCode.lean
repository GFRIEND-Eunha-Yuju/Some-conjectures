import Q474.Geometry.ErrorPresentation
import Q474.Geometry.SegreTuple
import Q474.Geometry.ThreeSlices

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open Q474.Decision Q474.Decision.FieldCode
namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData effective_graph_polynomial
set_option synthInstance.maxSize 4000

set_option maxHeartbeats 2500000 in
theorem semi_error_code :
    Can (EFIELD K, ESCH K Y, INPUT (a : K) (s : Shape)
      (f : Y ⟶ target s (base (Sp K))) (t : Shape) (g : Y ⟶ target t (base (Sp K)))
      (j : Fin t.n) (v : HeightCode), ALL (hg : IsClosedImmersion g.hom),
      semi (errorCode a f ((shapeEmbedding g hg).patch j) v)) := by
  eff_intro' K Y a s f t g j v hg
  eff_have : enumerate (MvPolynomial (Fin t.n) K)
  · eff_change enumerate (AddMonoidAlgebra K (Fin t.n →₀ ℕ))
    eff
  eff_change semi (∃ (w : Fin s.n → MvPolynomial (Fin t.n) K) (ps qs : List Poly),
    PolynomialTuple ((shapeEmbedding g hg).patch j)
      (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) w ∧
    ps.map (fun p => p.val a t.n) = List.ofFn w ∧
    qs.map (fun p => p.val a t.n) = List.ofFn (fun _ : Fin 1 => (1 : MvPolynomial (Fin t.n) K)) ∧
    v = (Recipe.literal [] ps,Recipe.literal [] qs))
  eff_apply can_semi_exists
  · eff_change enumerate (Fin s.n → MvPolynomial (Fin t.n) K)
    eff
  eff_intro w
  eff_apply can_semi_exists
  · eff
  eff_intro ps
  eff_apply can_semi_exists
  · eff
  eff_intro qs
  eff_apply can_semi_and
  · eff_apply semi_polynomial_tuple K Y t s g f j w hg <;> eff
  eff_intro _
  unfold Recipe.literal
  eff

set_option maxHeartbeats 2200000 in
theorem effective_error_code :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (a : K) (rel : List Rational.Code) (s : Shape)
        (f : Y ⟶ target s (base (Sp K))) (t : Shape) (g : Y ⟶ target t (base (Sp K)))
        (j : Fin t.n), ALL (hg : IsClosedImmersion g.hom)
        (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel)
        (_ : ∃ w, PolynomialTuple ((shapeEmbedding g hg).patch j)
          (fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))) w),
      FIND v : HeightCode, errorCode a f ((shapeEmbedding g hg).patch j) v) := by
  eff_intro' K Y a rel s f t g j hg ha hr hw
  eff_search
  · exact errorCode_exists a rel ha hr f _ hw
  · eff
  · eff_intro v
    eff_apply semi_error_code K Y a s f t g j v hg <;> eff

theorem errorCode_complete {K : Type} [Field K] [NumberField K] {Y : SchFT K}
    [IsIntegral Y.X] [IsProjective Y.π] {s : Shape} (a : K) (rel : List Rational.Code)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (f : Y ⟶ target s (base (Sp K)))
    {R U : Y.X.Line} {n m : ℕ} (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw)
    (hrg : R.Generates r) (hug : U.Generates u) :
    ∃ (t : Shape) (g : Y ⟶ target t (base (Sp K))) (hg : IsClosedImmersion g.hom)
      (j : Fin t.n) (b : Fin n → MvPolynomial (Fin t.n) K)
      (c : Fin m → MvPolynomial (Fin t.n) K) (v : HeightCode),
      (((shapeEmbedding g hg).patch j).U : Set Y.X).Nonempty ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) r b ∧
      PolynomialTuple ((shapeEmbedding g hg).patch j) u c ∧
      errorCode a f ((shapeEmbedding g hg).patch j) v := by
  let w := fun i => (coordMap f).rawMap (PSpace.X (s.enum.symm i))
  obtain ⟨l,q,e,ρ,hz⟩ := segre_tuple Y r u w hrg hug (error_generates f)
  obtain ⟨t,g,hg,rfl⟩ := shape_of_embedding (X := Y) e
  obtain ⟨y⟩ := (inferInstance : Nonempty Y.X)
  obtain ⟨Q,hQ,hyQ⟩ := (shapeEmbedding g hg).patches_cover y
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hQ
  obtain ⟨b,c,v,hb,hc,hv⟩ := three_slices (e := shapeEmbedding g hg) j q r u w ρ hz
  obtain ⟨code,he⟩ := errorCode_exists a rel ha hr f ((shapeEmbedding g hg).patch j) ⟨v,hv⟩
  exact ⟨t,g,hg,j,b,c,code,⟨y,hyQ⟩,hb,hc,he⟩

end
end Q474.Geometry
