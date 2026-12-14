import Q474.Geometry.AssembledQuery
import Q474.Geometry.QueryCertificate
import Q474.Geometry.EffectiveGraph

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Effective
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data
  realizesIdeal_semi effective_graph_polynomial effective_joinIndex

variable {K : Type} [Field K] {X Y : SchFT K} {s t : Shape}

def assemblyEquations (a : K) (rel : List Rational.Code)
    (f : X ⟶ target s (base (Sp K))) (p : Y ⟶ X) (g : Y ⟶ target t (base (Sp K)))
    (i : Fin s.n) (j : Fin t.n) (J : Y.X.IdealSheafData) (d : ℕ) (h v : HeightCode)
    (z : ProjectionQuery K s.n) : Prop :=
  ∃ (u w ps E : List Poly) (B : Fin t.n → List (MvPolynomial (Fin s.n ⊕ Fin t.n) K)),
    realizesIdeal s f.hom.ker (u.map fun q => q.val a s.n) ∧
    realizesIdeal t g.hom.ker (w.map fun q => q.val a t.n) ∧
    realizesIdeal t (Y.closedImm J ≫ g).hom.ker (ps.map fun q => q.val a t.n) ∧
    quotientFiberCodes f p g i B ∧
    E.map (fun q => q.val a (s.n + t.n)) = (B j).map (MvPolynomial.rename (joinIndex s.n t.n)) ∧
    z = (EqProjective.chart (s.n,u) i, E, t.n, chartPacket rel (t.n,w) j h v ps d, d,
      ⟨t.n,ps.map (fun q => q.val a t.n),B⟩)

theorem list_poly_exists [NumberField K] {a : K} {rel : List Rational.Code}
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    {n : ℕ} (B : List (MvPolynomial (Fin n) K)) :
    ∃ l : List Poly, l.map (fun q => q.val a n) = B := by
  choose q h using Poly.val_surjective (primitiveCoeff_represents ha hr) n
  exact ⟨B.map q,by simp [List.map_map,Function.comp_def,h]⟩

set_option maxHeartbeats 1600000 in
theorem assemblyEquations_exists [NumberField K] (a : K) (rel : List Rational.Code)
    (ha : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (hr : Rational.Relation a rel)
    (f : X ⟶ target s (base (Sp K))) (p : Y ⟶ X) (g : Y ⟶ target t (base (Sp K)))
    (i : Fin s.n) (j : Fin t.n) (J : Y.X.IdealSheafData) (d : ℕ) (h v : HeightCode)
    (hg : IsClosedImmersion g.hom) :
    ∃ z, assemblyEquations a rel f p g i j J d h v z := by
  obtain ⟨U,hU⟩ := ideal_has_equations s f.hom.ker
  obtain ⟨W,hW⟩ := ideal_has_equations t g.hom.ker
  obtain ⟨P,hP⟩ := ideal_has_equations t (Y.closedImm J ≫ g).hom.ker
  obtain ⟨u,rfl⟩ := list_poly_exists ha hr U
  obtain ⟨w,rfl⟩ := list_poly_exists ha hr W
  obtain ⟨ps,rfl⟩ := list_poly_exists ha hr P
  choose B hB using fun l : Fin t.n =>
    fiber_equations_exist (standardAP K s i) (standardAP K t l)
      (standardMap K s i) (p ≫ f) (standardMap K t l) g hg
  obtain ⟨E,hE⟩ := list_poly_exists ha hr ((B j).map (MvPolynomial.rename (joinIndex s.n t.n)))
  exact ⟨_,u,w,ps,E,B,hU,hW,hP,hB,hE,rfl⟩

end
end Q474.Geometry


