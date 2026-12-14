import Q474.Decision.TargetFirst
import Q474.Geometry.AtlasPatch
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

/-! A graph relation over all local rings gives the graph equations on
the numbered patches. The latter only require extension fields. -/
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Decision.FieldCode
open Q474.Geometry
noncomputable section
variable {K : Type} [Field K] {X Y : SchFT K}

theorem atlas_graph (a : K) (s : AGAtlas X) (t : AGAtlas Y) (f : X ⟶ Y)
    (i : Fin s.n) (j : Fin t.n)
    {ps : List (MvPolynomial (Fin (s.chart i).P.n ⊕ Fin (t.chart j).P.n) K)}
    {qs : List Poly}
    (hp : PP.Codes (PP.equations ps) (s.onCharts t f i j))
    (hq : EncodesPolys a (targetFirst ps) qs) :
    GraphEqs (atlasPatch (t.chart j)) (atlasPatch (s.chart i)) f.hom a qs := by
  intro F _ _ y hb hy xs hlen
  let c := s.chart i
  let d := t.chart j
  obtain ⟨v,rfl⟩ : ∃ v : Fin c.P.n → F, List.ofFn v = xs := by
    change xs.length = c.P.n at hlen
    rw [← hlen]
    exact ⟨_,List.ofFn_get xs⟩
  obtain ⟨z,rfl⟩ := (Scheme.pt.mem_range_pt_iff d.f.hom y).mpr hy
  have hz : d.P.obj.π.pt z = Sp.pt (algebraMap K F) := (d.f.pt_over z).symm.trans hb
  have he : (atlasPatch d).coord (d.f.hom.pt z) = List.ofFn (d.P.atPt z) :=
    congrArg List.ofFn (atlasPatch_ev d z)
  change (∀ q ∈ qs, Poly.eval q (algebraMap K F a)
    ((atlasPatch d).coord (d.f.hom.pt z) ++ List.ofFn v) = 0) ↔ _
  rw [he,hq.graph_iff hp (algebraMap K F) v (d.P.atPt z)]
  simp only [AGAtlas.onCharts,Sum.elim_comp_inl,Sum.elim_comp_inr]
  constructor
  · rintro ⟨u,z',hu,heq,hx,hy'⟩
    have hz' : d.P.obj.π.pt z' = Sp.pt (algebraMap K F) := by
      rw [← d.f.pt_over,← heq,f.pt_over,c.f.pt_over]
      exact hu
    have hez : z = z' := d.P.pt_ext (hz.trans hz'.symm) hy'
    subst z'
    exact ⟨c.f.hom.pt u,(Scheme.pt.mem_range_pt_iff ..).mp ⟨u,rfl⟩,heq,
      congrArg List.ofFn ((atlasPatch_ev c u).trans hx.symm)⟩
  · rintro ⟨x,hx,heq,hcoord⟩
    obtain ⟨u,rfl⟩ := (Scheme.pt.mem_range_pt_iff c.f.hom x).mpr hx
    have hu : c.P.obj.π.pt u = Sp.pt (algebraMap K F) := by
      rw [← c.f.pt_over,← f.pt_over,heq]
      exact hb
    refine ⟨u,z,hu,heq,?_,rfl⟩
    exact (List.ofFn_inj.mp hcoord).symm.trans (atlasPatch_ev c u)

attribute [local instance] effective_geometry

set_option maxHeartbeats 1400000 in
theorem effective_atlas_graph :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤) (_ : Rational.Relation a rel),
      ESCH K X Y, INPUT (s : AGAtlas X) (t : AGAtlas Y) (f : X ⟶ Y)
        (i : Fin s.n) (j : Fin t.n), FIND qs : List Poly,
        GraphEqs (atlasPatch (t.chart j)) (atlasPatch (s.chart i)) f.hom a qs) := by
  eff_intro' K a rel hgen hr X Y s t f i j
  eff_obtain ps hp := AtlasBridge.toGraphEquations K X Y s t f i j
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain qs hq := effective_write_targetFirst K a rel hgen hr
    (s.chart i).P.n (t.chart j).P.n ps
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use qs
  · eff
  exact atlas_graph a s t f i j hp hq

end
end Q474.Decision.FieldCode
