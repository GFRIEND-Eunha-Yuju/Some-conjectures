import Q474.Geometry.EffectiveGeometry
import OAI.NumberTheory.EffectiveVojta.PatchGraphEquations
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry
noncomputable section
variable {K : Type} [Field K] {X : SchFT K} (c : AGChart X)

def chartRaw (i : Fin c.P.n) : X.X.Raw :=
  (c.f.hom.rawMap_surjective (c.P.coord i)).choose

theorem chartRaw_spec (i : Fin c.P.n) :
    c.f.hom.rawMap (chartRaw c i) = c.P.coord i :=
  (c.f.hom.rawMap_surjective (c.P.coord i)).choose_spec

theorem chartRaw_regular (i : Fin c.P.n) : X.X.RegOn c.U (chartRaw c i) := by
  rintro _ ⟨x,rfl⟩
  rw [← c.f.hom.regAt_rawMap_iff,chartRaw_spec]
  exact c.P.regOn_coord i _ trivial

theorem chartRaw_generates : AChart.Gen X.π (chartRaw c) c.U := by
  intro s hs
  let x : X.X.pt c.P.eqns.Ring := ⟨c.f.hom⟩
  have hb : (X.π.pt x).toRingHom = c.P.eqns.base := by
    change (⟨c.f.hom ≫ X.π⟩ : (Sp K).pt c.P.eqns.Ring).toRingHom = _
    rw [c.f.over,c.P.obj_π]
    exact Sp.toRingHom_pt _
  have hc (i : Fin c.P.n) : x.Reads (chartRaw c i) (c.P.eqns.gen i) := chartRaw_spec c i
  obtain ⟨b,hb'⟩ := x.exists_reads_of_reg (s := s) fun y => hs _ ⟨y,rfl⟩
  obtain ⟨p,rfl⟩ := c.P.eqns.quot_surjective b
  have h := x.reads_eval₂ X.π _ _ hc p
  rw [hb] at h
  change x.Reads _ (eval₂Hom c.P.eqns.base c.P.eqns.gen p) at h
  rw [c.P.eqns.eval₂Hom_gen] at h
  refine ⟨p,?_⟩
  rintro _ ⟨y,rfl⟩
  exact (c.f.hom.bijective_mapOs y).injective (congrFun (h.trans hb'.symm) y)

def atlasPatch : Patch X.π where
  U := c.U
  aff := isAffineOpen_opensRange c.f.hom
  n := c.P.n
  z := chartRaw c
  reg := chartRaw_regular c
  gen := chartRaw_generates c

theorem atlasPatch_ev {A : Type} [CommRing A] [IsLocalRing A] (x : c.P.obj.X.pt A) :
    (atlasPatch c).ev (c.f.hom.pt x) = c.P.atPt x := by
  change (fun i : Fin c.P.n => (c.f.hom.pt x).eval (chartRaw c i)) = c.P.atPt x
  funext i
  change (c.f.hom.pt x).eval (chartRaw c i) = _
  rw [Scheme.pt.eval_pt,chartRaw_spec,c.P.eval_coord]

end
end Q474.Geometry
