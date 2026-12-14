import Q474.Geometry.FiberPoint
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP AtlasProof
noncomputable section

variable {K : Type} [Field K] {X Y : SchFT K}
    (P Q : AP K) (t : P.obj ⟶ X) (p : Y ⟶ X)
    {s : Shape} (u : Q.obj ⟶ target s (base (Sp K)))
    (g : Y ⟶ target s (base (Sp K)))

set_option maxHeartbeats 1500000 in
theorem fiber_equations_exist (hg : IsClosedImmersion g.hom) :
    ∃ l, Codes (equations l) (fiberPred P Q t p u g) := by
  let E := both P Q
  have h := (solves_both ..).mp E.solves
  obtain ⟨x,x₀,x₁⟩ := (P.exists_pt_iff ..).mpr h.1
  obtain ⟨y,y₀,y₁⟩ := (Q.exists_pt_iff ..).mpr h.2
  letI := fiberInclusion_closed P t p g hg
  obtain ⟨l,H⟩ := closed_point_tests (fiberInclusion P t p g) (fiberPoint P Q u x y)
  choose poly eq using E.quot_surjective
  use E.rels ++ l.map poly
  intro A _ _ ρ a
  rw [holds_equations,List.forall_mem_append,List.forall_mem_map]
  change E.Solves ρ a ∧ _ ↔ _
  have hs : fiberPred P Q t p u g ρ a → E.Solves ρ a := by
    rintro ⟨v,w,_,_,_,hv,hw⟩
    exact (solves_both ..).mpr
      ⟨(P.exists_pt_iff ..).mp ⟨v.1,v.2,hv.symm⟩,
       (Q.exists_pt_iff ..).mp ⟨w.1,w.2,hw.symm⟩⟩
  refine Iff.trans (and_congr_right fun k => ?_) ⟨fun h => h.2, fun h => ⟨hs h,h⟩⟩
  simp only [← E.lift_quot ρ a k,eq,H]
  obtain ⟨pb,pa⟩ := baseChange_coord P x₀ x₁ k
  obtain ⟨qb,qa⟩ := baseChange_coord Q y₀ y₁ k
  have he : (fiberPoint P Q u x y).map (E.lift ρ a k) =
      fiberPoint P Q u (x.map (E.lift ρ a k)) (y.map (E.lift ρ a k)) := by
    apply Scheme.pt.ext
    simp [fiberPoint,Scheme.pt.map,prod.comp_lift]
  let v : P.obj.pt (Sp.pt ρ) := ⟨_,pb⟩
  let w : Q.obj.pt (Sp.pt ρ) := ⟨_,qb⟩
  rw [he,fiberPoint_iff P Q t p u g v w]
  constructor
  · rintro ⟨z,hz,hz'⟩
    exact ⟨v,w,z,hz,hz',pa.symm,qa.symm⟩
  · rintro ⟨v',w',z,hz,hz',hv,hw⟩
    have ev : v = v' := Subtype.ext (P.pt_ext (pb.trans v'.2.symm) (pa.trans hv))
    have ew : w = w' := Subtype.ext (Q.pt_ext (qb.trans w'.2.symm) (qa.trans hw))
    exact ⟨z,ev.symm ▸ hz,ew.symm ▸ hz'⟩

attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData fiberPred_epp

theorem fiber_equations :
    Can (EFIELD k, ESCH k U V, INPUT (D E : AP k) (i : D.obj ⟶ U) (r : V ⟶ U)
      (a : Shape) (j : E.obj ⟶ target a (base (Sp k))) (f : V ⟶ target a (base (Sp k))),
      ALL (_ : IsClosedImmersion f.hom), FIND l, Codes (equations l) (fiberPred D E i r j f)) := by
  eff_intro' k U V D E i r a j f hf
  eff_search
  · exact fiber_equations_exist D E i r j f hf
  · eff
  · eff

end
end Q474.Geometry
