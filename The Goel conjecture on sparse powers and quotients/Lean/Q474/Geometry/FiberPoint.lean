import Q474.Geometry.FiberTest
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP AtlasProof
noncomputable section

variable {K : Type} [Field K] {X Y Z : SchFT K}
    (P Q : AP K) (t : P.obj ⟶ X) (p : Y ⟶ X)
    (q : Q.obj ⟶ Z) (f : Y ⟶ Z)

def fiberPred : Pred K (SumVars P Q) :=
  fun _ _ _ ρ a => ∃ (x : P.obj.pt (Sp.pt ρ)) (y : Q.obj.pt (Sp.pt ρ))
    (z : Y.pt (Sp.pt ρ)), p.pt z = t.pt x ∧ f.pt z = q.pt y ∧
      a ∘ Sum.inl = P.atPt x.1 ∧ a ∘ Sum.inr = Q.atPt y.1

attribute [local instance] effective_geometry
@[local effect] theorem fiberPred_epp :
    Can (EFIELD k, ESCH k U V W, INPUT (D E : AP k) (i : D.obj ⟶ U) (r : V ⟶ U)
      (j : E.obj ⟶ W) (h : V ⟶ W), epp (fiberPred D E i r j h)) := by
  eff_intro' k U V W D E i r j h
  eff_symbolic
  unfold fiberPred
  eff

variable {s : Shape} (u : Q.obj ⟶ target s (base (Sp K)))
  (g : Y ⟶ target s (base (Sp K)))

def fiberPoint {A : Type} [CommRing A] (x : P.obj.X.pt A) (y : Q.obj.X.pt A) :
    (P.obj.X ⨯ PSpace s.I).pt A :=
  ⟨prod.lift x.hom (y.hom ≫ u.hom ≫ prod.snd)⟩

theorem fiberPoint_iff {A : Type} [CommRing A] {b : (Sp K).pt A}
    (x : P.obj.pt b) (y : Q.obj.pt b) :
    fiberPoint P Q u x.val y.val ∈ Set.range (fiberInclusion P t p g).pt ↔
      ∃ z : Y.pt b, p.pt z = t.pt x ∧ g.pt z = u.pt y := by
  have H := IsPullback.of_hasPullback p.hom t.hom
  constructor
  · rintro ⟨w,hw⟩
    have hx := congrArg (fun a => (prod.fst : P.obj.X ⨯ PSpace s.I ⟶ _).pt a) hw
    have hy := congrArg (fun a => (prod.snd : P.obj.X ⨯ PSpace s.I ⟶ _).pt a) hw
    simp only [← Scheme.pt.pt_comp, fiberInclusion, prod.lift_fst, prod.lift_snd] at hx hy
    have hxx : (pullback.snd p.hom t.hom).pt w = x.val :=
      hx.trans (Scheme.pt.ext (prod.lift_fst ..))
    have hz := H.pt_comm w
    rw [hxx] at hz
    let z := (pullback.fst p.hom t.hom).pt w
    have hb : Y.π.pt z = b := by rw [← p.pt_over, show p.hom.pt z = _ from hz,t.pt_over,x.property]
    refine ⟨⟨z,hb⟩,Subtype.ext hz,Subtype.ext (Scheme.pt.ext (prod.hom_ext ?_ ?_))⟩
    · have he := (g.pt_over z).trans (hb.trans (y.property.symm.trans (u.pt_over y.val).symm))
      have hπ : (target s (base (Sp K))).π = prod.fst := Category.comp_id _
      rw [hπ] at he
      exact congrArg Scheme.pt.hom he
    · have he := congrArg Scheme.pt.hom hy
      change (z.hom ≫ g.hom) ≫ prod.snd = (y.val.hom ≫ u.hom) ≫ prod.snd
      simpa [fiberPoint,z,Scheme.Hom.pt] using he
  · rintro ⟨z,hx,hy⟩
    let w := H.ptLift z.val x.val (congrArg Subtype.val hx)
    refine ⟨w,Scheme.pt.ext (prod.hom_ext ?_ ?_)⟩
    · simpa [fiberInclusion,fiberPoint,Scheme.Hom.pt] using
        congrArg Scheme.pt.hom (H.ptLift_snd z.val x.val (congrArg Subtype.val hx))
    · have h : g.hom.pt ((pullback.fst p.hom t.hom).pt w) = u.hom.pt y.val := by
        rw [show (pullback.fst p.hom t.hom).pt w = z.val from H.ptLift_fst ..]
        exact congrArg Subtype.val hy
      simpa [fiberInclusion,fiberPoint,Scheme.Hom.pt] using
        congrArg (fun a => a.hom ≫ (prod.snd : (target s (base (Sp K))).X ⟶ PSpace s.I)) h
end
end Q474.Geometry
