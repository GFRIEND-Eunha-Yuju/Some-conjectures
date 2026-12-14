import Q474.Counter.TorusFiberPair

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K : Type} [Field K] {X Y : SchFT K}

def FiberSupport (T : AP K) (e : T.obj ⟶ X) (q : Y ⟶ X)
    (D : Set Y.X) (f : MvPolynomial (Fin T.n) K) : Prop :=
  ∀ (F : Type) [Field F] (z : T.obj.X.pt F) (y : Y.X.pt F),
    q.hom.pt y = e.hom.pt z → y.support ∈ D →
      f.eval₂ (T.obj.π.pt z).toRingHom (T.atPt z) = 0

theorem fiberSupport_iff (T : AP K) (e : T.obj ⟶ X) (q : Y ⟶ X)
    (D : Set Y.X) (f : MvPolynomial (Fin T.n) K) :
    FiberSupport T e q D f ↔ EveryAC K fun _ _ _ ρ =>
      ∀ (z : T.obj.pt (Sp.pt ρ)) (y : Y.pt (Sp.pt ρ)),
      q.pt y = e.pt z → y.1.support ∈ D → f.eval₂ ρ (T.atPt z.1) = 0 := by
  constructor
  · intro h F _ _ ρ z y hy hd
    simpa only [z.2,Sp.toRingHom_pt] using h F z.1 y.1 (congrArg Subtype.val hy) hd
  · intro h F _ z y hy hd
    let σ := algebraMap F (AlgebraicClosure F)
    have hb : Y.π.pt y = T.obj.π.pt z := by rw [← q.pt_over,hy,e.pt_over]
    have hm := h (σ.comp (T.obj.π.pt z).toRingHom)
      ⟨z.map σ,by rw [Scheme.pt.pt_map,← Sp.pt_map,Sp.pt_toRingHom]⟩
      ⟨y.map σ,by rw [Scheme.pt.pt_map,hb,← Sp.pt_map,Sp.pt_toRingHom]⟩
      (by
        apply Subtype.ext
        change q.hom.pt (y.map σ) = e.hom.pt (z.map σ)
        rw [Scheme.pt.pt_map,Scheme.pt.pt_map,hy]) (by
          change (y.map σ).support ∈ D
          rw [Scheme.pt.support_map]
          exact hd)
    change f.eval₂ (σ.comp (T.obj.π.pt z).toRingHom) (T.atPt (z.map σ)) = 0 at hm
    apply σ.injective
    rw [map_zero,MvPolynomial.eval₂_comp_left]
    rwa [T.atPt_map] at hm

set_option maxHeartbeats 2500000 in
theorem semi_fiber_support :
    Can (EFIELD k, ESCH k U V, INPUT (T : AP k) (e : T.obj ⟶ U) (q : V ⟶ U)
      (J : V.X.IdealSheafData) (f : MvPolynomial (Fin T.n) k),
      semi (FiberSupport T e q J.support f)) := by
  eff_intro' k U V T e q J f
  rw [fiberSupport_iff]
  eff

end
end Q474.Counter
