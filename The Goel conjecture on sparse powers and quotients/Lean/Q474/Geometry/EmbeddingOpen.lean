import Q474.Geometry.StandardCode
import Q474.Geometry.QuotientOpen

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData standardAP_data standardMap_data

variable {K : Type} [Field K] {X Y : SchFT K} {s : Shape}

def embeddingOpen {U : Scheme.{0}} {π : U ⟶ Sp K} (b : ProjectiveEmbedding π) : U.Opens :=
  ⟨⋂ i, ((b.patch i).U : Set U), isOpen_iInter_of_finite fun i => (b.patch i).U.isOpen⟩

theorem embeddingOpen_iff {U : Scheme.{0}} {π : U ⟶ Sp K} (b : ProjectiveEmbedding π)
    (x : U) :
    x ∈ embeddingOpen b ↔ ∀ i, IsUnit (b.j.rawMap (PSpace.X (b.index i)) x) := by
  change x ∈ ⋂ i, ((b.patch i).U : Set U) ↔ _
  rw [Set.mem_iInter]
  refine forall_congr' fun i => ?_
  rw [Scheme.Hom.isUnit_rawMap, PSpace.isUnit_X]
  rfl

theorem standard_range (f : X ⟶ target s (base (Sp K))) (hf : IsClosedImmersion f.hom)
    (i : Fin s.n) :
    (((shapeEmbedding f hf).patch i).U : Set X.X) =
      f.hom ⁻¹' Set.range (standardMap K s i).hom := by
  let b := shapeEmbedding f hf
  ext x
  constructor
  · intro hx
    have hx' : (X.X.ptOs x).support ∈ (b.patch i).U := by
      rw [Scheme.pt.support_ptOs]
      exact hx
    obtain ⟨z,hz,_⟩ := (standard_iff K s i (f.hom.pt (X.X.ptOs x))
      ((b.patch i).ev (X.X.ptOs x))).mpr
      ⟨ProjectiveEmbedding.patch_ev_self hx',by
        rw [← Scheme.pt.pt_comp]
        exact ProjectiveEmbedding.rep_patch hx'⟩
    have hs := congrArg Scheme.pt.support hz
    rw [Scheme.pt.support_pt,Scheme.pt.support_pt,Scheme.pt.support_ptOs] at hs
    exact ⟨z.support,hs⟩
  · rintro ⟨z,hz⟩
    have h := standard_rep K s i ((standardAP K s i).obj.X.ptOs z)
    have hu := (h.inChart_iff (i := s.enum.symm i)).mpr (by
      rw [Function.comp_apply,Equiv.apply_symm_apply,
        (standard_solves K s i ..).mp ((standardAP K s i).atPt_solves _)]
      exact isUnit_one)
    rw [PSpace.inChart_iff, Scheme.pt.support_pt, Scheme.pt.support_pt,
      Scheme.pt.support_ptOs, hz] at hu
    exact hu

set_option maxHeartbeats 1800000 in
theorem effective_embeddingOpen :
    Can (EFIELD k, ESCH k U, INPUT (t : Shape) (g : U ⟶ target t (base (Sp k))),
      ALL (hg : IsClosedImmersion g.hom), getE (embeddingOpen (shapeEmbedding g hg))) := by
  eff_intro' k U t g hg
  eff_have : INPUT i : Fin t.n, setData U (((shapeEmbedding g hg).patch i).U : Set U.X)
  · eff_intro i
    rw [standard_range]
    eff
  unfold embeddingOpen
  eff_apply SubAPI.ofSet k U _ _ <;> eff

set_option maxHeartbeats 1800000 in
theorem semi_embedding_support :
    Can (EFIELD k, ESCH k U V, INPUT (t : Shape) (g : U ⟶ target t (base (Sp k)))
      (p : V ⟶ U) (J : V.X.IdealSheafData),
      ALL (hg : IsClosedImmersion g.hom),
        semi ((J.support : Set V.X) =
          p.hom ⁻¹' (embeddingOpen (shapeEmbedding g hg) : Set U.X)ᶜ)) := by
  eff_intro' k U V t g p J hg
  eff_have : getE (embeddingOpen (shapeEmbedding g hg))
  · eff_apply effective_embeddingOpen k U t g hg <;> eff
  eff

end
end Q474.Geometry
