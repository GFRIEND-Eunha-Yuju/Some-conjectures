import TestHigher52Resolve
/-! Strengthen the Run False induction of SixModificationDescent, lines 58–113.
    Projectivity uses the actual centres, not the weaker Tower predicate. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Deng.Higher52
open Positive.TheoremSix.FibreModification
open private dense_step from SixModificationDescent
open Scheme.IdealSheafData

section Principalization
open Resolution
variable {U : Scheme.{0}} {X Y : Scene ℂ}

/-- Keep track both of the dense section and of the actual total ideal.
Each step of `Run False` divides the controlled transform by one exceptional
factor. On the final smooth source, cancellation is justified by the
scheme-theoretically dense section, not by flatness of later blowups. -/
private theorem projective_run {I : X.X.IdealSheafData} (r : Run False X I) (pr : IsProjective X.π)
    (j : U ⟶ X.X) [IsOpenImmersion j] (hd : DenseRange j)
    (unit : ∀ u, I.stalk (j u) = ⊤) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X.X) (a : U ⟶ Z), Tower t ∧ IsProjective t ∧ Smooth (t ≫ X.π) ∧
      DenseRange a ∧ a ≫ t = j ∧ (I.comap t).IsCartier := by
  revert pr
  induction r with
  | @finish X I h =>
    intro pr
    have hi : I = ⊤ := ext_stalk fun x ↦ ((Scene.good_normal x).mp (h x)).trans (stalk_top x).symm
    refine ⟨X.X,𝟙 _,j,.single (.mono _),inferInstance,by rw [Category.id_comp]; infer_instance,
      hd,Category.comp_id _,?_⟩
    rw [Scheme.IdealSheafData.comap_id,hi]
    exact isCartier_top
  | @step X Y I s ok _ ih =>
    intro pr
    have av : s.Avoids j := fun u ↦ ok.avoids _ (.inl (unit u))
    obtain ⟨k,hk,ek,rk⟩ := s.lift av
    have dk := dense_step s hd rk
    have esk (u : U) : s.f (k u) = j u := by rw [← Scheme.Hom.comp_apply,ek]
    have away (u : U) : s.C.stalk (s.f (k u)) = ⊤ := by rw [esk]; exact av u
    have : IsProjective Y.π := by rw [← s.over]; exact s.blow.isProjective_comp s.C.fg X.π
    have := IsProjective.isQuasiProjective X.π
    have := s.blow.isProjective s.C.fg X.π
    obtain ⟨Z,t,a,ht,pt,sm,da,ea,ct⟩ := ih k dk (fun u ↦ by
      rw [s.transform_off (away u),stalk_comap,show I.stalk (s.f (k u)) = ⊤ by rw [esk,unit],Ideal.map_top]) ‹IsProjective Y.π›
    have hs := Tower.blowup s.blow s.center.smoothIdeal ((show Dense (range j) from hd).mono (by
      rintro _ ⟨u,rfl⟩ hu
      exact (mem_support_iff_stalk_ne_top _).mp hu (av u)))
    refine ⟨Z,t ≫ s.f,a,ht.comp hs,IsProjective.comp _ _,by rw [Category.assoc,s.over]; exact sm,da,
      by rw [← Category.assoc,ea,ek],?_⟩
    rw [Scheme.IdealSheafData.comap_comp,s.map_factor ok.le,comap_mul]
    refine IsCartier.mul ?_ ct
    have := Smooth.isReduced (t ≫ Y.π)
    have := LocallyOfFiniteType.isLocallyNoetherian (t ≫ Y.π)
    have : IsDominant a := ⟨da⟩
    have := IsSchemeTheoreticallyDominant.of_isDominant a
    apply isCartier_of_comap a a.ker_eq_bot _ (fg _) _
    · rw [← Scheme.IdealSheafData.comap_comp,ea]
      have e : s.exceptional.comap k = ⊤ := by
        apply ext_stalk
        intro u
        rw [stalk_comap,Step.exceptional,stalk_comap,away,Ideal.map_top,Ideal.map_top,stalk_top]
      rw [e]
      exact isCartier_top
    · intro z
      obtain ⟨b,_,e⟩ := s.blow.isCartier.exists_stalk (t z)
      change ∃ b, ((s.C.comap s.f).comap t).stalk z = Ideal.span {b}
      rw [stalk_comap,e,Ideal.map_span,image_singleton]
      exact ⟨_,rfl⟩

/-- Principalization by an actual tower of smooth-centre blowups, keeping a
specified dense open on which the ideal is the unit ideal. -/
theorem projective_principalize {B : Scheme.{0}} (π : B ⟶ Sp ℂ) [Smooth π] [CompactSpace B] [IsProjective π]
    (j : U ⟶ B) [IsOpenImmersion j] (hd : DenseRange j) (I : B.IdealSheafData)
    (unit : ∀ u, I.stalk (j u) = ⊤) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ B) (a : U ⟶ Z), Tower t ∧ IsProjective t ∧ Smooth (t ≫ π) ∧
      DenseRange a ∧ a ≫ t = j ∧ (I.comap t).IsCartier :=
  by
    have : IsProjective (Scene.trivialBorder π).π := ‹IsProjective π›
    exact projective_run ((Scene.trivialBorder π).run False I) this j hd unit
end Principalization
#print axioms projective_principalize
end Positive.Active.Deng.Higher52
end
