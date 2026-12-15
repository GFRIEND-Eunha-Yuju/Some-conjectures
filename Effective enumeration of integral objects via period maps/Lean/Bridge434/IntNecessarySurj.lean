import CechTwistEquiv
import EtaleGeometricFrame
import OAI.NumberTheory.Transcendence.Arith.Local.Defs

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local Bridge434.Cech
namespace Q478.External

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false

variable {S A : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {d : Datum D a}
  {M : IntermediateField ℚ ℂ} [NumberField M]
  {b : Spec (CommRingCat.of M) ⟶ S}

theorem int_necessary_surj (F : d.Frame b)
    (h : ∀ r : Spec (CommRingCat.of qbar) ⟶ D.R,
      r ≫ D.t = Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ F.anchor →
      ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = F.anchor},
        Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ t.val = r)
    {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)
    (G : d.Frame (Spec.map (CommRingCat.ofHom (emb M ι)) ≫ b)) :
    ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = F.anchor},
      (F.targetEquiv t).restrict (Spec.map (CommRingCat.ofHom (emb M ι))) rfl = G := by
  let k := Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom)
  let l := Spec.map (CommRingCat.ofHom ι)
  suffices hs : ∀ (u : Spec (CommRingCat.of (Qpbar p)) ⟶ Spec (CommRingCat.of M)),
      u = l ≫ k → ∀ {c : Spec (CommRingCat.of (Qpbar p)) ⟶ S} (hc : u ≫ b = c) (H : d.Frame c),
      ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = F.anchor},
        (F.targetEquiv t).restrict u hc = H by
    refine hs (Spec.map (CommRingCat.ofHom (emb M ι))) ?_ rfl G
    exact Spec.map_comp (CommRingCat.ofHom (inclQbar M).toRingHom) (CommRingCat.ofHom ι)
  intro u hu
  subst u
  intro c hc
  have hcc : c = l ≫ k ≫ b := hc.symm.trans (Category.assoc _ _ _)
  cases hcc
  intro H
  obtain ⟨J, hJ⟩ := (Datum.Frame.geometric_bijective ι d (k ≫ b)).surjective H
  obtain ⟨r, ⟨hr, he⟩, _⟩ := J.principal (F.restrict k rfl)
  obtain ⟨t, ht⟩ := h r ((((F.restrict k rfl).canAct_iff r).mp hr).trans (F.anchor_pull k rfl))
  subst r
  have hj : (F.targetEquiv t).restrict k rfl = J := by
    rw [Datum.Frame.targetEquiv_apply, Datum.Frame.restrict_act]
    exact he
  refine ⟨t, ?_⟩
  exact ((F.targetEquiv t).restrict_comp k l rfl rfl).symm.trans
    ((congrArg (fun X : d.Frame (k ≫ b) => X.restrict l rfl) hj).trans hJ)

#print axioms int_necessary_surj
end Q478.External


