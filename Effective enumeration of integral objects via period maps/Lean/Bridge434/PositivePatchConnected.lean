import OAI.NumberTheory.EffectiveVojta.AffinePatch
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib

open AlgebraicGeometry OAI.NumberTheory.EffectiveVojta MvPolynomial Set
open CategoryTheory hiding IsPreconnected
namespace Positive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {M : Type} [Field M] {X : Scheme.{0}} {π : X ⟶ Sp M}
  (P : Patch π) (s : (Sp M).pt ℂ)

theorem patch_coord_open (V : Set X) (hV : IsOpen V) :
    ∃ W : Set (Fin P.n → ℂ), IsOpen W ∧
      ∀ y : X.pt ℂ, π.pt y = s → y.support ∈ P.U → (P.ev y ∈ W ↔ y.support ∈ V) := by
  let J := {p : MvPolynomial (Fin P.n) M //
    P.U ⊓ X.unitOpen (P.eval p) ≤ (⟨V,hV⟩ : X.Opens)}
  let W := fun p : J => {z : Fin P.n → ℂ | eval₂ s.toRingHom z p.val ≠ 0}
  have hw (p : J) : IsOpen (W p) := by
    have ht : Continuous (fun z : Fin P.n → ℂ => eval₂ s.toRingHom z p.val) := by
      simp only [← MvPolynomial.eval_map]
      exact MvPolynomial.continuous_eval _
    exact isOpen_ne_fun ht continuous_const
  refine ⟨⋃ p, W p, isOpen_iUnion hw, ?_⟩
  intro y hy hu
  have he (p : MvPolynomial (Fin P.n) M) :
      y.support ∈ X.unitOpen (P.eval p) ↔ eval₂ s.toRingHom (P.ev y) p ≠ 0 := by
    rw [(P.chart.reg_eval p _ hu).mem_unitOpen, ← y.eval_ne_zero_iff,
      P.chart.eval_ev, hy] <;> rfl
  rw [mem_iUnion]
  constructor
  · rintro ⟨p,hp⟩
    exact p.property ⟨hu,(he p.val).mpr hp⟩
  · intro h
    obtain ⟨p,hp,hle⟩ := P.chart.exists_eval_unitOpen hu ⟨V,hV⟩ h
    exact ⟨⟨p,hle⟩,(he p).mp hp⟩

theorem patch_preconnected [LocallyOfFiniteType π]
    (h : IsPreconnected {z | ∃ y : X.pt ℂ, π.pt y = s ∧ y.support ∈ P.U ∧ P.ev y = z}) :
    IsPreconnected (P.U : Set X) := by
  intro A B hA hB hc ha hb
  obtain ⟨U,ho,hu⟩ := patch_coord_open P s A hA
  obtain ⟨V,hv,hw⟩ := patch_coord_open P s B hB
  obtain ⟨a,ha'⟩ := π.exists_geom_of_locallyClosed s ha (P.U.isOpen.inter hA).isLocallyClosed
  obtain ⟨b,hb'⟩ := π.exists_geom_of_locallyClosed s hb (P.U.isOpen.inter hB).isLocallyClosed
  have cover : {z | ∃ y : X.pt ℂ, π.pt y = s ∧ y.support ∈ P.U ∧ P.ev y = z} ⊆ U ∪ V := by
    rintro _ ⟨y,hy,hp,rfl⟩
    exact (hc hp).imp (hu y hy hp).mpr (hw y hy hp).mpr
  obtain ⟨_,⟨y,hy,hp,rfl⟩,hyU,hyV⟩ := h U V ho hv cover
    ⟨_,⟨a.val,a.property,ha'.1,rfl⟩,(hu _ a.property ha'.1).mpr ha'.2⟩
    ⟨_,⟨b.val,b.property,hb'.1,rfl⟩,(hw _ b.property hb'.1).mpr hb'.2⟩
  exact ⟨_,hp,(hu y hy hp).mp hyU,(hw y hy hp).mp hyV⟩

end Positive
