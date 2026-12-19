import TestOrbit49Descent
import TestJets49

/-! # An invariant multiple of an ideal with finite closed support

The input ideal need not be invariant, even infinitesimally. Its translates
are computed at the actual étale arrows; the jet theorem is used only over
closed points. The construction works over any algebraically closed field. -/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.Active.Deng.SatSingular.Jets49
namespace Positive.Whole.IsolatedCentre
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {E : Set X}

theorem thick_of_support [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (he : E.Finite) (hc : ∀ x ∈ E, IsClosed {x}) (hs : (I.support : Set X) ⊆ E)
    (x : X) (hx : x ∈ E) : Thick (I.stalk x) := by
  classical
  let J : IdealFamily X := fun y ↦ if y ∈ E then IsLocalRing.maximalIdeal (X.Os y) else ⊤
  obtain ⟨P,hP⟩ := patch J he hc (fun y hy ↦ ite_eq_right hy)
    (fun y hy ↦ ⟨1, by rw [pow_one,show J y = _ from ite_eq_left hy]⟩)
  have le : I.support ≤ P.support := by
    intro y hy
    rw [mem_support_iff_stalk_ne_top,hP]
    dsimp [J]
    rw [ite_eq_left (hs hy)]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  have l := stalk_mono (le_support_iff_le_vanishingIdeal.mp le) x
  rw [hP,vanishingIdeal_support,stalk_radical] at l
  dsimp [J] at l
  rw [ite_eq_left hx] at l
  exact Ideal.exists_pow_le_of_le_radical_of_fg l (IsNoetherian.noetherian _)

theorem closed_arrow [JacobsonSpace Y] (f : Y ⟶ X) [Etale f] (y : Y) (h : IsClosed {f y}) :
    IsClosed {y} := by
  have := Positive.Output.AtlasDiagonal.locallyQuasiFinite_of_formallyUnramified f
  obtain ⟨U,ho,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp
    (f.isDiscrete_preimage_singleton (f y)) y rfl
  apply isClosed_singleton_of_isLocallyClosed_singleton
  rw [← eq]
  exact ho.isLocallyClosed.inter (h.preimage f.continuous).isLocallyClosed

variable {k : Type} [Field k] [IsAlgClosed k] (D : Atlas (Sp k)) [LocallyOfFiniteType D.p]
    (I : D.U.IdealSheafData) {T : Set D.U} (he : T.Finite) (hc : ∀ x ∈ T, IsClosed {x})
    (hs : (I.support : Set D.U) ⊆ T) (sat : ∀ r : D.R, D.s r ∈ T ↔ D.t r ∈ T)

include he hc hs sat in
theorem lift_at (r : D.R) : ∃ F : IdealFamily D.U,
    pull D.t F r = pull D.s I.stalk r ∧ Thick (F (D.t r)) ∧ (D.t r ∉ T → F (D.t r) = ⊤) := by
  classical
  by_cases hr : D.t r ∈ T
  · have : IsLocallyNoetherian D.U := LocallyOfFiniteType.isLocallyNoetherian D.p
    have : JacobsonSpace D.R := LocallyOfFiniteType.jacobsonSpace (D.t ≫ D.p)
    obtain ⟨n,hn⟩ := thick_of_support I he hc hs (D.s r) ((sat r).mpr hr)
    have h : IsLocalRing.maximalIdeal (D.R.Os r) ^ n ≤ pull D.s I.stalk r := by
      rw [← (D.s.etaleAt r).map_maximalIdeal,← Ideal.map_pow]
      exact Ideal.map_mono hn
    let A := (pull D.s I.stalk r).comap (D.t.mapOs r)
    let F : IdealFamily D.U := fun x ↦ if h : D.t r = x then h ▸ A else ⊤
    have hF : F (D.t r) = A := by simp [F]
    refine ⟨F, ?_, ?_, fun hn ↦ (hn hr).elim⟩
    · unfold pull at *
      rw [hF]
      exact map_comap_mapOs D.p D.t (closed_arrow D.t r (hc _ hr)) h
    · rw [hF]
      refine ⟨n,Ideal.map_le_iff_le_comap.mp ?_⟩
      rw [Ideal.map_pow,(D.t.etaleAt r).map_maximalIdeal]
      exact h
  · have hi : I.stalk (D.s r) = ⊤ := by
      by_contra ne
      exact hr ((sat r).mp (hs (I.mem_support_iff_stalk_ne_top.mpr ne)))
    refine ⟨fun _ ↦ ⊤, ?_, ⟨0,le_top⟩, fun _ ↦ rfl⟩
    simp only [pull,hi,Ideal.map_top]

include he hc hs sat in
/-- The stable centre is a multiple, with no growth of support outside T. -/
theorem symmetrise [QuasiCompact D.t] :
    ∃ K : D.U.IdealSheafData, I ∣ K ∧ (K.support : Set D.U) ⊆ T ∧ K.comap D.s = K.comap D.t := by
  choose L e h t using lift_at D I he hc hs sat
  have hf := translates_finite D L
  have outside : ∀ x ∉ T, translates D L x ⊆ {⊤} := by
    intro x hx J hJ
    obtain ⟨r,hr,rfl⟩ := hJ
    change D.t r = x at hr
    subst x
    exact t r hx
  have powers : ∀ x ∈ T, ∀ J ∈ translates D L x, Thick J := by
    intro x _ J hJ
    obtain ⟨r,hr,rfl⟩ := hJ
    change D.t r = x at hr
    subst x
    exact h r
  obtain ⟨K,d,o,p⟩ := patch_product I he hc (translates D L) hf
    (distinguished D I.stalk L e) outside powers
  exact ⟨K,d,fun x hx ↦ by_contra fun hn ↦ (K.mem_support_iff_stalk_ne_top.mp hx) (o x hn),
    product_invariant _ _ _ hf (map_inj D.s) (map_inj D.t) (invariant D I.stalk L e) K p⟩

#print axioms thick_of_support
#print axioms lift_at
#print axioms symmetrise
end
end Positive.Whole.IsolatedCentre
