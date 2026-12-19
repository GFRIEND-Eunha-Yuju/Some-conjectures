import TestOrbit49Compare

/-! # Equivariant multiples over a nonclosed field

Only the residue extensions at the bad *arrows* enter the proof.
There is no rationality assumption on any point of the good open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.Active.Deng.SatSingular.Jets49
namespace Positive.Whole.IsolatedCentre
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] (D : Atlas (Sp k)) [LocallyOfFiniteType D.p]
    (I : D.U.IdealSheafData) {T : Set D.U} (he : T.Finite) (hc : ∀ x ∈ T, IsClosed {x})
    (hs : (I.support : Set D.U) ⊆ T) (sat : ∀ r : D.R, D.s r ∈ T ↔ D.t r ∈ T)
    (split : ∀ r : D.R, D.t r ∈ T → Function.Surjective ((D.t ≫ D.p).mapRes r))

include he hc hs sat split in
theorem lift_at_split (r : D.R) : ∃ F : IdealFamily D.U,
    pull D.t F r = pull D.s I.stalk r ∧ Thick (F (D.t r)) ∧ (D.t r ∉ T → F (D.t r) = ⊤) := by
  classical
  by_cases hr : D.t r ∈ T
  · have : IsLocallyNoetherian D.U := LocallyOfFiniteType.isLocallyNoetherian D.p
    have hk : Function.Surjective (IsLocalRing.ResidueField.map (D.t.mapOs r)) := by
      have h := split r hr
      rw [D.t.comp_mapRes] at h
      intro b
      obtain ⟨a,ha⟩ := h b
      exact ⟨D.p.mapRes (D.t r) a,ha⟩
    obtain ⟨n,hn⟩ := thick_of_support I he hc hs (D.s r) ((sat r).mpr hr)
    have h : IsLocalRing.maximalIdeal (D.R.Os r) ^ n ≤ pull D.s I.stalk r := by
      rw [← (D.s.etaleAt r).map_maximalIdeal,← Ideal.map_pow]
      exact Ideal.map_mono hn
    let J := (pull D.s I.stalk r).comap (D.t.mapOs r)
    let F : IdealFamily D.U := fun x ↦ if e : D.t r = x then e ▸ J else ⊤
    have hF : F (D.t r) = J := by simp [F]
    refine ⟨F, ?_, ?_, fun hn ↦ (hn hr).elim⟩
    · unfold pull
      rw [hF]
      exact map_comap_of_jet _ (jetMap_bijective _ (D.t.etaleAt r).formal hk n).2
        (D.t.etaleAt r).map_maximalIdeal h
    · rw [hF]
      refine ⟨n,Ideal.map_le_iff_le_comap.mp ?_⟩
      rw [Ideal.map_pow,(D.t.etaleAt r).map_maximalIdeal]
      exact h
  · have hi : I.stalk (D.s r) = ⊤ := by
      by_contra ne
      exact hr ((sat r).mp (hs (I.mem_support_iff_stalk_ne_top.mpr ne)))
    refine ⟨fun _ ↦ ⊤, ?_, ⟨0,le_top⟩, fun _ ↦ rfl⟩
    simp only [pull,hi,Ideal.map_top]

include he hc hs sat split in
theorem symmetrise_split [QuasiCompact D.t] :
    ∃ K : D.U.IdealSheafData, I ∣ K ∧ (K.support : Set D.U) ⊆ T ∧ K.comap D.s = K.comap D.t := by
  choose L e h t using lift_at_split D I he hc hs sat split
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

#print axioms symmetrise_split
end Positive.Whole.IsolatedCentre
end
