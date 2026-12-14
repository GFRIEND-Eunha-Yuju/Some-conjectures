import Q474.Geometry.StandardAP

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Limits
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
attribute [local effect] shapeN targetData targetArity shapes projData

variable {K : Type} [Field K] (s : Shape)
    (B : List (MvPolynomial (Fin s.n) K)) (h : ∀ p ∈ B, ∃ d, p.IsHomogeneous d)

def ambientIdeal (h : ∀ p ∈ B, ∃ d, p.IsHomogeneous d) : (target s (base (Sp K))).X.IdealSheafData :=
  PSpace.zeroIdeal (fun p : {p // p ∈ B} => MvPolynomial.rename s.enum.symm p.val)
    (fun p => by
      obtain ⟨d,hd⟩ := h p.val p.property
      exact ⟨d,hd.rename_isHomogeneous⟩)

theorem ambientIdeal_iff {A : Type} [CommRing A] [IsLocalRing A]
    (x : (target s (base (Sp K))).X.pt A) :
    (ambientIdeal s B h).eval x = ⊥ ↔
      ∃ a, names a x ∧ ∀ p ∈ B, MvPolynomial.eval₂
        ((target s (base (Sp K))).π.pt x).toRingHom
        (a ∘ Fin.natAdd (arity (base (Sp K)))) p = 0 := by
  have aux (a) (ha : names a x) :
      (ambientIdeal s B h).eval x = ⊥ ↔ ∀ p ∈ B, MvPolynomial.eval₂
        ((target s (base (Sp K))).π.pt x).toRingHom
        (a ∘ Fin.natAdd (arity (base (Sp K)))) p = 0 := by
    have hr := ((rep_iff ..).mp ha.2).1
    have hπ : (target s (base (Sp K))).π = prod.fst := Category.comp_id _
    rw [eval_bot_iff, ambientIdeal, hr.mem_range_zeroIdeal_iff, hπ]
    simp [MvPolynomial.eval₂_rename, Function.comp_assoc]
  constructor
  · intro hx
    obtain ⟨a,ha⟩ := exists_name x
    exact ⟨a,ha,(aux a ha).mp hx⟩
  · rintro ⟨a,ha,hx⟩
    exact (aux a ha).mpr hx

set_option maxHeartbeats 1600000 in
theorem ambientIdeal_data :
    Can (EFIELD k, INPUT (t : Shape) (ps : List (MvPolynomial (Fin t.n) k)),
      ALL hh : ∀ p ∈ ps, ∃ d, p.IsHomogeneous d, getE (ambientIdeal t ps hh)) := by
  eff_intro' k t ps hh
  eff_aux eff_apply introIdeal
  eff_intro' A ρ G x hx
  rw [ambientIdeal_iff]
  eff

end
end Q474.Geometry
