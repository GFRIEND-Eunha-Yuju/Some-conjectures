import Q474.Counter.PatchOrbit
import Q474.Counter.FiberReduction

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Counter
open AGFrame
noncomputable section
attribute [local instance] effective_geometry

variable (K : Type) [Field K] {α : Type} {k : ℕ} (r : (Bool × Option α) ≃ Fin k)

def orbitRelations : List (MvPolynomial (Fin k) K) :=
  List.ofFn fun j : Fin k => MvPolynomial.X (r (true,(r.symm j).2)) *
    MvPolynomial.X (r (false,(r.symm j).2)) - 1

def orbitAP : AP K := ⟨k,⟨orbitRelations K r⟩⟩

theorem orbit_solves {A : Type} [CommRing A] (ρ : K →+* A) (t : Fin k → A) :
    (orbitAP K r).eqns.Solves ρ t ↔
      ∀ j, t (r (true,j)) * t (r (false,j)) = 1 := by
  change (∀ q ∈ orbitRelations K r, q.eval₂ ρ t = 0) ↔ _
  constructor
  · intro h j
    have he := h _ ((List.mem_ofFn' _ _).mpr ⟨r (true,j),rfl⟩)
    simpa [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_mul,sub_eq_zero] using he
  · intro h q hq
    obtain ⟨j,rfl⟩ := (List.mem_ofFn' _ _).mp hq
    simp [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_mul,h]

theorem orbitAP_data :
    Can (EFIELD F, ALL (ι : Type) [ERep ι], finData ι ⟶ₑ INPUT n : ℕ,
      ALL (s : (Bool × Option ι) ≃ Fin n),
        getE (fun j => s j) ⟶ₑ getE (fun j => s.symm j) ⟶ₑ getE (orbitAP F s)) := by
  eff_intro' F ι n s
  eff_rep
  eff_change getE n ∧ₑ getE (⟨orbitRelations F s⟩ : Eqns F (Fin n))
  eff_split
  · eff
  · eff_rep
    eff_change getE (orbitRelations F s)
    unfold orbitRelations
    eff

variable {K} [NumberField K] [Fintype α] {L : Type} [Field L] [NumberField L]

theorem orbitAP_point (e : K →+* L) (g : α → K) (hg : ∀ i, g i ≠ 0) (m : ℕ) :
    ∃ z : (orbitAP K r).obj.X.pt L, (orbitAP K r).obj.π.pt z = Sp.pt e ∧
      (orbitAP K r).atPt z = patchOrbit e g hg m ∘ r.symm := by
  apply ((orbitAP K r).exists_pt_iff ..).mpr
  rw [orbit_solves]
  intro j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  rw [patchOrbit,patchOrbit,torusPresentation_pos,torusPresentation_neg,← map_mul,
    ← map_mul,AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul,
    ← AddMonoidAlgebra.one_def,map_one,map_one]

end
end Q474.Counter
