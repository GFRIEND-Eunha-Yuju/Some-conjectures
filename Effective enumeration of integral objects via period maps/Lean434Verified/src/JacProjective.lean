import JacSchemeChart
import JacRatios
import JacGenerate

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry
open Filter Topology

namespace Bridge434.Jac

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {r : Type} {n m : ℕ} (h : SmoothN π n) (e : ProjectiveEmbedding π)
    (ρ : r ⊕ Fin n ≃ Fin e.n)

include h in
theorem projective_chart (i : Fin e.n) {x : X} (hx : x ∈ (e.patch i).U) :
    ∃ b : Fin n → r ⊕ Fin n, IsUnit (pullCoords e i x) ∧ e.ratio i i x = 1 ∧
      (∀ j, pullCoords e j x = pullCoords e i x * e.ratio i j x) ∧
      π.Chart x (fun l => e.ratio i (ρ (b l)) x) := by
  obtain ⟨_, hu, ht, _, hs⟩ := pullCoords_ratios_at e i x hx
  obtain ⟨b, hb⟩ := exists_scheme_chart h (e.patch i) hx
  let a : Fin n → Fin e.n := b
  refine ⟨fun j => ρ.symm (a j), hu, ht, hs.self_of_nhds, ?_⟩
  have he : (fun j => e.ratio i (ρ (ρ.symm (a j))) x) =
      (fun j => e.ratio i (a j) x) := by
    funext j
    rw [ρ.apply_symm_apply]
  rw [he]
  exact hb

theorem projective_generates
    (ord : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n))) :
    ((cotangent π).detLine * (pullLine e) ^ (2*n)).Generates
      (fun j => rawVolume h (pullCoords e ∘ ρ) (ord j)) := by
  apply rawVolume_generates h (pullLine e) (pullCoords e ∘ ρ) ord
  intro x
  obtain ⟨p, hp, hx⟩ := e.patches_cover x
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  obtain ⟨j, rfl⟩ := ρ.surjective i
  obtain ⟨hr, hu, ht, hreg, hs⟩ := pullCoords_ratios_at e (ρ j) x hx
  obtain ⟨b, _, _, _, hz⟩ := projective_chart h e ρ (ρ j) hx
  exact ⟨j, e.ratio (ρ j) ∘ ρ, b, hr, hu, ht, fun l => hreg (ρ l),
    hs.mono (fun _ hy l => hy (ρ l)), hz⟩

end Bridge434.Jac
