import JacDimension
import VolumeValid

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry MvPolynomial Q478.External

namespace Bridge434.Jac

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

variable {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ}

theorem val_span_range (α : k) (m : ℕ) (ps : List Poly) :
    Ideal.span (Set.range (fun i : Fin ps.length => (ps.get i).val α m)) =
      Ideal.span {p | p ∈ ps.map (fun t => t.val α m)} := by
  congr 1
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨ps.get i, List.get_mem _ _, rfl⟩
  · intro hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨i, rfl⟩

theorem fullJacobian_of_span (h : SmoothN π n) (e : ProjectiveEmbedding π)
    (α : k) (c : Coeff) (eqs : EqProjective) (ps : List Poly) (hn : n ≤ e.n)
    (hg : ∀ i : Fin e.n, patchIndex c eqs = i.val →
      Ideal.span {p | p ∈ ps.map (fun t => t.val α e.n)} = (e.patch i).ideal) :
    FullJacobian Ω e α c eqs n ps := by
  refine ⟨hn, ?_⟩
  intro i hi x hx hu
  have hs := (val_span_range α e.n ps).trans (hg i hi)
  constructor
  · intro p hp
    have hk : (e.patch i).ideal ≤ RingHom.ker (aeval ((e.patch i).ev x)) :=
      ((e.patch i).ideal_le_ker_iff _).mpr ⟨x, hx, hu, rfl⟩
    apply hk
    rw [← hg i hi]
    apply Ideal.subset_span
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · obtain ⟨a, b, hm⟩ := patch_gradient_minor (e.patch i)
      (fun j : Fin ps.length => (ps.get j).val α e.n) hs x hx hu h
    exact ⟨fun j => ps.get (a j), fun j => List.get_mem _ _, b, hm⟩

end Bridge434.Jac
