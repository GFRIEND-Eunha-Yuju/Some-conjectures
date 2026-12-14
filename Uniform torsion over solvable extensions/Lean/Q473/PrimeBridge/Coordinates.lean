import Mathlib
import Q473.Rank.Lattice

/-! Coordinates on the first congruence quotient of the integral Tate lattice. -/

namespace Q473.PrimeBridge

open Q473.Rank

theorem mkQ_eq_iff_modCoords (p : ℕ) [Fact p.Prime] (D : Type) (x y : D → ℤ_[p]) :
    (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ x =
      (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ y ↔
    (fun i => PadicInt.toZMod (x i)) = (fun i => PadicInt.toZMod (y i)) := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq,
    mem_multipleLattice_iff, pow_one]
  have hcoord (i : D) : PadicInt.toZMod (x i) = PadicInt.toZMod (y i) ↔
      (p : ℤ_[p]) ∣ x i - y i := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    funext i
    apply (hcoord i).mpr
    refine ⟨z i, ?_⟩
    have hi : x i - y i = p • z i := (congrFun hz i).symm
    exact hi.trans (nsmul_eq_mul p (z i))
  · intro h
    have hdvd (i : D) : ∃ t : ℤ_[p], x i - y i = (p : ℤ_[p]) * t :=
      (hcoord i).mp (congrFun h i)
    choose z hz using hdvd
    refine ⟨z, ?_⟩
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Pi.sub_apply, hz]

/-- Coordinatewise reduction modulo p descends to the quotient by p multiples. -/
noncomputable def modCoords (p : ℕ) [Fact p.Prime] (D : Type) :
    ((D → ℤ_[p]) ⧸ multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)) → D → ZMod p :=
  fun v => Quotient.liftOn v (fun x : D → ℤ_[p] => fun i => PadicInt.toZMod (x i))
    (fun x y h => (mkQ_eq_iff_modCoords p D x y).mp (Quotient.sound h))

theorem modCoords_mk (p : ℕ) [Fact p.Prime] (D : Type) (x : D → ℤ_[p]) :
    modCoords p D ((multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ x) =
      fun i => PadicInt.toZMod (x i) := rfl

theorem modCoords_surjective (p : ℕ) [Fact p.Prime] (D : Type) :
    Function.Surjective (modCoords p D) := by
  intro y
  refine ⟨(multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ
    (fun i => ((y i).val : ℤ_[p])), ?_⟩
  rw [modCoords_mk]
  funext i
  exact (map_natCast PadicInt.toZMod (y i).val).trans (ZMod.natCast_zmod_val (y i))

theorem modCoords_injective (p : ℕ) [Fact p.Prime] (D : Type) :
    Function.Injective (modCoords p D) := by
  intro x y
  obtain ⟨u, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective x
  obtain ⟨v, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective y
  exact (mkQ_eq_iff_modCoords p D u v).mpr

end Q473.PrimeBridge
