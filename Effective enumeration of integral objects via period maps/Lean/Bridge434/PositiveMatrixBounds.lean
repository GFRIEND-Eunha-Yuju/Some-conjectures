import PositiveMatrixPoly
import PositiveLocalBound
import IntAtAbv

open NumberField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open MvPolynomial
namespace Q478.External
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

theorem positive_matrix_bounds {p : Nat.Primes} {a : ℕ} (ι : qbar →+* Qpbar p)
    (coeff : Fin a → qbar) (h : ∀ i, ‖ι (coeff i)‖ ≤ 1) (c : MvPolynomial (Fin a) ℤ) :
    ‖ι (eval₂Hom (Int.castRingHom qbar) coeff c)‖ ≤ 1 := by
  let O := (integers (Qpbar p)).toSubring
  let g : ℤ →+* O := (ι.comp (Int.castRingHom qbar)).codRestrict O (by
    intro z
    change ι (z : qbar) ∈ O
    rw [map_intCast]
    exact intCast_mem O z)
  have he : ι (eval₂Hom (Int.castRingHom qbar) coeff c) =
      c.eval₂ (ι.comp (Int.castRingHom qbar)) (fun i => ι (coeff i)) :=
    MvPolynomial.map_eval₂Hom (Int.castRingHom qbar) coeff ι c
  rw [he]
  exact polynomial_subring O g (fun i => ι (coeff i)) h c

theorem can_positive_coeff_bound :
    Can (INPUT l : List qbar, FIND d : ℕ, 0 < d ∧ ∀ (p : Nat.Primes), d < p.val →
      ∀ (ι : qbar →+* Qpbar p), ∀ x ∈ l, ‖ι x‖ ≤ 1) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro l
  eff_have he : nfData (genField l)
  · eff
  eff_obtain k hk : FIND k : List (genField l), k.map (inclQbar (genField l)) = l
  · eff_search
    · let f : {x // x ∈ l} → genField l := fun x => ⟨x.val, mem_genField l x.property⟩
      refine ⟨l.attach.map f, ?_⟩
      rw [List.map_map]
      change l.attach.map (fun i => id i.val) = l
      rw [List.attach_map_val, List.map_id]
    · eff
    · eff
  eff_obtain d hd := can_int_clear_list (genField l) k
  · eff
  eff_use d
  · eff
  refine ⟨hd.1, ?_⟩
  intro p hp ι x hx
  have hx' : x ∈ k.map (inclQbar (genField l)) := by rw [hk]; exact hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'
  change ‖emb (genField l) ι y‖ ≤ 1
  rw [← abv_finPlace, ← int_at_abv]
  refine ⟨(d : 𝓞 (genField l)), ?_, ⟨_, hd.2 y hy⟩, ?_⟩
  · rw [FinPlace.natCast_mem, resPrime_finPlace]
    exact fun h => hp.not_ge (Nat.le_of_dvd hd.1 h)
  · change algebraMap (𝓞 (genField l)) (genField l) (d : 𝓞 (genField l)) * y =
      (d : genField l) * y
    rw [map_natCast]

theorem can_positive_matrix_bounds :
    Can (INPUT a : ℕ, INPUT coeff : Fin a → qbar, FIND d : ℕ, 0 < d ∧
      ∀ (p : Nat.Primes), d < p.val → ∀ (ι : qbar →+* Qpbar p),
        ∀ c : MvPolynomial (Fin a) ℤ, ‖ι (eval₂Hom (Int.castRingHom qbar) coeff c)‖ ≤ 1) := by
  eff_intro a coeff
  eff_obtain d hd := can_positive_coeff_bound (List.ofFn coeff)
  · eff
  eff_use d
  · eff
  exact ⟨hd.1, fun p hp ι => positive_matrix_bounds ι coeff
    (fun i => hd.2 p hp ι _ (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩

#print axioms positive_matrix_bounds
#print axioms can_positive_coeff_bound
#print axioms can_positive_matrix_bounds
end Q478.External
