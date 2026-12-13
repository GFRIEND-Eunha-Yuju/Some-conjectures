import Shift
import Intersect

open Filter

namespace Smith

/-- The decimal-modulus offsets assigned to fourteen different multipliers. -/
def target (D : ℕ) (t : Fin 14 → ℕ) (i : Fin 14) : ℕ :=
  (F D + 2 * F (t i) + i.val) % 14

theorem combine (D : ℕ) (hd : 0 < D)
    (t : Fin 14 → ℕ) (ht : ∀ i, (t i).Prime)
    (hj : Tendsto (fun k : ℕ =>
       (((Finset.range (10^(10000*k))).filter (fun m =>
          ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = target D t i)).card : ℝ)
         / ((10:ℝ)^(10000*k))) atTop (nhds ((1:ℝ)/14^14)))
    (hg : Tendsto (fun k : ℕ =>
       (((Finset.range (10^(10000*k))).filter (fun m =>
           45000*k+k < F m)).card : ℝ) / ((10:ℝ)^(10000*k))) atTop (nhds 0))
    (hh : ∀ i, Tendsto (fun k : ℕ =>
       (((Finset.range (10^(10000*k))).filter (fun m =>
          S (D * t i ^ 2 * (101^k * m)^2) < 90008*k)).card : ℝ)
          / ((10:ℝ)^(10000*k))) atTop (nhds 0)) :
    ∀ M : ℕ, ∃ x : ℕ, M < x ∧ F (D*x^2) = S (D*x^2) := by
  let f := fun k m : ℕ => ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = target D t i
  let g := fun k m : ℕ => 45000*k+k < F m
  let h := fun (i : Fin 14) (k m : ℕ) => S (D * t i ^ 2 * (101^k * m)^2) < 90008*k
  have he := inter (R := fun k : ℕ => 10^(10000*k)) (f := f) (g := g) (h := h)
    (by simpa [f] using hj) (by simpa [g] using hg) (by simpa [h] using hh)
  intro M
  have hev : ∀ᶠ k : ℕ in atTop, ∀ i, F D + 2 * F (t i) ≤ k :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  obtain ⟨k, ⟨m, hf, hg', hh'⟩, hcost, hk⟩ :=
    (he.and (hev.and (eventually_gt_atTop M))).exists
  let i : Fin 14 := ⟨(2 * (2*k + F m)) % 14, Nat.mod_lt _ (by decide)⟩
  obtain ⟨x, hx, heq⟩ := correct (i := i.val) hd (ht i).pos (k := k) (by omega)
      ((hcost i).trans (by omega)) (le_of_not_gt hg') (le_of_not_gt (hh' i)) rfl (hf i)
  exact ⟨x, hk.trans hx, heq⟩

end Smith
