import Q472.Univariate.Assembly
import Q472.Univariate.Projection

/-! Supply uniform estimates to all coordinates at all residue classes.
The remaining arithmetic input is the minimal-block height inequality. -/
namespace Q472.Univariate.Certificate

open Search

variable {K J : Type*} [Field K] [DecidableEq K] [_root_.NumberField K] [Fintype J]

theorem common_estimates (hi : Assembly.MinimalInput K) (x : J → Series K)
    (d : ℕ) (hd : 0 < d) (hc : ∀ j, Period.Clears (x j).s (x j).a d) :
    ∃ E L C : ℕ, Valid x (fun b j => (x j).support b d) d E L C := by
  classical
  have h (i : Fin d × J) := Assembly.estimates hi Projection.exists_projection
    (x i.2) i.1.val d (hc i.2)
  choose E L C hdata using h
  refine ⟨Finset.univ.sup E, Finset.univ.sup L, Finset.univ.sup C,
    hd, fun _ _ _ => rfl, ?_⟩
  intro b hb j
  exact Assembly.enlarge (hdata (⟨b,hb⟩, j))
    (Finset.le_sup (f := E) (Finset.mem_univ _))
    (Finset.le_sup (f := L) (Finset.mem_univ _))
    (Finset.le_sup (f := C) (Finset.mem_univ _))

theorem common_zeros (hi : Assembly.MinimalInput K) (v : ℕ → J → K)
    (hv : ∀ j, Closure.IsExp (fun n => v n j))
    (D : ℕ) (hD : Module.finrank ℚ K ≤ D) :
    ∃ (supports : ℕ → J → Finset Kˣ) (E L C : ℕ), ∀ n : ℕ,
      Schedule.contains (zeros supports (Period.degreePeriod D) E L C v) n ↔
        ∀ j, v n j = 0 := by
  have hex (j : J) : ∃ x : Series K, ∀ n, v n j = x.value n :=
    Assembly.series_of_exp (hv j)
  choose x hx using hex
  obtain ⟨E,L,C,h⟩ := common_estimates hi x (Period.degreePeriod D)
    (Period.degreePeriod_pos D) (fun j => Period.clears_degreePeriod (x j).s (x j).a D hD)
  exact ⟨_, E, L, C, zeros_iff h v (fun n j => hx j n)⟩

end Q472.Univariate.Certificate
