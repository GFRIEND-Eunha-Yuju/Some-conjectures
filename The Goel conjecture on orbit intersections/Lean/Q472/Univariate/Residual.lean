import Q472.Univariate.Assembly

/-!
The orbit and the parametrized curve have rational coordinates.  Only
the spectral expansion and its arithmetic estimates use the number field.
The resulting scalar identities have the orientation used by Search.solve_iff.
-/

namespace Q472.Univariate.Residual

variable {r : ℕ}

def read (w v : Fin r → ℚ) : ℚ := ∑ j, w j * v j

noncomputable def eval (P : Fin r → Polynomial ℚ) (t : ℚ) : Fin r → ℚ :=
  fun j => (P j).eval t

variable (K : Type*) [Field K] [_root_.NumberField K]

def coord (v : Fin r → ℚ) : Fin r → K := fun j => (v j : K)

theorem coord_injective : Function.Injective (coord (r := r) K) := by
  intro v u h
  funext j
  exact (Rat.castHom K).injective (congrFun h j)

/-- Extend scalars in the readout and in the polynomials, then expand the
residual coordinate by coordinate from the spectral expansion of Y. -/
theorem series (P : Fin r → Polynomial ℚ) (w : Fin r → ℚ) (Y : ℕ → Fin r → ℚ)
    (hY : ∀ j, Closure.IsExp (fun n => (Y n j : K))) :
    ∃ x : Fin r → Search.Series K, ∀ m j, (x j).value m =
      (eval P (read w (Y m)) j : K) - (Y m j : K) := by
  have h (j : Fin r) : Closure.IsExp (fun n =>
      Rat.castHom K (eval P (read w (Y n)) j) - Rat.castHom K (Y n j)) := by
    simpa only [eval, read, ← Polynomial.eval_map_apply, map_sum, map_mul, zero_add] using
      Closure.residual Finset.univ (fun n i => Rat.castHom K (Y n i))
        (fun i _ => hY i) (fun i => Rat.castHom K (w i)) 0
        (fun i => (P i).map (Rat.castHom K)) j (Finset.mem_univ j)
  choose x hx using fun j => Assembly.series_of_exp (h j)
  exact ⟨x, fun m j => (hx j m).symm⟩

end Q472.Univariate.Residual
