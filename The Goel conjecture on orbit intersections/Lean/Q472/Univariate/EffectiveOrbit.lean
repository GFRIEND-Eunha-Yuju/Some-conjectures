import Q472.FieldModel.PolyCode
import Q472.Univariate.EffectiveSeries
import Q472.Univariate.SpectrumInput

/-!
Compute a coefficient list for each root and each coordinate of the
right orbit. The input lists enumerate the roots of the shifted branch.
The branch certificate is used only in the correctness proof.
-/

namespace Q472.Univariate.EffectiveOrbit

open Q472.Spectrum Q472.FieldModel

variable {r : ℕ} {K : Type*} [Field K]

private theorem poly_eq (p : List K) : EffectiveSeries.poly p = Lists.poly p := by
  apply Polynomial.ext
  intro i
  rw [EffectiveSeries.poly_coeff, Lists.coeff_poly]

private theorem eval_map (u : K → Kˣ) (p : K → List K) (roots : List K) (m : ℕ) :
    EffectiveSeries.eval (roots.map (fun a => (u a, p a))) m =
      (roots.map (fun a => (Lists.poly (p a)).eval (m : K) * (u a : K) ^ m)).sum := by
  induction roots with
  | nil => simp
  | cons a roots ih =>
    rw [List.map_cons, List.map_cons, EffectiveSeries.eval_cons, List.sum_cons, ih,
      ← EffectiveSeries.poly_eval, poly_eq]

variable [DecidableEq K]

/-- The terminal condition excludes the zero case for every listed root. -/
private def asUnit (a : K) : Kˣ :=
  if h : a ≠ 0 then Units.mk0 a h else 1

def data (A : Matrix (Fin r) (Fin r) ℤ) (M : ℕ) (roots : List K)
    (x : K → Fin r → K) (d : K → ℕ) (j : Fin r) : List (Kˣ × List K) :=
  roots.map fun a => (asUnit a,
    PolyCode.coord ((A ^ M).map (Int.castRingHom K)) a (x a) (d a) j)

variable [_root_.NumberField K] {A : Matrix (Fin r) (Fin r) ℤ} {y : Fin r → ℤ}
    {M b k : ℕ}

theorem eval_data
    (D : Branch.Data (FieldData.operator (K := K) A) (fun l => (y l : K)) M b k)
    (roots : List K) (hn : roots.Nodup) (hs : roots.toFinset = D.s) (m : ℕ) (j : Fin r) :
    EffectiveSeries.eval (data A M roots D.x D.d j) m =
      (Integral.vectorQ (RightOrbit.values (A ^ M) ((A ^ (M * k + b)).mulVec y) m) j : K) := by
  have hpow : (A ^ M).map (Int.castRingHom K) = (A.map (Int.castRingHom K)) ^ M := by
    simpa only [RingHom.mapMatrix_apply] using map_pow (Int.castRingHom K).mapMatrix A M
  have hT : ((A ^ M).map (Int.castRingHom K)).toLin' =
      (FieldData.operator (K := K) A) ^ M := by
    rw [hpow, Matrix.toLin'_pow, FieldData.operator]
  rw [data, eval_map asUnit
    (fun a => PolyCode.coord ((A ^ M).map (Int.castRingHom K)) a (D.x a) (D.d a) j),
    ← List.sum_toFinset _ hn, hs, SpectrumInput.hex D, ← Finset.sum_attach D.s]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [PolyCode.coord_spec, hT, asUnit, dif_pos (D.terminal i.val i.property).1] <;> rfl

end Q472.Univariate.EffectiveOrbit
