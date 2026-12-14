import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Function.Iterate

/-! The reduction of a cleared exponential polynomial in a finite residue ring.
The coefficients in each list run from the constant term upwards. -/
namespace Q474.Decision

variable {R S ι : Type*} [CommRing R] [CommRing S]

def horner (x : R) : List R → R
  | [] => 0
  | c :: cs => c + x * horner x cs

theorem horner_map (f : R →+* S) (x : R) (cs : List R) :
    horner (f x) (cs.map f) = f (horner x cs) := by
  induction cs with
  | nil => simp [horner]
  | cons c cs ih => simp [horner, ih]

def residueStep (base : ι → R) (state : R × (ι → R)) : R × (ι → R) :=
  (state.1 + 1, fun i => state.2 i * base i)

def residueInitial (R ι : Type*) [CommRing R] : R × (ι → R) :=
  (0, fun _ => 1)

theorem residueStep_iterate (base : ι → R) (n : ℕ) :
    (residueStep base)^[n] (residueInitial R ι) =
      ((n : R), fun i => base i ^ n) := by
  induction n with
  | zero => simp [residueInitial]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [residueStep, pow_succ]

variable [Fintype ι]

def residueSum (coeff : ι → List R) (state : R × (ι → R)) : R :=
  ∑ i, horner state.1 (coeff i) * state.2 i

def expSum (coeff : ι → List R) (base : ι → R) (n : ℕ) : R :=
  ∑ i, horner (n : R) (coeff i) * base i ^ n

theorem expSum_map (f : R →+* S) (coeff : ι → List R) (base : ι → R) (n : ℕ) :
    expSum (fun i => (coeff i).map f) (fun i => f (base i)) n =
      f (expSum coeff base n) := by
  unfold expSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [map_natCast, map_mul, map_pow] using
    congrArg (fun z => z * f (base i) ^ n) (horner_map f (n : R) (coeff i))

theorem reduce_expSum (f : R →+* S) (coeff : ι → List R) (base : ι → R) (n : ℕ) :
    residueSum (fun i => (coeff i).map f)
      ((residueStep (fun i => f (base i)))^[n] (residueInitial S ι)) =
      f (expSum coeff base n) := by
  rw [residueStep_iterate]
  exact expSum_map f coeff base n

def residueTest [DecidableEq R] (coeff : ι → List R) (state : R × (ι → R)) : Bool :=
  decide (residueSum coeff state = 0)

theorem residueTest_iff [DecidableEq S] (f : R →+* S) (coeff : ι → List R)
    (base : ι → R) (n : ℕ) :
    residueTest (fun i => (coeff i).map f)
      ((residueStep (fun i => f (base i)))^[n] (residueInitial S ι)) = true ↔
      f (expSum coeff base n) = 0 := by
  rw [residueTest, decide_eq_true_eq, reduce_expSum]

end Q474.Decision
