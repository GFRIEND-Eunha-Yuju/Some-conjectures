import Q472.Abelian.PolyRingCore

/-! Evaluate a sparse polynomial in any target algebra. -/
namespace Q472.Abelian.PolyRing

variable {K : Type*} [Field K] {d : ℕ}

def X (K : Type*) [Field K] {d : ℕ} (i : Fin d) : Poly K d :=
  ofList [(Pi.single i (1 : ℕ), 1)]

@[simp] theorem value_X (i : Fin d) : value (X K i) = MvPolynomial.X i := by
  have he : Raw.exponent (Pi.single i (1 : ℕ)) = Finsupp.single i 1 := by
    ext j
    by_cases h : j = i
    · subst j
      simp [Raw.exponent_apply]
    · simp [Raw.exponent_apply, Pi.single_apply, Finsupp.single_apply, h, Ne.symm h]
  rw [X, value_list, Raw.value, Raw.value, add_zero, he]
  <;> rfl

section Evaluation
variable {S : Type*} [CommRing S] [Algebra K S]

def Raw.eval (v : Fin d → S) : Raw K d → S
  | [] => 0
  | (m, a) :: p => algebraMap K S a * (∏ i : Fin d, v i ^ m i) + Raw.eval v p

theorem Raw.eval_eq (v : Fin d → S) (p : Raw K d) :
    Raw.eval v p = MvPolynomial.aeval v (Raw.value p) := by
  induction p with
  | nil => rw [Raw.eval, Raw.value, map_zero]
  | cons t p ih =>
    rcases t with ⟨m, a⟩
    rw [Raw.eval, Raw.value, map_add, ih, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    <;> rfl

def evaluate (v : Fin d → S) (p : Poly K d) : S :=
  Quotient.liftOn p (Raw.eval v) (by
    intro u w h
    rw [Raw.eval_eq, Raw.eval_eq]
    exact congrArg (MvPolynomial.aeval v) h)

theorem evaluate_eq (v : Fin d → S) (p : Poly K d) :
    evaluate v p = MvPolynomial.aeval v (value p) := by
  obtain ⟨u, rfl⟩ := exists_list p
  exact Raw.eval_eq v u

def subst (v : Fin d → S) : Poly K d →ₐ[K] S where
  toFun := evaluate v
  map_zero' := by rw [evaluate_eq, value_zero, map_zero]
  map_one' := by rw [evaluate_eq, value_one, map_one]
  map_add' x y := by simp only [evaluate_eq, value_add, map_add]
  map_mul' x y := by simp only [evaluate_eq, value_mul, map_mul]
  commutes' x := by rw [evaluate_eq, value_algebraMap, MvPolynomial.aeval_C]

theorem subst_eq (v : Fin d → S) (p : Poly K d) :
    subst v p = MvPolynomial.aeval v (value p) :=
  evaluate_eq v p

@[simp] theorem subst_X (v : Fin d → S) (i : Fin d) : subst v (X K i) = v i := by
  rw [subst_eq, value_X, MvPolynomial.aeval_X]

end Evaluation

def ev (v : Fin d → K) : Poly K d →ₐ[K] K := subst v

@[simp] theorem ev_X (v : Fin d → K) (i : Fin d) : ev v (X K i) = v i :=
  subst_X v i

def incl (K : Type*) [Field K] (d : ℕ) : Poly K d →+* Poly K (d + 1) :=
  (subst (fun i : Fin d => X K i.succ)).toRingHom

theorem eval_incl {S : Type*} [CommRing S] [Algebra K S]
    (v : Fin (d + 1) → S) (r : Poly K d) :
    MvPolynomial.aeval v (value (incl K d r)) =
      MvPolynomial.aeval (Fin.tail v) (value r) := by
  change MvPolynomial.aeval v
    (equivalenceMap K _ (subst (fun i : Fin d => X K i.succ) r)) = _
  rw [subst_eq]
  change ((MvPolynomial.aeval v).comp (equivalenceMap K (d+1)))
    (MvPolynomial.aeval (fun i : Fin d => X K i.succ) (value r)) = _
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i : Fin d => ((MvPolynomial.aeval v).comp
      (equivalenceMap K (d+1))) (X K i.succ)) = Fin.tail v := by
    funext i
    change MvPolynomial.aeval v (value (X K i.succ)) = v i.succ
    rw [value_X, MvPolynomial.aeval_X]
  rw [he]

theorem ev_incl (v : Fin (d + 1) → K) (r : Poly K d) :
    ev v (incl K d r) = ev (Fin.tail v) r := by
  unfold ev
  rw [subst_eq, subst_eq, eval_incl]

end Q472.Abelian.PolyRing
