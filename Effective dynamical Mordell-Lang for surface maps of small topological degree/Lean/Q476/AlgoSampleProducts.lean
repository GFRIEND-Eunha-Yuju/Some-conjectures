import Q476.AlgoSampleMasks

/-! One explicit polynomial family suffices to build the pair and triple
tests of the mask model. Its size depends only on the number of generators. -/

namespace Q476.Algo.SampleOracle

variable {K C : Type*} [Field K] {d m : ℕ}
  (F : DNF (Fin d) K) (B : Fin m → PolyExpr (Fin d) K)

private def productIndex (n : ℕ) :
    ((Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)) ≃ Fin (n*n + n*(n*n)) :=
  (Equiv.sumCongr (@finProdFinEquiv n n)
    ((Equiv.prodCongr (Equiv.refl (Fin n)) (@finProdFinEquiv n n)).trans
      (@finProdFinEquiv n (n*n)))).trans finSumFinEquiv

def products (s : Fin (m*m + m*(m*m))) : PolyExpr (Fin d) K :=
  match (productIndex m).symm s with
  | .inl (i, j) => .mul (B i) (B j)
  | .inr (i, j, k) => .mul (B i) (.mul (B j) (B k))

private theorem eval_one (i : Fin m) (x : Fin d → K) :
    eval B x (fun j => if j = i then 1 else 0) = (B i).value x := by
  simp [eval_apply, ite_mul]

theorem products_pair (p q : Fin m → K) :
    ∃ a, ∀ x, DNF.Holds F x →
      eval (products B) x a = eval B x p * eval B x q := by
  refine pair_products F (products B) B ?_ p q
  intro i j
  refine ⟨fun t => if t = productIndex m (.inl (i, j)) then 1 else 0, ?_⟩
  intro x _
  simp only [eval_one, products, Equiv.symm_apply_apply, PolyExpr.value]

theorem products_triple (p q r : Fin m → K) :
    ∃ a, ∀ x, DNF.Holds F x →
      eval (products B) x a = eval B x p * (eval B x q * eval B x r) := by
  refine triple_products F (products B) B ?_ p q r
  intro i j k
  refine ⟨fun t => if t = productIndex m (.inr (i, j, k)) then 1 else 0, ?_⟩
  intro x _
  simp only [eval_one, products, Equiv.symm_apply_apply, PolyExpr.value]

variable [DecidableEq K] [Encodable K] [CharZero K] [IsAlgClosed K]

theorem products_sample_length :
    (points F (products B)).length ≤ m*m + m*(m*m) :=
  (points_spec F (products B)).1

/-- The sample is obtained from F and B alone. The geometric inputs identify
the components and ensure irreducibility, isolation, and point separation. -/
def model
    (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)
    (part : C → Set (NormalPoint K d))
    (cover : ∀ y : NormalPoint K d, DNF.Holds F y.val ↔ ∃ c, y ∈ part c)
    (irreducible : ∀ c p q r,
      (part c ∩ support B p).Nonempty → (part c ∩ support B q).Nonempty →
      (part c ∩ support B r).Nonempty →
      ∃ y ∈ part c, y ∈ support B p ∧ y ∈ support B q ∧ y ∈ support B r)
    (isolate : ∀ c, ∃ p, ∀ b, (part b ∩ support B p).Nonempty ↔ b = c)
    (separate : ∀ c y, y ∉ part c →
      ∃ p, y ∈ support B p ∧ ¬ (part c ∩ support B p).Nonempty) :
    MaskModel (NormalPoint K d) (Fin m → K) C (Fin (points F (products B)).length) where
  part := part
  support := support B
  sample := normalSample F (products B) normal
  pair := pair F (products B) B normal part cover (products_pair F B)
  triple := triple F (products B) B normal part cover (products_triple F B)
  irreducible := irreducible
  isolate := isolate
  separate := separate

end Q476.Algo.SampleOracle
