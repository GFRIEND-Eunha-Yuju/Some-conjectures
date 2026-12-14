import Q472.Abelian.TraceBound
import Q472.Abelian.Integral
import Q472.Abelian.Chart

/-!
Root lists over a number field with a rational basis and its trace dual.
The supplied field operations and equality test must be executable. The
basis and dual enter as finite vectors, with a proof certifying them.
-/

namespace Q472.Abelian.FieldRoots

open Polynomial Q472.Presentation

variable {K : Type*} [Field K] [NumberField K]

structure Data (K : Type*) [Field K] [NumberField K] where
  n : ℕ
  basis : Fin n → K
  dual : Fin n → K
  valid : ∃ b : Module.Basis (Fin n) ℚ K,
    (∀ i, basis i = b i) ∧ ∀ i, dual i = b.traceDual i

theorem Data.degree (d : Data K) : Module.finrank ℚ K = d.n := by
  obtain ⟨b, _, _⟩ := d.valid
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

def Data.assemble (d : Data K) (v : Fin d.n → ℚ) : K :=
  ∑ i, (v i : K) * d.basis i

theorem Data.recover (d : Data K) (x : K) :
    d.assemble (fun i => Algebra.trace ℚ K (d.dual i * x)) = x := by
  obtain ⟨b, h, hd⟩ := d.valid
  refine Eq.trans ?_ (b.sum_repr x)
  unfold Data.assemble
  apply Finset.sum_congr rfl
  intro i _
  have hr : Algebra.trace ℚ K (d.dual i * x) = b.repr x i := by
    have ht := b.traceDual.traceDual_repr_apply x i
    rw [Module.Basis.traceDual_traceDual] at ht
    rw [hd i, mul_comm]
    exact ht.symm
  simp [hr, h i, Algebra.smul_def]

@[instance_reducible] def Data.operations (d : Data K) : Integral.Operations K where
  enumerate k := d.assemble ((Encodable.decode (α := Fin d.n → ℚ) k).getD 0)
  enumerates := by
    intro x
    refine ⟨Encodable.encode (fun i => Algebra.trace ℚ K (d.dual i * x)), ?_⟩
    simp only [Encodable.encodek, Option.getD_some, Data.recover]

def grid (N D : ℕ) : List ℚ :=
  (List.range (2 * N + 1)).map fun i : ℕ => (((i : ℤ) - N : ℤ) : ℚ) / (D : ℚ)

theorem mem_grid {z : ℤ} {N : ℕ} (hz : z.natAbs ≤ N) (D : ℕ) :
    (z : ℚ) / D ∈ grid N D := by
  have hlt : (z + N).toNat < 2 * N + 1 := by omega
  unfold grid
  refine List.mem_map.mpr ⟨(z + N).toNat, List.mem_range.mpr hlt, ?_⟩
  have he : (((z + N).toNat : ℤ) - N) = z := by omega
  rw [he]

theorem mem_trace_grid (d : Data K) (D : ℕ) (hD : 0 < D) (q : ℤ[X]) (hm : q.Monic)
    (b x : K) (hx : aeval ((D : K) * b * x) q = 0) :
    Algebra.trace ℚ K (b * x) ∈ grid (d.n * (coefficientMax q + 1)) D := by
  obtain ⟨z, hz, hbound⟩ := trace_bound q hm _ hx
  rw [d.degree] at hbound
  have he : (z : ℚ) / D = Algebra.trace ℚ K (b * x) := by
    apply (div_eq_iff (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0)).mpr
    rw [hz, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, mul_comm]
  exact he ▸ mem_grid hbound D

variable [DecidableEq K]

private def coordinates (d : Data K) (p : K[X]) (hp : p ≠ 0) (i : Fin d.n) : List ℚ :=
  letI := d.operations
  let c := (Integral.certificate p hp (d.dual i)).val
  grid (d.n * (coefficientMax c.2 + 1)) c.1

private theorem mem_coordinates (d : Data K) (p : K[X]) (hp : p ≠ 0) (x : K)
    (hx : p.eval x = 0) (i : Fin d.n) :
    Algebra.trace ℚ K (d.dual i * x) ∈ coordinates d p hp i := by
  let _ := d.operations
  have hc := (Integral.certificate p hp (d.dual i)).property
  exact mem_trace_grid d _ hc.1 _ hc.2.1 (d.dual i) x
    (Integral.eval_certificate p hp (d.dual i) x hx)

private def sparseEval (p : K[X]) (x : K) : K :=
  ∑ i ∈ p.support, p.coeff i * x ^ i

omit [NumberField K] [DecidableEq K] in
private theorem sparseEval_eq (p : K[X]) (x : K) : sparseEval p x = p.eval x := by
  rw [eval_eq_sum]
  rfl

/- The tuple generator may revisit a suffix once per prefix. Materialise
each certificate and grid before entering that recursion. -/
private def cache {n : ℕ} (l : Fin n → List ℚ) : Fin n → List ℚ :=
  let rows := List.ofFn l
  fun i => rows[i.val]'(by simp [rows])

private theorem cache_eq {n : ℕ} (l : Fin n → List ℚ) : cache l = l := by
  funext i
  simp [cache]

def roots (d : Data K) (p : K[X]) : List K :=
  if h : p.support = ∅ then []
  else
    ((Chart.tuples (cache (coordinates d p (mt support_eq_empty.mpr h)))).map d.assemble).filter
      (fun x => decide (sparseEval p x = 0))

theorem roots_spec (d : Data K) (p : K[X]) (hp : p ≠ 0) (x : K) :
    x ∈ roots d p ↔ p.eval x = 0 := by
  rw [roots, dite_eq_right (mt support_eq_empty.mp hp), cache_eq, List.mem_filter, decide_eq_true_eq,
    sparseEval_eq]
  refine ⟨And.right, fun hx => ⟨?_, hx⟩⟩
  exact List.mem_map.mpr ⟨_, (Chart.mem_tuples _ _).mpr (mem_coordinates d p hp x hx),
    d.recover x⟩

end Q472.Abelian.FieldRoots
