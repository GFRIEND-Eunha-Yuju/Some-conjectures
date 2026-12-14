import Q472.Exponential
import Q472.Encoding.Tail
import Q472.Lattice.TraceSearch

namespace Q472.FullMatch

open Q472.Arithmetic.Readout Q472.Spectral Q472.Height.Blocks Q472.Exponential

variable {K I J ι : Type*} [Field K] [NumberField K] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

def scaled (c : I → J → K) (p : I → List (ι → K)) (i : I) (j : J) : List (ι → K) :=
  (p i).map (fun v => c i j • v)

theorem scale_eval (r : K) (v : List (ι → K)) (n : ℤ) :
    Residual.Vector.eval (v.map (fun x => r • x)) n =
      r • Residual.Vector.eval v n := by
  induction v with
  | nil => simp [Residual.Vector.eval]
  | cons x v ih =>
    simp only [List.map_cons, Residual.Vector.eval, ih, smul_add]
    rw [smul_comm n r]

def solution (D : Lattice.TraceSearch.Data K) (indices : List I) (perms : List (I ≃ J))
    (a : I → Kˣ) (b : J → Kˣ) (c : I → J → K)
    (u : I → List (ι → K)) (v : J → List (ι → K))
    (fs : I → List ((ι → K) →+ ℚ)) (N : ℕ) : Decision.Solver.Plan :=
  makePlan (Lattice.TraceSearch.roots D) (Lattice.TraceSearch.covers D)
    indices perms a b c (scaled c u) v fs N

theorem matched_iff (σ : K →+* ℂ) (a : I → Kˣ) (b : J → Kˣ) (c : I → J → K)
    (u : I → List (ι → K)) (v : J → List (ι → K))
    (x : I → ℕ → ι → ℂ) (y : J → ℕ → ι → ℂ)
    (L : I → (ι → ℂ) →ₗ[ℂ] ℂ)
    (hc : ∀ i j, L i (y j 0) = σ (c i j)) (n m : ℕ)
    (hu : ∀ i k, x i n k = σ (Residual.Vector.eval (u i) n k))
    (hv : ∀ j k, y j m k = σ (Residual.Vector.eval (v j) m k)) :
    matched a b c (scaled c u) v n m ↔
      ∃ e : I ≃ J, ∀ i, roots σ a i ^ n = roots σ b (e i) ^ m * L i (y (e i) 0) ∧
        L i (y (e i) 0) • x i n = y (e i) m := by
  unfold matched vectorTest
  refine exists_congr fun e => ?_
  rw [← forall_and]
  refine forall_congr' fun i => and_congr ?_ ?_
  · rw [hc]
    change _ ↔ σ (a i : K) ^ n = σ (b (e i) : K) ^ m * σ (c i (e i))
    rw [← map_pow, ← map_pow, ← map_mul, σ.injective.eq_iff]
  · rw [hc, scaled, scale_eval, funext_iff, funext_iff]
    refine forall_congr' fun k => ?_
    rw [Pi.smul_apply, Pi.smul_apply, hu, hv, smul_eq_mul, smul_eq_mul,
      ← map_mul, σ.injective.eq_iff]

theorem valid (coords : List ι) (hcoords : ∀ i, i ∈ coords) (σ : K →+* ℂ)
    (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (x : I → ℕ → ι → ℂ) (y : J → ℕ → ι → ℂ)
    (L : I → (ι → ℂ) →ₗ[ℂ] ℂ) (M : J → (ι → ℂ) →ₗ[ℂ] ℂ)
    (hx : ∀ u k, L u (x u k) = 1) (hy : ∀ v k, M v (y v k) = 1)
    (hx' : ∀ u v, v ≠ u → ∀ k, L u (x v k) = 0)
    (hy' : ∀ u v, v ≠ u → ∀ k, M u (y v k) = 0)
    (p q : I → J → Polynomial K)
    (hp : ∀ u v (k : ℕ), L u (y v k) = σ ((p u v).eval (k : K)))
    (hq : ∀ u v (k : ℕ), M v (x u k) = σ ((q u v).eval (k : K)))
    (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (hP : ∀ u n l, x u n l = σ ((P u l).eval (n : K)))
    (hQ : ∀ v m l, y v m l = σ ((Q v l).eval (m : K)))
    {H : ℝ} (hH : 0 ≤ H)
    (hblock : ∀ (t : I ⊕ J → Kˣ) s, IsMinimal t s →
      blockHeight t s ≤ H * (1 + (Arithmetic.FinitePlaces.standard K).count t s))
    (D : Lattice.TraceSearch.Data K) (indices : List I) (perms : List (I ≃ J))
    (hall : ∀ z, z ∈ indices) (hperm : ∀ e, e ∈ perms)
    (u : I → List (ι → K)) (v : J → List (ι → K))
    (hu : ∀ i (n : ℕ) k, x i n k = σ (Residual.Vector.eval (u i) n k))
    (hv : ∀ j (m : ℕ) k, y j m k = σ (Residual.Vector.eval (v j) m k))
    (fs : I → List ((ι → K) →+ ℚ))
    (hfs : ∀ e : I ≃ J, Residual.Compile.Separates
      (fun i => scaled (fun r s => (p r s).eval 0) u i (e i)) (fun i => v (e i)) fs)
    (N : ℕ) (hN : Encoding.Tail.bound coords σ a b i j p q P Q H ≤ N)
    (test : ℕ → ℕ → Bool)
    (htest : ∀ n m, test n m = true ↔
      (∑ l, term (roots σ a) x n l) = (∑ l, term (roots σ b) y m l)) :
    Decision.Solver.Valid test
      (solution D indices perms a b (fun r s => (p r s).eval 0) u v fs N) := by
  have hc (r : I) (s : J) : L r (y s 0) = σ ((p r s).eval 0) := by
    simpa using hp r s 0
  have hi : ∃ l, ∀ n : ℕ, 0 < n → a l ^ n ≠ 1 :=
    ⟨i, fun n hn he => ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, he⟩)⟩
  unfold solution
  apply makePlan_valid _ _ _ _ _ _ _ _ _ _ _ hall hperm hi hfs
  · intro n m matchData
    obtain ⟨e,he⟩ := (matched_iff σ a b _ u v x y L hc n m (fun r => hu r n)
      (fun s => hv s m)).mp matchData
    apply (htest n m).mpr
    calc
      _ = ∑ r, term (roots σ b) y m (e r) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        unfold term
        rw [(he r).1, mul_smul, (he r).2]
      _ = _ := e.sum_comp _
  · intro n m hlarge hhit
    apply (matched_iff σ a b _ u v x y L hc n m (fun r => hu r n)
      (fun s => hv s m)).mpr
    exact (Encoding.Tail.matching coords hcoords σ a b i j ha hb hl hr
      x y L M hx hy hx' hy' p q hp hq P Q hP hQ hH hblock
      (hN.trans_lt hlarge)).mp ((htest n m).mp hhit)

end Q472.FullMatch

