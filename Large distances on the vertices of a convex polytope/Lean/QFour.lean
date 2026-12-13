import QJoin
import QBorsuk
import QPolygon
import QGraph
import QConvex
import QCap

noncomputable section

namespace ELV

/-- Orthogonal product of a plane with a space of dimension d. -/
abbrev Ambient (d : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin d))

theorem ambient_dim (d : ℕ) : Module.finrank ℝ (Ambient d) = d + 2 := by
  unfold Ambient
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod]
  simp [add_comm]

/-- For dimension d+2 ≥ 4 and n ≥ 2k+(d+2) the top-k graph can be the
join of a (2k+1)-clique and an independent set.  The number of vertices is
presented as (2k+1)+m to make the two parts of the graph explicit. -/
theorem orthogonal_join (d k m : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) (hm : d < m) :
    ∃ (p : Fin (2*k+1) ⊕ Fin m → Ambient d) (D : Finset ℝ),
      Function.Injective p ∧ affineSpan ℝ (Set.range p) = ⊤ ∧
      (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p ∧
      IsTop p D k ∧
      (∀ i j, i ≠ j → (largeGraph p D).Adj (.inl i) (.inl j)) ∧
      (∀ i j, ¬ (largeGraph p D).Adj (.inr i) (.inr j)) ∧
      (∀ i j, (largeGraph p D).Adj (.inl i) (.inr j)) ∧
      (largeGraph p D).chromaticNumber = ↑(2*k+2 : ℕ) := by
  obtain ⟨p, D, ip, hp, ap, hc, hpos, hD, t, ht, ht1⟩ := polygon k hk
  have hne : D.Nonempty := ⟨t, ht⟩
  let r := Real.sqrt (t^2 - 1)
  have ht2 : 0 < t^2 - 1 := by nlinarith
  have hr : 0 < r := Real.sqrt_pos.mpr ht2
  have hcross : Real.sqrt (1 + r^2) ∈ D := by
    have h : 1 + r^2 = t^2 := by
      unfold r
      rw [Real.sq_sqrt ht2.le]
      ring
    rw [h, Real.sqrt_sq (by linarith : 0 ≤ t)]
    exact ht
  have he : 0 < D.min' hne := hpos _ (Finset.min'_mem D hne)
  obtain ⟨q, iq, hq, aq, hs⟩ := cap d m hd hm r (D.min' hne) hr he
  have hsmall : ∀ i j, ∀ s ∈ D, dist (q i) (q j) < s :=
    fun i j s h => (hs i j).trans_le (Finset.min'_le D s h)
  obtain ⟨ha, hx⟩ := join_convex hr hp hq ap aq
  obtain ⟨hTop, hl, hright, hj⟩ := join_top hp hq hc hpos hD hcross hsmall
  exact ⟨joinPts p q, D, join_injective hp hq ip iq, ha, hx, hTop, hl, hright, hj,
    join_chromatic (by omega : 0 < m) _ hl hright hj⟩

/-- An eventual bound at k for the graph on all vertices of a full-dimensional
polytope. The finite index type labels the vertices injectively. -/
def EventualBound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k b : ℕ) : Prop :=
  ∃ N : ℕ, ∀ (I : Type) [Fintype I], N ≤ Fintype.card I →
    ∀ (p : I → E) (D : Finset ℝ), Function.Injective p →
    affineSpan ℝ (Set.range p) = ⊤ →
    (convexHull ℝ (Set.range p)).extremePoints ℝ = Set.range p →
    IsTop p D k → (largeGraph p D).chromaticNumber ≤ ↑b

theorem no_uniform_bound (d b : ℕ) (hd : 2 ≤ d) :
    ∃ k : ℕ, 0 < k ∧ ¬ EventualBound (Ambient d) k b := by
  refine ⟨b + 1, by omega, ?_⟩
  rintro ⟨N, hN⟩
  obtain ⟨p, D, hi, ha, hx, ht, _, _, _, hχ⟩ :=
    orthogonal_join d (b+1) (d+N+1) hd (by omega) (by omega)
  have hsize : N ≤ Fintype.card (Fin (2*(b+1)+1) ⊕ Fin (d+N+1)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have h := hN _ hsize p D hi ha hx ht
  rw [hχ] at h
  have : 2*(b+1)+2 ≤ b := by exact_mod_cast h
  omega

/-- The Erdős–Lovász–Vesztergombi conjecture fails already in dimension four. -/
theorem counterexample :
    Module.finrank ℝ (Ambient 2) = 4 ∧
    Q410.BorsukBound (Ambient 2) (Q410.borsuk (Ambient 2)) ∧
    ∃ k : ℕ, 0 < k ∧ ¬ EventualBound (Ambient 2) k (Q410.borsuk (Ambient 2)) :=
  ⟨ambient_dim 2, Q410.borsuk_spec _, no_uniform_bound 2 _ le_rfl⟩

end ELV
