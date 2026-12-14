import Q476.AlgoChartFinite

/-! Simultaneous search for a jet order and a finite homogeneous atlas. -/
namespace Q476.Algo.LocalCharts

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)
  (coverTest : ℕ → List (Fin d → PolyExpr (Fin d) K) → Bool)

def proposal (n : ℕ) : ℕ × List (ChartCode K d) :=
  (Encodable.decode n).getD (0, [])

def accepts (n : ℕ) : Bool :=
  let a : ℕ × List (ChartCode K d) := proposal n
  a.2.all (fun code => check E F (readChart code)) && coverTest a.1 (a.2.map readChart)

def search (halts : ∃ n, accepts E F coverTest n = true) :
    List (Fin d → PolyExpr (Fin d) K) :=
  (proposal (K := K) (d := d) (Nat.find halts)).2.map readChart

theorem search_spec (halts : ∃ n, accepts E F coverTest n = true) :
    (∀ G ∈ search E F coverTest halts, ∃ n, ∀ i, (G i).toMv.IsHomogeneous n) ∧
    (∀ G ∈ search E F coverTest halts, check E F G = true) ∧
    ∃ N, coverTest N (search E F coverTest halts) = true := by
  have chosen : accepts E F coverTest (Nat.find halts) = true := Nat.find_spec halts
  unfold search
  generalize Nat.find halts = n at chosen ⊢
  simp only [accepts, Bool.and_eq_true, List.all_eq_true] at chosen
  refine ⟨?_, ?_, ⟨(proposal (K := K) (d := d) n).1, chosen.2⟩⟩
  · intro G hG
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hG
    exact readChart_homogeneous a
  · intro G hG
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hG
    exact chosen.1 a ha

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

theorem search_halts (π : MvPolynomial (Fin d) K →+* R) (present : Presentation E π)
    (localCharts : ∀ p : Ideal R, RegularAt (classes π F) p →
      ∃ G : Fin d → MvPolynomial (Fin d) K, (∃ n, ∀ i, (G i).IsHomogeneous n) ∧
        Cross (classes π F) (π ∘ G) ∧ ∃ i, π (G i) ∉ p)
    (complete : ∀ charts : List (Fin d → PolyExpr (Fin d) K),
      (∀ p : Ideal R, RegularAt (classes π F) p →
        ∃ G ∈ charts, ∃ i, classes π G i ∉ p) → ∃ N, coverTest N charts = true) :
    ∃ n, accepts E F coverTest n = true := by
  obtain ⟨l, valid, cover⟩ := finite_charts E F π present localCharts
  obtain ⟨N, hN⟩ := complete (l.map readChart) (by
    intro p hp
    obtain ⟨a, ha, i, hi⟩ := cover p hp
    exact ⟨readChart a, List.mem_map.mpr ⟨a, ha, rfl⟩, i, hi⟩)
  refine ⟨Encodable.encode (N, l), ?_⟩
  simp only [accepts, proposal, Encodable.encodek, Option.getD_some, Bool.and_eq_true,
    List.all_eq_true]
  exact ⟨valid, hN⟩

end Q476.Algo.LocalCharts
