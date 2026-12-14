import Q476.AlgoChartAtlas

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

theorem atlas_cover_point (h : InputValid E F) (p : NormalPoint K d)
    (v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K)
    (factor : ∀ P, v (coordinateMap E P) = eval p.val P)
    (regular : RegularAt (classes (coordinateMap E) F) (RingHom.ker v)) :
    ∃ G ∈ atlas E F h, chartValue G p.val ≠ 0 := by
  let ι := algebraMap K (AlgebraicClosure K)
  have evaluate (P : MvPolynomial (Fin d) K) :
      ι (eval p.val P) = aeval (ι ∘ p.val) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [ι]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha => simp [ha]
  have geometric (P : MvPolynomial (Fin d) K) :
      (ι.comp v) (coordinateMap E P) = aeval (ι ∘ p.val) P :=
    (congrArg ι (factor P)).trans (evaluate P)
  have onCone : ∀ q ∈ E, aeval (ι ∘ p.val) q.toMv = 0 := by
    intro q hq
    have zero : coordinateMap E q.toMv = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨q, hq, rfl⟩)
    rw [← geometric, zero, map_zero]
  have ker : RingHom.ker (ι.comp v) = RingHom.ker v := by
    ext y
    rw [RingHom.mem_ker, RingHom.mem_ker, RingHom.comp_apply]
    exact ⟨fun hy => ι.injective (hy.trans (map_zero ι).symm),
      fun hy => by rw [hy, map_zero]⟩
  obtain ⟨G, hG, i, hn⟩ := (atlas_domain E F h _ onCone (ι.comp v) geometric).mpr
    (by rw [ker]; exact regular)
  refine ⟨G, hG, fun zero => hn ?_⟩
  rw [← evaluate, ← PolyExpr.value_eq_eval]
  exact (congrArg ι (congrFun zero i)).trans (map_zero ι)

theorem chart_represents (h : InputValid E F) (p : NormalPoint K d)
    (v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K)
    (factor : ∀ P, v (coordinateMap E P) = eval p.val P)
    (G : Fin d → PolyExpr (Fin d) K) (hG : G ∈ atlas E F h)
    (hn : chartValue G p.val ≠ 0) :
    Represents (classes (coordinateMap E) F) v (decode ⟨chartValue G p.val, hn⟩) := by
  letI : (equationIdeal E).IsPrime := h.prime
  refine ⟨classes (coordinateMap E) G, atlas_valid E F h G hG, ?_⟩
  rw [value_classes (coordinateMap E) v p factor G]
  exact ⟨hn, rfl⟩

/-- One evaluation on the computed atlas agrees exactly with local division. -/
theorem atlas_step_iff (h : InputValid E F) (p q : NormalPoint K d)
    (v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K)
    (factor : ∀ P, v (coordinateMap E P) = eval p.val P) :
    projectiveStep (atlas E F h) p = some q ↔ Represents (classes (coordinateMap E) F) v q := by
  letI : (equationIdeal E).IsPrime := h.prime
  constructor
  · intro run
    change (firstChart (atlas E F h) p.val).map decode = some q at run
    cases choice : firstChart (atlas E F h) p.val with
    | none => simp [choice] at run
    | some z =>
      rw [choice] at run
      have result_eq : decode z = q := Option.some.inj run
      obtain ⟨G, hG, eq⟩ := firstChart_some_mem _ _ _ choice
      have hn : chartValue G p.val ≠ 0 := fun hz => z.property (eq.symm.trans hz)
      have same : (⟨chartValue G p.val, hn⟩ : {w : Fin d → K // w ≠ 0}) = z :=
        Subtype.ext eq
      have result := chart_represents E F h p v factor G hG hn
      rw [same, result_eq] at result
      exact result
  · intro rep
    apply atlasStep_correct (fun x : NormalPoint K d => x.val) decode (atlas E F h) p q
    · exact atlas_cover_point E F h p v factor ((represents_iff_regular _ h.generic v).mp ⟨q, rep⟩)
    · intro G hG hn
      exact represents_unique h.generic (chart_represents E F h p v factor G hG hn) rep

theorem computed_atlas_on_orbit (h : InputValid E F)
    (f : NormalPoint K d → Option (NormalPoint K d)) (P : NormalPoint K d)
    (legal : OrbitDefined f P)
    (model : ∀ n p, partialIterate f n P = some p →
      ∃ v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K,
        (∀ Q, v (coordinateMap E Q) = eval p.val Q) ∧
        ∀ q, f p = some q ↔ Represents (classes (coordinateMap E) F) v q) :
    AtlasOnOrbit (fun x : NormalPoint K d => x.val) decode (atlas E F h) f P := by
  letI : (equationIdeal E).IsPrime := h.prime
  constructor
  · intro n p hp
    obtain ⟨v, factor, graph⟩ := model n p hp
    have next := orbitPoint_next f P legal n
    rw [Option.some.inj ((partialIterate_orbitPoint f P legal n).symm.trans hp)] at next
    exact atlas_cover_point E F h p v factor
      ((represents_iff_regular _ h.generic v).mp ⟨_, (graph _).mp next⟩)
  · intro n p hp G hG hn
    obtain ⟨v, factor, graph⟩ := model n p hp
    exact (graph _).mpr (chart_represents E F h p v factor G hG hn)

end Q476.Algo.LocalCharts
