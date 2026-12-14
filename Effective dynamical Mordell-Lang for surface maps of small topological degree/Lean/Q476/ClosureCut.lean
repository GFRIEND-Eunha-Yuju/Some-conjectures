import Q476.Closure
import Q476.ClosureExceptional
import Q476.AlgoAccepted
import Q476.AlgoSampleOracle

namespace Q476.Algo
open MvPolynomial
variable {K L : Type*} [Field K] [Field L] [DecidableEq L] {d : ℕ}

def pickFactor (φ : K →+* L) (x : Fin d → L) :
    List (PolyExpr (Fin d) K) → PolyExpr (Fin d) K
  | [] => .const 0
  | q :: qs => if (q.mapCoeffs φ).value x = 0 then pickFactor φ x qs else q

theorem pickFactor_vanishes (φ : K →+* L) (x : Fin d → L)
    (qs : List (PolyExpr (Fin d) K)) (y : Fin d → K)
    (h : ∀ q ∈ qs, q.value y = 0) : (pickFactor φ x qs).value y = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [pickFactor]
    split
    · exact ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    · exact h q (by simp)

theorem pickFactor_spec (φ : K →+* L) (x : Fin d → L)
    (qs : List (PolyExpr (Fin d) K))
    (h : ¬ ∀ q ∈ qs, (q.mapCoeffs φ).value x = 0) :
    pickFactor φ x qs ∈ qs ∧ ((pickFactor φ x qs).mapCoeffs φ).value x ≠ 0 := by
  induction qs with
  | nil => exact (h (by simp)).elim
  | cons q qs ih =>
    rw [pickFactor]
    split
    · rename_i hz
      obtain ⟨hm, hn⟩ := ih (by simpa [hz] using h)
      exact ⟨List.mem_cons_of_mem q hm, hn⟩
    · rename_i hn
      exact ⟨by simp, hn⟩

theorem product_homogeneous (qs : List (PolyExpr (Fin d) K))
    (h : ∀ q ∈ qs, ∃ n, q.toMv.IsHomogeneous n) :
    ∃ n, (GeometricSearch.product qs).toMv.IsHomogeneous n := by
  induction qs with
  | nil =>
    simp only [GeometricSearch.product, PolyExpr.toMv, map_one]
    exact ⟨0, isHomogeneous_one _ _⟩
  | cons p ps ih =>
    obtain ⟨m, hm⟩ := h p (by simp)
    obtain ⟨n, hn⟩ := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨m+n, hm.mul hn⟩

theorem product_zero (qs : List (PolyExpr (Fin d) K)) (x : Fin d → K)
    (q : PolyExpr (Fin d) K) (hq : q ∈ qs) (hz : q.value x = 0) :
    (GeometricSearch.product qs).value x = 0 := by
  induction qs with
  | nil => cases hq
  | cons p ps ih =>
    rw [GeometricSearch.product, PolyExpr.value]
    rcases List.mem_cons.mp hq with rfl | hm
    · rw [hz,zero_mul]
    · rw [ih hm,mul_zero]

namespace Instance
variable [NumberField K] [DecidableEq K] [Encodable K]
  (a : Instance K d) (p : Proposal K d)

def outsidePoint : Fin d → Closure.F K :=
  (SampleOracle.solution (DNF.baseChange (algebraMap K (Closure.F K))
    (DNF.inter a.surface (DNF.compl (exceptionFormula a.target p.projected))))).getD 0

def factors : List (PolyExpr (Fin d) K) :=
  (a.target :: p.projected).map (pickFactor (algebraMap K (Closure.F K)) (a.outsidePoint p))

def cutEquation : PolyExpr (Fin d) K := GeometricSearch.product (a.factors p)

def cutFormula : DNF (Fin d) K := [⟨[a.cutEquation p], []⟩]

theorem cut_covers (y : Fin d → K) (h : DNF.Holds (exceptionFormula a.target p.projected) y) :
    DNF.Holds (a.cutFormula p) y := by
  obtain ⟨c,hc,hz,_⟩ := h
  obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hc
  have hmem : pickFactor (algebraMap K (Closure.F K)) (a.outsidePoint p) qs ∈ a.factors p :=
    List.mem_map.mpr ⟨qs,hqs,rfl⟩
  have he : (a.cutEquation p).value y = 0 :=
    product_zero _ y _ hmem (pickFactor_vanishes _ _ _ _ hz)
  simp [cutFormula, DNF.Holds, Clause.Holds, he]

theorem outsidePoint_spec (hp : a.accept p = true) :
    DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K)) a.surface) (a.outsidePoint p) ∧
      ¬ DNF.Holds (DNF.baseChange (algebraMap K (Closure.F K))
        (exceptionFormula a.target p.projected)) (a.outsidePoint p) := by
  obtain ⟨_,_,_,_,_,_,tests,_⟩ := (a.accept_iff p).mp hp
  have sat := ((Proposal.geometricTests_iff _ _ _ _).mp tests).1
  let G := DNF.inter a.surface (DNF.compl (exceptionFormula a.target p.projected))
  let T := DNF.baseChange (algebraMap K (Closure.F K)) G
  have ok : ∃ z, DNF.Holds T z :=
    (GeometricSearch.sat_baseChange_iff (L := Closure.F K) G).mp sat
  have hx : DNF.Holds T (a.outsidePoint p) := by
    change DNF.Holds T ((SampleOracle.solution T).getD 0)
    cases h : SampleOracle.solution T with
    | none => exact (SampleOracle.solution_none T h ok).elim
    | some z => exact SampleOracle.solution_some T z h
  unfold T G at hx
  rwa [DNF.baseChange_inter, DNF.baseChange_compl, DNF.holds_inter, DNF.holds_compl] at hx

theorem factors_spec (hp : a.accept p = true) (q : PolyExpr (Fin d) K)
    (hq : q ∈ a.factors p) :
    (∃ qs ∈ a.target :: p.projected, q ∈ qs) ∧
      aeval (a.outsidePoint p) q.toMv ≠ 0 := by
  obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hq
  have hn : ¬ ∀ f ∈ qs, (f.mapCoeffs (algebraMap K (Closure.F K))).value (a.outsidePoint p) = 0 := by
    intro hv
    apply (a.outsidePoint_spec p hp).2
    refine ⟨_, List.mem_map.mpr ⟨⟨qs,[]⟩,List.mem_map.mpr ⟨qs,hqs,rfl⟩,rfl⟩, ?_⟩
    simpa [Clause.Holds, Clause.baseChange] using hv
  obtain ⟨hmem,hval⟩ := pickFactor_spec _ _ _ hn
  exact ⟨⟨qs,hqs,hmem⟩, by rwa [PolyExpr.value_baseChange] at hval⟩

theorem cut_nonzero (hp : a.accept p = true) :
    aeval (a.outsidePoint p) (a.cutEquation p).toMv ≠ 0 :=
  (GeometricSearch.nonvanishing (a.factors p) (a.outsidePoint p)).mpr
    fun q hq => (a.factors_spec p hp q hq).2

theorem cut_homogeneous (hp : a.accept p = true)
    (ht : ∀ q ∈ a.target, ∃ n, q.toMv.IsHomogeneous n) :
    ∃ n, (a.cutEquation p).toMv.IsHomogeneous n := by
  obtain ⟨_,_,_,_,_,_,_,hom⟩ := (a.accept_iff p).mp hp
  apply product_homogeneous
  intro q hq
  obtain ⟨qs,hqs,hm⟩ := (a.factors_spec p hp q hq).1
  rcases List.mem_cons.mp hqs with rfl | hr
  · exact ht q hm
  · exact hom qs hr q hm

end Instance
end Q476.Algo
