import Q476.AlgoProjective
import Q476.AlgoDetect
import Q476.AlgoEstimates
import Q476.AlgoUpper

/-! Turn polynomial witnesses and the component geometry into verified
input for every residue of a partial map on projective coordinates. -/

namespace Q476.Algo.ProjectiveInput

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {d s : ℕ}
  {Y : Type*} [TopologicalSpace Y]

variable (a : ProjectiveInput K d)

def suborbit (legal : OrbitDefined (projectiveStep a.charts) a.P) (k r i : ℕ) :
    NormalPoint K d :=
  orbitPoint (projectiveStep a.charts) a.P legal (k*i+r)

/-- Only reached points are used. In particular the identities are not
required on the whole ambient projective space. -/
structure Graphs (a : ProjectiveInput K d) (k : ℕ) (t : BranchTests (NormalPoint K d) s)
    (geo : BranchGeometry t Y) : Prop where
  cover : ∀ n p, partialIterate (projectiveStep a.charts) n a.P = some p →
    a.atlas.numerical.exceptional p = true → ∃ c, t.membership c p = true
  compatible : ∀ n p, partialIterate (projectiveStep a.charts) n a.P = some p →
    ∀ j : ℕ, 0 < j → ∀ q, partialIterate (projectiveStep a.charts) (k*j) p = some q →
    geo.embed p ∈ geo.domain j ∧ geo.iterate j (geo.embed p) = geo.embed q
  triple : ∃ m : ℕ, 0 < m ∧ ∀ n p q r,
    partialIterate (projectiveStep a.charts) n a.P = some p →
    partialIterate (projectiveStep a.charts) k p = some q →
    partialIterate (projectiveStep a.charts) k q = some r →
    ¬ (a.atlas.numerical.exceptional p = true) →
    GeomPointwise.Witness ![p.val, r.val] q.val ![a.b, 1] m (4*a.b+2) (a.tripleCoeff : ℝ)
  pair : ∃ m : ℕ, 0 < m ∧ ∀ n p q,
    partialIterate (projectiveStep a.charts) n a.P = some p →
    partialIterate (projectiveStep a.charts) (k*(a.degree+1)) p = some q →
    a.atlas.numerical.exceptional q = true →
    GeomPointwise.Witness ![p.val] q.val ![a.b^(a.degree+1)*a.degree+1] m 1 (a.pairCoeff : ℝ)

theorem estimates (legal : OrbitDefined (projectiveStep a.charts) a.P)
    (k r : ℕ) (t : BranchTests (NormalPoint K d) s) (geo : BranchGeometry t Y)
    (geometry : a.Graphs k t geo)
    (returns : ReturnTests (a.suborbit legal k r) (hit a.atlas.coords a.atlas.target))
    (check : returns.check = t.hitPeriodic (a.suborbit legal k r)) :
    a.atlas.Estimates returns := by
  have reached (i : ℕ) : partialIterate (projectiveStep a.charts) (k*i+r) a.P =
      some (a.suborbit legal k r i) :=
    partialIterate_orbitPoint _ _ legal _
  have step (i : ℕ) : partialIterate (projectiveStep a.charts) k (a.suborbit legal k r i) =
      some (a.suborbit legal k r (i+1)) :=
    orbitPoint_residue_next _ _ legal k r i
  have block (i j : ℕ) : partialIterate (projectiveStep a.charts) (k*j)
      (a.suborbit legal k r i) = some (a.suborbit legal k r (i+j)) := by
    unfold suborbit
    rw [Nat.mul_add, Nat.add_right_comm (k*i) (k*j) r]
    exact orbitPoint_iterate _ _ legal _ _
  obtain ⟨m, hm, triple⟩ := geometry.triple
  obtain ⟨l, hl, pair⟩ := geometry.pair
  obtain ⟨A, hA, bound⟩ := projectiveStep_upper a.charts a.homogeneous
    (a.suborbit legal k r) k step
  have recurrence := recurrence_of_witness (a.suborbit legal k r)
    a.atlas.numerical.exceptional a.b a.tripleCoeff m a.triplePos hm
    (fun i hi => triple _ _ _ _ (reached i) (step i) (step (i+1)) hi)
  obtain ⟨gap, endpoint⟩ := endpoint_of_witness (a.suborbit legal k r)
    a.atlas.numerical.exceptional a.b a.degree a.pairCoeff l a.hb a.pairPos hl
    (fun i hi => pair _ _ _ (reached i) (block i (a.degree+1)) hi)
  let estimates : RealEstimates a.atlas.numerical returns := {
    height := normalHeight
    D := a.rank
    M := Real.log a.tripleCoeff / m
    C := Real.log a.pairCoeff / l
    B := ((a.b^(a.degree+1)*a.degree+1 : ℕ) : ℝ)
    K := A
    d := s
    component := fun c i => t.membership c (a.suborbit legal k r i) = true
    positive := a.positive_rank
    nonneg := normalHeight_nonneg
    hb := a.hb
    hM := certificate_error_bound a.rank a.tripleCoeff m a.triplePos hm
    hC := certificate_error_bound a.rank a.pairCoeff l a.pairPos hl
    recurrence := recurrence
    cover := fun i => geometry.cover _ _ (reached i)
    detect := by
      rw [check]
      exact geo.detect (a.suborbit legal k r)
        (fun i j hj => (geometry.compatible _ _ (reached i) j hj _ (block i j)).1)
        (fun i j hj => (geometry.compatible _ _ (reached i) j hj _ (block i j)).2)
    northcott := normalHeight_northcott
    hK := hA
    bound := bound
    hL := Nat.succ_pos _
    hB := Nat.cast_nonneg _
    hgap := gap
    endpoint := endpoint
  }
  exact ⟨estimates, a.enclosure⟩

end Q476.Algo.ProjectiveInput
