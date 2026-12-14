import Q476.AlgoAccepted
import Q476.AlgoChecksComplete
import Q476.AlgoVectorTransfer

/-! Finite geometric families certify termination of the candidate search.
The indices and the extension field are used only in the proof of existence. -/

namespace Q476.Algo.VectorCert

/-- A common nonzero scalar preserves all the cross equations and all
nonvanishing tests, also at points defined only over the extension. -/
theorem integral_family {K L ι : Type*} [Field K] [NumberField K] [Field L]
    [Finite ι] {n d : ℕ} (φ : K →+* L)
    (P : ι → Fin d → MvPolynomial (Vars n d) K) (m e : ℕ) (c : Fin n → ℕ)
    (hd : ∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin n => Fin d) (P i j) m c) :
    ∃ Q : ι → Fin d → MvPolynomial (Vars n d) K,
      (∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin n => Fin d) (Q i j) m c) ∧
      (∀ i j, ∀ t ∈ (Q i j).support, IsIntegral ℤ ((Q i j).coeff t)) ∧
      ∀ i x y, WorksMv (fun j => MvPolynomial.map φ (P i j)) x y m e →
        WorksMv (fun j => MvPolynomial.map φ (Q i j)) x y m e := by
  obtain ⟨b, hb, hint⟩ := GeomCertificate.clear_denominators
    (D := fun _ : Fin n => Fin d) (J := Fin d) P
  let Q := fun i j => MvPolynomial.C b * P i j
  have hs (i : ι) (j : Fin d) : (Q i j).support ⊆ (P i j).support := by
    intro t ht
    rw [MvPolynomial.mem_support_iff] at ht ⊢
    rw [show Q i j = MvPolynomial.C b * P i j from rfl, MvPolynomial.coeff_C_mul] at ht
    exact right_ne_zero_of_mul ht
  refine ⟨Q, fun i j t ht => hd i j t (hs i j ht), ?_, ?_⟩
  · intro i j t ht
    rw [show Q i j = MvPolynomial.C b * P i j from rfl, MvPolynomial.coeff_C_mul]
    exact hint i j t (hs i j ht)
  · rintro i x y ⟨F, hn, hv, hc⟩
    have hb' : φ b ≠ 0 := fun h => hb (φ.injective (h.trans (map_zero φ).symm))
    refine ⟨fun j => φ b * F j, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
      exact Function.ne_iff.mpr ⟨j, mul_ne_zero hb' hj⟩
    · intro j
      simp only [Q, map_mul, MvPolynomial.map_C, MvPolynomial.eval_C, hv j]
    · intro i j
      rw [mul_assoc, mul_assoc, hc i j]

end Q476.Algo.VectorCert

namespace Q476.Algo.Instance

open VectorCert

variable {K L ι κ : Type*} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [Field L] [DecidableEq L] [Algebra K L] [IsAlgClosed L] {d : ℕ}
  (a : Instance K d) (step b degree triplePower pairPower : ℕ)
  (projected : List (List (PolyExpr (Fin d) K)))
  (P : ι → Fin d → MvPolynomial (Vars 2 d) K)
  (Q : κ → Fin d → MvPolynomial (Vars 1 d) K)
  (stepPos : 0 < step) (bPos : 1 ≤ b) (mPos : 0 < triplePower) (lPos : 0 < pairPower)
  (homogeneous : ∀ f ∈ projected, ∀ p ∈ f, ∃ n : ℕ, p.toMv.IsHomogeneous n)
  (hdP : ∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d)
    (P i j) triplePower ![b, 1])
  (hiP : ∀ i j, ∀ t ∈ (P i j).support, IsIntegral ℤ ((P i j).coeff t))
  (hdQ : ∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
    (Q i j) pairPower ![b^(degree+1)*degree+1])
  (hiQ : ∀ i j, ∀ t ∈ (Q i j).support, IsIntegral ℤ ((Q i j).coeff t))
  (proper : ∃ x : NormalPoint L d,
    DNF.Holds (DNF.baseChange (algebraMap K L) a.surface) x.val ∧
    ¬ DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula a.target projected)) x.val)
  (triple : ∀ x y z : NormalPoint L d,
    DNF.Holds (DNF.baseChange (algebraMap K L) a.surface) x.val →
    partialIterate (projectiveStep (a.charts.map (mapChart (algebraMap K L)))) step x = some y →
    partialIterate (projectiveStep (a.charts.map (mapChart (algebraMap K L)))) step y = some z →
    ¬ DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula a.target projected)) x.val →
    ∃ i, WorksMv (fun j => MvPolynomial.map (algebraMap K L) (P i j))
      ![x.val, z.val] y.val triplePower (4*b+2))
  (pair : ∀ x y : NormalPoint L d,
    DNF.Holds (DNF.baseChange (algebraMap K L) a.surface) x.val →
    partialIterate (projectiveStep (a.charts.map (mapChart (algebraMap K L))))
      (step * (degree+1)) x = some y →
    DNF.Holds (DNF.baseChange (algebraMap K L) (exceptionFormula a.target projected)) y.val →
    ∃ i, WorksMv (fun j => MvPolynomial.map (algebraMap K L) (Q i j))
      ![x.val] y.val pairPower 1)

include stepPos bPos mPos lPos homogeneous hdP hiP hdQ hiQ proper triple pair

theorem accept_of_encodes {triples : List (Form K 2 d)} {pairs : List (Form K 1 d)}
    (encP : Encodes triples P) (encQ : Encodes pairs Q) :
    a.accept ⟨step, b, degree, triplePower, pairPower, projected, triples, pairs⟩ = true := by
  apply (a.accept_iff _).mpr
  refine ⟨stepPos, bPos, mPos, lPos, encP.test_eq_true a.table _ _ hdP hiP,
    encQ.test_eq_true a.table _ _ hdQ hiQ, ?_, homogeneous⟩
  apply (Proposal.geometricTests_iff _ _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨x, hx, outside⟩ := proper
    apply (GeometricSearch.sat_baseChange_iff (L := L) _).mpr
    refine ⟨x.val, ?_⟩
    rw [DNF.baseChange_inter, DNF.baseChange_compl, DNF.holds_inter, DNF.holds_compl]
    exact ⟨hx, outside⟩
  · apply tripleTest_complete (L := L)
    intro x y z hx xy yz outside
    exact (encP.works_over_iff (algebraMap K L) ![x.val, z.val] y.val triplePower
      (4*b+2)).mpr (triple x y z hx xy yz outside)
  · apply pairTest_complete (L := L)
    intro x y hx xy inside
    exact (encQ.works_over_iff (algebraMap K L) ![x.val] y.val pairPower 1).mpr
      (pair x y hx xy inside)

theorem possible [Finite ι] [Finite κ] : ∃ p, a.accept p = true := by
  obtain ⟨triples, encP⟩ := exists_encodes P
  obtain ⟨pairs, encQ⟩ := exists_encodes Q
  exact ⟨⟨step, b, degree, triplePower, pairPower, projected, triples, pairs⟩,
    accept_of_encodes (L := L) a step b degree triplePower pairPower projected P Q
      stepPos bPos mPos lPos homogeneous hdP hiP hdQ hiQ proper triple pair encP encQ⟩

omit hiP hiQ in
theorem possible_of_families [Finite ι] [Finite κ] : ∃ p, a.accept p = true := by
  obtain ⟨P', hdP', hiP', worksP⟩ :=
    integral_family (algebraMap K L) P triplePower (4*b+2) ![b, 1] hdP
  obtain ⟨Q', hdQ', hiQ', worksQ⟩ :=
    integral_family (algebraMap K L) Q pairPower 1 ![b^(degree+1)*degree+1] hdQ
  refine possible (L := L) a step b degree triplePower pairPower projected P' Q'
    stepPos bPos mPos lPos homogeneous hdP' hiP' hdQ' hiQ' proper ?_ ?_
  · intro x y z hx xy yz outside
    obtain ⟨i, ok⟩ := triple x y z hx xy yz outside
    exact ⟨i, worksP i _ _ ok⟩
  · intro x y hx xy inside
    obtain ⟨i, ok⟩ := pair x y hx xy inside
    exact ⟨i, worksQ i _ _ ok⟩

end Q476.Algo.Instance
