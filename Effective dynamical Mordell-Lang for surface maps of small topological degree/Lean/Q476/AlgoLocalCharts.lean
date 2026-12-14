import Q476.AlgoNormalize
import Q476.AlgoInput

namespace Q476.Algo.LocalCharts

variable {R : Type*} [CommRing R] {d : ℕ}

def Cross (F G : Fin d → R) : Prop := ∀ i j, G i * F j = G j * F i

def RegularAt (F : Fin d → R) (p : Ideal R) : Prop :=
  ∃ j, ∃ u : R, u ∉ p ∧ ∀ i, u * F i ∈ Ideal.span {F j}

theorem Cross.regularAt {F G : Fin d → R} (cross : Cross F G)
    (p : Ideal R) (j : Fin d) (nonzero : G j ∉ p) : RegularAt F p := by
  refine ⟨j, G j, nonzero, fun i => Ideal.mem_span_singleton.mpr ⟨G i, ?_⟩⟩
  exact (cross j i).trans (mul_comm _ _)

variable [IsDomain R]

/-- Common denominators produce local tuples even at base points of the input. -/
theorem regularAt_iff (F : Fin d → R) (generic : F ≠ 0) (p : Ideal R) :
    RegularAt F p ↔ ∃ G, Cross F G ∧ ∃ j, G j ∉ p := by
  constructor
  · rintro ⟨j, u, hu, divisible⟩
    have divide : ∀ i, ∃ z, u * F i = F j * z :=
      fun i => Ideal.mem_span_singleton.mp (divisible i)
    choose G hG using divide
    have nz : F j ≠ 0 := by
      intro hz
      apply generic
      funext i
      have h : u * F i = 0 := by rw [hG i, hz, zero_mul]
      exact (mul_eq_zero.mp h).resolve_left (fun he => hu (he.symm ▸ p.zero_mem))
    have pivot : G j = u := mul_left_cancel₀ nz ((hG j).symm.trans (mul_comm _ _))
    refine ⟨G, ?_, j, by rwa [pivot]⟩
    intro i k
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, ← hG i, ← mul_assoc, ← hG k, mul_right_comm]
  · rintro ⟨G, cross, j, hj⟩
    exact cross.regularAt p j hj

theorem Cross.agree {F G H : Fin d → R} (left : Cross F G) (right : Cross F H)
    (generic : F ≠ 0) : Cross G H := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp generic
  intro i j
  apply mul_right_cancel₀ ht
  calc
    H i * G j * F t = H i * (G j * F t) := mul_assoc _ _ _
    _ = H i * (G t * F j) := by rw [left j t]
    _ = (H i * F j) * G t := by ac_rfl
    _ = (H j * F i) * G t := by rw [right i j]
    _ = H j * (G t * F i) := by ac_rfl
    _ = H j * G i * F t := by rw [← left i t, mul_assoc]

variable {K : Type*} [Field K] [DecidableEq K]

theorem decode_cross {v w : Fin d → K} (cross : Cross v w) (hv : v ≠ 0) (hw : w ≠ 0) :
    decode ⟨v, hv⟩ = decode ⟨w, hw⟩ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  have hwi : w i ≠ 0 := by
    intro hz
    apply hw
    funext j
    apply mul_right_cancel₀ hi
    change w j * v i = 0 * v i
    rw [cross j i, hz, zero_mul, zero_mul]
  apply decode_scaled _ _ (w i / v i) (div_ne_zero hwi hi)
  intro j
  change w j = w i / v i * v j
  rw [div_mul_eq_mul_div, eq_div_iff hi, cross j i]

def Represents (F : Fin d → R) (v : R →+* K) (q : NormalPoint K d) : Prop :=
  ∃ G, Cross F G ∧ ∃ h : v ∘ G ≠ 0, decode ⟨v ∘ G, h⟩ = q

theorem represents_iff_regular (F : Fin d → R) (generic : F ≠ 0) (v : R →+* K) :
    (∃ q, Represents F v q) ↔ RegularAt F (RingHom.ker v) := by
  rw [regularAt_iff F generic]
  constructor
  · rintro ⟨q, G, cross, h, _⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact ⟨G, cross, j, hj⟩
  · rintro ⟨G, cross, j, hj⟩
    have h : v ∘ G ≠ 0 := fun e => hj (congrFun e j)
    exact ⟨_, G, cross, h, rfl⟩

theorem represents_unique {F : Fin d → R} (generic : F ≠ 0) {v : R →+* K}
    {p q : NormalPoint K d} (hp : Represents F v p) (hq : Represents F v q) : p = q := by
  obtain ⟨G, left, hG, rfl⟩ := hp
  obtain ⟨H, right, hH, rfl⟩ := hq
  refine decode_cross ?_ hG hH
  intro i j
  simpa only [Function.comp_apply, map_mul] using congrArg v (left.agree right generic i j)

variable (π : MvPolynomial (Fin d) K →+* R)

noncomputable def classes (G : Fin d → PolyExpr (Fin d) K) : Fin d → R :=
  fun i => π (G i).toMv

theorem value_classes (v : R →+* K) (p : NormalPoint K d)
    (factor : ∀ P, v (π P) = MvPolynomial.eval p.val P)
    (G : Fin d → PolyExpr (Fin d) K) : v ∘ classes π G = chartValue G p.val := by
  funext i
  exact (factor (G i).toMv).trans (PolyExpr.value_eq_eval _ _).symm

/-- A finite list covering the local division locus provides the orbit interface. -/
theorem atlasOnOrbit (F : Fin d → R) (generic : F ≠ 0)
    (charts : List (Fin d → PolyExpr (Fin d) K))
    (valid : ∀ G ∈ charts, Cross F (classes π G))
    (f : NormalPoint K d → Option (NormalPoint K d)) (P : NormalPoint K d)
    (legal : OrbitDefined f P)
    (model : ∀ n p, partialIterate f n P = some p →
      ∃ v : R →+* K, (∀ Q, v (π Q) = MvPolynomial.eval p.val Q) ∧
        ∀ q, f p = some q ↔ Represents F v q)
    (cover : ∀ v : R →+* K, RegularAt F (RingHom.ker v) →
      ∃ G ∈ charts, v ∘ classes π G ≠ 0) :
    AtlasOnOrbit (fun x : NormalPoint K d => x.val) decode charts f P := by
  constructor
  · intro n p hp
    obtain ⟨v, factor, graph⟩ := model n p hp
    have next := orbitPoint_next f P legal n
    rw [Option.some.inj ((partialIterate_orbitPoint f P legal n).symm.trans hp)] at next
    obtain ⟨G, hG, hn⟩ := cover v
      ((represents_iff_regular F generic v).mp ⟨_, (graph _).mp next⟩)
    rw [value_classes π v p factor G] at hn
    exact ⟨G, hG, hn⟩
  · intro n p hp G hG hn
    obtain ⟨v, factor, graph⟩ := model n p hp
    apply (graph _).mpr
    refine ⟨classes π G, valid G hG, ?_⟩
    rw [value_classes π v p factor G]
    exact ⟨hn, rfl⟩

end Q476.Algo.LocalCharts
