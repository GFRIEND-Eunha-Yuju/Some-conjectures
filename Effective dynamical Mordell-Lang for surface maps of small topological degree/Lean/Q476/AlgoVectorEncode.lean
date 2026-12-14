import Q476.AlgoVector

/-! Every finite geometric vector family has a finite expression list with
the same pointwise acceptance condition, simultaneously for all points. -/

namespace Q476.Algo.VectorCert

variable {K ι : Type*} [Field K] {n d : ℕ}

def Encodes (ps : List (Form K n d)) (P : ι → Fin d → MvPolynomial (Vars n d) K) : Prop :=
  (∀ p ∈ ps, ∃ i, ∀ j, (p j).toMv = P i j) ∧
  ∀ i, ∃ p ∈ ps, ∀ j, (p j).toMv = P i j

theorem exists_encodes [Finite ι] (P : ι → Fin d → MvPolynomial (Vars n d) K) :
    ∃ ps, Encodes ps P := by
  classical
  letI := Fintype.ofFinite ι
  choose p hp using fun i j => PolyExpr.toMv_surjective (P i j)
  refine ⟨(Finset.univ : Finset ι).toList.map p, ?_, ?_⟩
  · intro q hq
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact ⟨i, hp i⟩
  · intro i
    exact ⟨p i, List.mem_map.mpr ⟨i, by simp, rfl⟩, hp i⟩

def WorksMv (P : Fin d → MvPolynomial (Vars n d) K)
    (x : Fin n → Fin d → K) (y : Fin d → K) (m e : ℕ) : Prop :=
  ∃ F : Fin d → K, F ≠ 0 ∧
    (∀ j, F j = MvPolynomial.eval
      (GeomLocal.coordinates (D := fun _ : Fin n => Fin d) x y) (P j)) ∧
    ∀ i j, F i * y j ^ (m * (e+1)) = F j * y i ^ (m * (e+1))

theorem works_iff_mv {p : Form K n d} {P : Fin d → MvPolynomial (Vars n d) K}
    (h : ∀ j, (p j).toMv = P j) (x : Fin n → Fin d → K) (y : Fin d → K) (m e : ℕ) :
    Works p x y m e ↔ WorksMv P x y m e := by
  have hv (j : Fin d) : value p x y j = MvPolynomial.eval
      (GeomLocal.coordinates (D := fun _ : Fin n => Fin d) x y) (P j) := by
    rw [value_eq_eval, h j]
  constructor
  · rintro ⟨hn, hc⟩
    exact ⟨_, hn, hv, hc⟩
  · rintro ⟨F, hn, hf, hc⟩
    have heq : value p x y = F := funext fun j => (hv j).trans (hf j).symm
    rw [Works, heq]
    exact ⟨hn, hc⟩

theorem Encodes.family_iff [DecidableEq K] {ps : List (Form K n d)}
    {P : ι → Fin d → MvPolynomial (Vars n d) K} (h : Encodes ps P)
    (x : Fin n → Fin d → K) (y : Fin d → K) (m e : ℕ) :
    family ps x y m e = true ↔ ∃ i, WorksMv (P i) x y m e := by
  rw [VectorCert.family_iff]
  constructor
  · rintro ⟨p, hp, ok⟩
    obtain ⟨i, hi⟩ := h.1 p hp
    exact ⟨i, (works_iff_mv hi x y m e).mp ok⟩
  · rintro ⟨i, hi⟩
    obtain ⟨p, hp, heq⟩ := h.2 i
    exact ⟨p, hp, (works_iff_mv heq x y m e).mpr hi⟩

end Q476.Algo.VectorCert
