import Q476.AlgoPath
import Q476.AlgoDistinct
import Q476.AlgoDominance

/-! An algebraic test of a dominant return. Paths use one variable per
coordinate and time. Containment uses one path and nonconstancy uses two. -/

namespace Q476.Algo

variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}

/-- Consecutive legal steps starting in the specified constructible set. -/
def startsIn (charts : List (Fin d → PolyExpr (Fin d) K)) (m : ℕ) (C : DNF (Fin d) K) :
    DNF (Fin (m+1) × Fin d) K :=
  DNF.inter (pathFormula charts m) (DNF.rename (fun i => (0, i)) C)

theorem startsIn_extract (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (C : DNF (Fin d) K) (z : Fin (m+1) × Fin d → K)
    (hz : DNF.Holds (startsIn charts m C) z) :
    ∃ x y : NormalPoint K d, DNF.Holds C x.val ∧
      partialIterate (projectiveStep charts) m x = some y ∧
      (fun i => z (Fin.last m, i)) = y.val := by
  rw [startsIn, DNF.holds_inter, DNF.holds_rename] at hz
  obtain ⟨x, y, hx, hy, run⟩ := pathFormula_points charts m z hz.1
  exact ⟨x, y, hx ▸ hz.2, run, hy⟩

theorem startsIn_pack (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (C : DNF (Fin d) K) (x y : NormalPoint K d)
    (hx : DNF.Holds C x.val) (run : partialIterate (projectiveStep charts) m x = some y) :
    ∃ z : Fin (m+1) × Fin d → K, DNF.Holds (startsIn charts m C) z ∧
      (fun i => z (Fin.last m, i)) = y.val := by
  obtain ⟨z, hz, firstEq, lastEq⟩ := (pathFormula_iff charts m x y).mpr run
  refine ⟨z, ?_, lastEq⟩
  rw [startsIn, DNF.holds_inter, DNF.holds_rename]
  exact ⟨hz, firstEq.symm ▸ hx⟩

variable (zeroSystem : ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
  List (PolyExpr ι K) → Bool)

def dominantReturn (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (C : DNF (Fin d) K) : Bool :=
  let paths := startsIn charts m C
  DNF.subset (@zeroSystem) paths (DNF.rename (fun i => (Fin.last m, i)) C) &&
    DNF.distinctSat (@zeroSystem) paths (fun i : Fin d => (Fin.last m, i))

variable (correct : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ps : List (PolyExpr ι K)),
  zeroSystem ps = true ↔ ∃ x : ι → K, ∀ p ∈ ps, p.value x = 0)

include correct

theorem dominantReturn_iff (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (C : DNF (Fin d) K) :
    dominantReturn (@zeroSystem) charts m C = true ↔
    (∀ x y : NormalPoint K d, DNF.Holds C x.val →
      partialIterate (projectiveStep charts) m x = some y → DNF.Holds C y.val) ∧
    ∃ x y u v : NormalPoint K d, DNF.Holds C x.val ∧ DNF.Holds C u.val ∧
      partialIterate (projectiveStep charts) m x = some y ∧
      partialIterate (projectiveStep charts) m u = some v ∧ y ≠ v := by
  simp only [dominantReturn, Bool.and_eq_true, DNF.subset_iff (@zeroSystem) (@correct),
    DNF.holds_rename, DNF.distinctSat_iff (@zeroSystem) (@correct)]
  constructor
  · rintro ⟨into, z, w, hz, hw, ne⟩
    constructor
    · intro x y hx run
      obtain ⟨a, ha, endEq⟩ := startsIn_pack charts m C x y hx run
      rw [← endEq]
      exact into a ha
    · obtain ⟨x, y, hx, xy, ey⟩ := startsIn_extract charts m C z hz
      obtain ⟨u, v, hu, uv, ev⟩ := startsIn_extract charts m C w hw
      refine ⟨x, y, u, v, hx, hu, xy, uv, ?_⟩
      intro h
      exact ne (ey.trans ((congrArg Subtype.val h).trans ev.symm))
  · rintro ⟨into, x, y, u, v, hx, hu, xy, uv, ne⟩
    constructor
    · intro z hz
      obtain ⟨p, q, hp, run, eq⟩ := startsIn_extract charts m C z hz
      rw [eq]
      exact into p q hp run
    · obtain ⟨z, hz, ey⟩ := startsIn_pack charts m C x y hx xy
      obtain ⟨w, hw, ev⟩ := startsIn_pack charts m C u v hu uv
      refine ⟨z, w, hz, hw, ?_⟩
      intro h
      exact ne (Subtype.ext (ey.symm.trans (h.trans ev)))

/-- Test for a dominant self-return using only the finite path formulas.
The domain is the locus of legal successive steps. -/
theorem dominantReturn_geometric [TopologicalSpace (NormalPoint K d)]
    [T1Space (NormalPoint K d)] (charts : List (Fin d → PolyExpr (Fin d) K))
    (m : ℕ) (F : DNF (Fin d) K) (C U : Set (NormalPoint K d))
    (f : NormalPoint K d → NormalPoint K d)
    (locus : ∀ x : NormalPoint K d, DNF.Holds F x.val ↔ x ∈ C)
    (graph : ∀ x ∈ C, ∀ y : NormalPoint K d, partialIterate (projectiveStep charts) m x = some y ↔
      x ∈ U ∧ f x = y)
    (closed : IsClosed C)
    (proper : ∀ S : Set (NormalPoint K d), S ⊆ C → IsClosed S → S ≠ C → S.Finite)
    (size : C.Subsingleton ∨ C.Infinite)
    (openRelative : ∃ V : Set (NormalPoint K d), IsOpen V ∧ C ∩ V = C ∩ U)
    (cont : ContinuousOn f U) :
    dominantReturn (@zeroSystem) charts m F = true ↔
      C.Infinite ∧ (C ∩ U).Nonempty ∧ Set.MapsTo f (C ∩ U) C ∧
        C ⊆ closure (f '' (C ∩ U)) := by
  rw [periodic_iff_two_images_relative closed proper size openRelative cont,
    dominantReturn_iff (@zeroSystem) (@correct)]
  constructor
  · rintro ⟨into, x, y, u, v, hx, hu, xy, uv, ne⟩
    have cx := (locus x).mp hx
    have cu := (locus u).mp hu
    obtain ⟨dx, hxy⟩ := (graph x cx y).mp xy
    obtain ⟨du, huv⟩ := (graph u cu v).mp uv
    refine ⟨?_, x, ⟨cx, dx⟩, u, ⟨cu, du⟩, ?_⟩
    · intro p hp
      exact (locus _).mp (into p (f p) ((locus p).mpr hp.1)
        ((graph p hp.1 _).mpr ⟨hp.2, rfl⟩))
    · rw [hxy, huv]
      exact ne
  · rintro ⟨into, x, hx, u, hu, ne⟩
    constructor
    · intro p q hp run
      have cp := (locus p).mp hp
      obtain ⟨dp, rfl⟩ := (graph p cp q).mp run
      exact (locus _).mpr (into ⟨cp, dp⟩)
    · exact ⟨x, f x, u, f u, (locus x).mpr hx.1, (locus u).mpr hu.1,
        (graph x hx.1 _).mpr ⟨hx.2, rfl⟩, (graph u hu.1 _).mpr ⟨hu.2, rfl⟩, ne⟩

end Q476.Algo
