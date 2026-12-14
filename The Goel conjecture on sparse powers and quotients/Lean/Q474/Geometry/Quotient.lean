import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Character lattice of the quotient torus

The lattice of weight differences need not be primitive. Its saturation is
the kernel of the quotient map followed by killing the torsion. A basis of
that kernel extends, without changing any of its vectors, to an integral basis.
The last two results treat the time coordinate in a lattice of pairs (b,u).
-/

namespace Q474.Geometry

open Module

section Saturation

variable {M : Type*} [AddCommGroup M] (L : Submodule ℤ M)

/-- Saturation of the lattice of differences of monomial weights. -/
noncomputable def characterSaturation : Submodule ℤ M :=
  LinearMap.ker ((Submodule.torsion ℤ (M ⧸ L)).mkQ.comp L.mkQ)

theorem mem_characterSaturation (x : M) :
    x ∈ characterSaturation L ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ L := by
  rw [characterSaturation, LinearMap.mem_ker, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n.val, nonZeroDivisors.coe_ne_zero n, ?_⟩
    change n.val • L.mkQ x = 0 at hn
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hn
  · rintro ⟨n, hn, hx⟩
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn⟩, ?_⟩
    change n • L.mkQ x = 0
    rwa [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

theorem le_characterSaturation : L ≤ characterSaturation L := by
  intro x hx
  exact (mem_characterSaturation L x).2 ⟨1, one_ne_zero, by simpa using hx⟩

theorem characterSaturation_smul_iff {n : ℤ} (hn : n ≠ 0) (x : M) :
    n • x ∈ characterSaturation L ↔ x ∈ characterSaturation L := by
  constructor
  · intro hx
    obtain ⟨a, ha, hax⟩ := (mem_characterSaturation L _).1 hx
    exact (mem_characterSaturation L _).2
      ⟨a * n, mul_ne_zero ha hn, by rwa [mul_smul]⟩
  · exact (characterSaturation L).smul_mem n

theorem characterSaturation_le_iff (N : Submodule ℤ M)
    (hN : ∀ (n : ℤ), n ≠ 0 → ∀ x : M, n • x ∈ N → x ∈ N) :
    characterSaturation L ≤ N ↔ L ≤ N := by
  refine ⟨fun h => (le_characterSaturation L).trans h, ?_⟩
  intro h x hx
  obtain ⟨n, hn, hnx⟩ := (mem_characterSaturation L x).1 hx
  exact hN n hn x (h hnx)

@[simp] theorem characterSaturation_idem :
    characterSaturation (characterSaturation L) = characterSaturation L := by
  refine le_antisymm ?_ (le_characterSaturation _)
  apply (characterSaturation_le_iff (characterSaturation L) (characterSaturation L)
    (fun _ hn x => (characterSaturation_smul_iff L hn x).1)).2
  exact le_rfl

theorem characterSaturation_quotient_torsionFree :
    Module.IsTorsionFree ℤ (M ⧸ characterSaturation L) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro n y hy
  by_cases hn : n = 0
  · exact Or.inl hn
  obtain ⟨x, rfl⟩ := (characterSaturation L).mkQ_surjective y
  right
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (characterSaturation_smul_iff L hn x).1 hy

theorem characterSaturation_quotient_finrank :
    finrank ℤ (M ⧸ characterSaturation L) = finrank ℤ (M ⧸ L) := by
  let e := LinearMap.quotKerEquivOfSurjective
    ((Submodule.torsion ℤ (M ⧸ L)).mkQ.comp L.mkQ)
    ((Submodule.torsion ℤ (M ⧸ L)).mkQ_surjective.comp L.mkQ_surjective)
  exact e.finrank_eq.trans (finrank_quotient_eq_of_le_torsion le_rfl)

theorem characterSaturation_finrank [Module.Finite ℤ M] :
    finrank ℤ (characterSaturation L) = finrank ℤ L := by
  have h := (characterSaturation L).finrank_quotient_add_finrank
  rw [characterSaturation_quotient_finrank] at h
  exact Nat.add_left_cancel (h.trans L.finrank_quotient_add_finrank.symm)

theorem characterSaturation_quotient_free [Module.Finite ℤ M] :
    Module.Free ℤ (M ⧸ characterSaturation L) := by
  let := characterSaturation_quotient_torsionFree L
  exact Module.free_of_finite_type_torsion_free'

/-- Splitting on characters. The first summand is included unchanged and
the second summand maps to itself under reduction modulo the saturation. -/
theorem characterSaturation_splitting [Module.Finite ℤ M] :
    ∃ e : (characterSaturation L × (M ⧸ characterSaturation L)) ≃ₗ[ℤ] M,
      (∀ x : characterSaturation L, e (x, 0) = x.val) ∧
      ∀ z, (characterSaturation L).mkQ (e z) = z.2 := by
  let := characterSaturation_quotient_free L
  obtain ⟨s, hs⟩ := (characterSaturation L).mkQ.exists_rightInverse_of_surjective
    (characterSaturation L).range_mkQ
  have hsection (y : M ⧸ characterSaturation L) : (characterSaturation L).mkQ (s y) = y :=
    DFunLike.congr_fun hs y
  let f := (characterSaturation L).subtype.coprod s
  have hq (z : characterSaturation L × (M ⧸ characterSaturation L)) :
      (characterSaturation L).mkQ (f z) = z.2 := by
    change (characterSaturation L).mkQ (z.1.val + s z.2) = z.2
    rw [map_add, hsection, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (characterSaturation L)).mpr z.1.property, zero_add]
  have hf : Function.Bijective f := by
    constructor
    · intro z w h
      have he := (hq z).symm.trans ((congrArg (characterSaturation L).mkQ h).trans (hq w))
      change z.1.val + s z.2 = w.1.val + s w.2 at h
      rw [he] at h
      exact Prod.ext (Subtype.ext (add_right_cancel h)) he
    · intro x
      have hx : x - s ((characterSaturation L).mkQ x) ∈ characterSaturation L := by
        apply (Submodule.Quotient.mk_eq_zero (characterSaturation L)).mp
        change (characterSaturation L).mkQ (x - s ((characterSaturation L).mkQ x)) = 0
        rw [map_sub, hsection, sub_self]
      exact ⟨(⟨_, hx⟩, (characterSaturation L).mkQ x), sub_add_cancel _ _⟩
  refine ⟨LinearEquiv.ofBijective f hf, ?_, hq⟩
  intro x
  change x.val + s 0 = x.val
  rw [map_zero, add_zero]

/-- Every prescribed integral basis extends, and the additional vectors
project to the prescribed basis of the free quotient. -/
theorem characterSaturation_extend_basis [Module.Finite ℤ M] {ι κ : Type*}
    (b : Basis ι ℤ (characterSaturation L)) (c : Basis κ ℤ (M ⧸ characterSaturation L)) :
    ∃ B : Basis (ι ⊕ κ) ℤ M, (∀ i, B (.inl i) = (b i).val) ∧
      ∀ j, (characterSaturation L).mkQ (B (.inr j)) = c j := by
  obtain ⟨e, he, hq⟩ := characterSaturation_splitting L
  refine ⟨(b.prod c).map e, ?_, ?_⟩
  · intro i
    rw [Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, he]
  · intro j
    rw [Basis.map_apply, hq, Basis.prod_apply_inr_snd]

theorem characterSaturation_exists_extension [Module.Finite ℤ M] {ι : Type*}
    (b : Basis ι ℤ (characterSaturation L)) :
    ∃ B : Basis (ι ⊕ Fin (finrank ℤ (M ⧸ L))) ℤ M, ∀ i, B (.inl i) = (b i).val := by
  let := characterSaturation_quotient_free L
  obtain ⟨B, hB, _⟩ := characterSaturation_extend_basis L b
    (Module.finBasisOfFinrankEq ℤ _ (characterSaturation_quotient_finrank L))
  exact ⟨B, hB⟩

end Saturation

section TimeAxis

variable {E ι : Type*} [AddCommGroup E] (L : Submodule ℤ (ℤ × E))
  (b : Basis ι ℤ (characterSaturation L))

/-- The quotient retains only time exactly when its nonzero saturated
character lattice is the entire time axis. -/
theorem characterSaturation_time_axis (hne : L ≠ ⊥) (ht : ∀ i, (b i).val.2 = 0)
    (v : ℤ × E) : v ∈ characterSaturation L ↔ v.2 = 0 := by
  have hproj : (LinearMap.snd ℤ ℤ E).comp (characterSaturation L).subtype = 0 :=
    b.ext fun i => ht i
  have hp (x : ℤ × E) (hx : x ∈ characterSaturation L) : x.2 = 0 := by
    have h := DFunLike.congr_fun hproj (⟨x, hx⟩ : characterSaturation L)
    exact h
  refine ⟨hp v, fun hv => ?_⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx2 := hp x (le_characterSaturation L hx)
  have hx1 : x.1 ≠ 0 := fun h => hx0 (Prod.ext h hx2)
  have he (y : ℤ × E) (hy : y.2 = 0) : y.1 • ((1, 0) : ℤ × E) = y := by
    apply Prod.ext
    · change y.1 • (1 : ℤ) = y.1
      rw [smul_eq_mul, mul_one]
    · change y.1 • (0 : E) = y.2
      rw [smul_zero, hy]
  have hu : (1, (0 : E)) ∈ characterSaturation L :=
    (mem_characterSaturation L _).2 ⟨x.1, hx1, by rwa [he x hx2]⟩
  simpa only [he v hv] using (characterSaturation L).smul_mem v.1 hu

/-- If every quotient character is pure time, the quotient has rank one
and its basis character is either t or its inverse. -/
theorem characterSaturation_pure_time (hne : L ≠ ⊥) (ht : ∀ i, (b i).val.2 = 0) :
    finrank ℤ (characterSaturation L) = 1 ∧
      ∀ i, (b i).val.1 = 1 ∨ (b i).val.1 = -1 := by
  have haxis := characterSaturation_time_axis L b hne ht
  let u : characterSaturation L := ⟨(1, 0), (haxis _).2 rfl⟩
  have hu (x : characterSaturation L) : x.val.1 • u = x := by
    apply Subtype.ext
    apply Prod.ext
    · change x.val.1 • (1 : ℤ) = x.val.1
      rw [smul_eq_mul, mul_one]
    · change x.val.1 • (0 : E) = x.val.2
      rw [smul_zero, (haxis _).1 x.property]
  constructor
  · let f := (LinearMap.fst ℤ ℤ E).comp (characterSaturation L).subtype
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        change x.val.1 = y.val.1 at h
        exact (hu x).symm.trans ((congrArg (fun n : ℤ => n • u) h).trans (hu y))
      · intro n
        exact ⟨⟨(n, 0), (haxis _).2 rfl⟩, rfl⟩
    exact (LinearEquiv.ofBijective f hf).finrank_eq.trans (Module.finrank_self ℤ)
  · intro i
    apply Int.isUnit_eq_one_or
    apply isUnit_iff_dvd_one.mpr
    refine ⟨b.repr u i, ?_⟩
    have h := congrArg (fun x => b.repr x i) (hu (b i))
    simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.repr_self,
      Finsupp.single_eq_same] using h.symm

end TimeAxis

end Q474.Geometry
