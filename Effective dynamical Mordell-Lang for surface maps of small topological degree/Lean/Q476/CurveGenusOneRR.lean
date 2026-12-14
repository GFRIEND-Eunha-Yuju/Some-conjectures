import Mathlib
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.EllEqDegreeAddOneSubGenusFF
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.SinglePointSectionOrder
import Nyll.AlgebraicCurves.Divisors.Degree.DegreePoleDivisorEqFinrankAdjoin
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental
import Q476.CurveWeierstrassRelation
import Q476.CurveWeierstrassSmooth

/-!
# A Weierstrass model from Riemann–Roch in genus one

The successive jumps of the single-place spaces supply functions of pole
orders two and three. Their field indices are coprime. A single generator
would instead have a pole divisor of degree one, whose sections are constant.
-/

namespace Q476.CurveGenusOneRR

open AlgebraicCurve
open scoped IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem generate_of_indices (x y : F) (hx : Module.finrank K⟮x⟯ F = 2)
    (hy : Module.finrank K⟮y⟯ F = 3) :
    IntermediateField.adjoin K ({x, y} : Set F) = ⊤ := by
  have h₁ : K⟮x⟯ ≤ IntermediateField.adjoin K ({x, y} : Set F) := by
    apply IntermediateField.adjoin.mono
    simp
  have h₂ : K⟮y⟯ ≤ IntermediateField.adjoin K ({x, y} : Set F) := by
    apply IntermediateField.adjoin.mono
    simp
  have dvd := Nat.dvd_gcd (IntermediateField.finrank_dvd_of_le_left h₁)
    (IntermediateField.finrank_dvd_of_le_left h₂)
  rw [hx, hy, show Nat.gcd 2 3 = 1 by decide] at dvd
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (Nat.eq_one_of_dvd_one dvd)

variable [IsAlgClosed K]

private theorem algebraic_constant {f : F} (h : IsAlgebraic K f) :
    ∃ a : K, algebraMap K F a = f := by
  haveI : FiniteDimensional K K⟮f⟯ := IntermediateField.adjoin.finiteDimensional h.isIntegral
  obtain ⟨a, ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := K) (K := K⟮f⟯)).surjective ⟨f, IntermediateField.mem_adjoin_simple_self K f⟩
  exact ⟨a, congrArg (fun z : K⟮f⟯ => (z : F)) ha⟩

variable [IsCurveOver K F] [Algebra.EssFiniteType K F]

theorem ell_degree (genus : genusFF K F = 1) (D : Divisor K F) (hd : 1 ≤ D.degree) :
    (ell D : ℤ) = D.degree := by
  obtain ⟨t, ht, hfin, hsep⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have h := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable
    K t ht hfin hsep D (by omega)
  omega

theorem ell_single (genus : genusFF K F = 1) (P : Place K F) (n : ℕ) (hn : 0 < n) :
    ell (Finsupp.single P (n : ℤ)) = n := by
  have hd : Divisor.degree (Finsupp.single P (n : ℤ)) = (n : ℤ) := by
    rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  have h := ell_degree genus (Finsupp.single P (n : ℤ)) (by rw [hd]; omega)
  omega

theorem exists_exact_pole (genus : genusFF K F = 1) (P : Place K F) (n : ℕ) :
    ∃ f : F, f ≠ 0 ∧ f ∈ LSpace (Finsupp.single P ((n + 2 : ℕ) : ℤ)) ∧
      P.ord f = -((n + 2 : ℕ) : ℤ) ∧ Module.finrank K⟮f⟯ F = n + 2 := by
  classical
  have lo := ell_single genus P (n + 1) (by omega)
  have hi := ell_single genus P (n + 2) (by omega)
  haveI : FiniteDimensional K (LSpace (Finsupp.single P ((n + 1 : ℕ) : ℤ))) :=
    FiniteDimensional.of_finrank_eq_succ lo
  have jump : ∃ f : F, f ∈ LSpace (Finsupp.single P ((n + 2 : ℕ) : ℤ)) ∧
      f ∉ LSpace (Finsupp.single P ((n + 1 : ℕ) : ℤ)) := by
    by_contra bad
    have incl : LSpace (Finsupp.single P ((n + 2 : ℕ) : ℤ)) ≤
        LSpace (Finsupp.single P ((n + 1 : ℕ) : ℤ)) := by
      intro f hf
      by_contra hnot
      exact bad ⟨f, hf, hnot⟩
    have bound := Submodule.finrank_mono incl
    unfold ell at lo hi
    omega
  obtain ⟨f, hf, hnot⟩ := jump
  have nz : f ≠ 0 := by
    rintro rfl
    exact hnot (Submodule.zero_mem _)
  have exactOrder : P.ord f = -((n + 2 : ℕ) : ℤ) := by
    have h := ord_eq_neg_of_mem_lSpace_not_mem_sub_single P hf (by
      rw [← Finsupp.single_sub, show ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) by omega]
      exact hnot)
    rwa [Finsupp.single_eq_same] at h
  refine ⟨f, nz, hf, exactOrder, ?_⟩
  have tr : Transcendental K f := by
    intro alg
    obtain ⟨a, ha⟩ := algebraic_constant alg
    rw [← ha, P.ord_algebraMap] at exactOrder
    omega
  obtain ⟨t, _, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  haveI : FiniteDimensional K⟮t⟯ F := hfin
  haveI : FiniteDimensional K⟮f⟯ F := finiteDimensional_adjoin_of_transcendental t tr
  have degree := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    f tr (Finsupp.single P ((n + 2 : ℕ) : ℤ)) (by
      intro Q
      by_cases eq : Q = P
      · subst Q
        rw [Finsupp.single_eq_same, exactOrder]
        omega
      · have bound := (mem_lSpace_iff_ord.mp hf).resolve_left nz Q
        rw [Finsupp.single_eq_of_ne eq] at bound ⊢
        omega)
  rw [Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one] at degree
  omega

theorem generators (genus : genusFF K F = 1) (P : Place K F) :
    ∃ x y : F, x ≠ 0 ∧ y ≠ 0 ∧ x ∈ LSpace (Finsupp.single P 2) ∧
      y ∈ LSpace (Finsupp.single P 3) ∧ P.ord x = -2 ∧ P.ord y = -3 ∧
      IntermediateField.adjoin K ({x, y} : Set F) = ⊤ := by
  obtain ⟨x, nx, hx, ox, dx⟩ := exists_exact_pole genus P 0
  obtain ⟨y, ny, hy, oy, dy⟩ := exists_exact_pole genus P 1
  exact ⟨x, y, nx, ny, hx, hy, ox, oy, generate_of_indices x y dx dy⟩

theorem not_rational (genus : genusFF K F = 1) (t : F) :
    IntermediateField.adjoin K ({t} : Set F) ≠ ⊤ := by
  classical
  intro generated
  obtain ⟨z, hz, _, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have tr : Transcendental K t := by
    intro alg
    obtain ⟨a, ha⟩ := algebraic_constant alg
    have le : K⟮t⟯ ≤ (⊥ : IntermediateField K F) :=
      IntermediateField.adjoin_simple_le_iff.mpr ⟨a, ha⟩
    have hz' : z ∈ K⟮t⟯ := by rw [generated]; exact IntermediateField.mem_top
    obtain ⟨c, hc⟩ := le hz'
    change algebraMap K F c = z at hc
    rw [← hc] at hz
    apply hz
    apply isAlgebraic_algebraMap
  have index : Module.finrank K⟮t⟯ F = 1 := IntermediateField.finrank_eq_one_iff_eq_top.mpr generated
  haveI : FiniteDimensional K⟮t⟯ F := FiniteDimensional.of_finrank_eq_succ (n := 0) index
  obtain ⟨div, ord, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) t tr.ne_zero
  let poles : Divisor K F := div.mapRange (fun n => max 0 (-n)) (by simp)
  have atPlace : ∀ Q : Place K F, poles Q = max 0 (-Q.ord t) := by
    intro Q
    simp only [poles, Finsupp.mapRange_apply, ord]
  have deg := degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental t tr poles atPlace
  rw [index, Nat.cast_one] at deg
  have dim : ell poles = 1 := by
    have h := ell_degree genus poles deg.ge
    omega
  have constants := constantsAreBase_of_isAlgClosed_of_transcendental t tr
  haveI : FiniteDimensional K (LSpace poles) := FiniteDimensional.of_finrank_eq_succ (n := 0) dim
  have incl : LSpace (0 : Divisor K F) ≤ LSpace poles := by
    apply lSpace_mono
    intro Q
    rw [atPlace]
    exact le_max_left _ _
  have eq := Submodule.eq_of_le_of_finrank_eq incl
    ((ell_zero_eq_one_of_constantsAreBase constants).trans dim.symm)
  have mem : t ∈ LSpace poles := by
    apply mem_lSpace_iff_ord.mpr
    refine Or.inr fun Q => ?_
    rw [atPlace]
    omega
  rw [← eq, show LSpace (0 : Divisor K F) = LinearMap.range (Algebra.linearMap K F)
    from constants] at mem
  obtain ⟨a, ha⟩ := mem
  change algebraMap K F a = t at ha
  rw [← ha] at tr
  apply tr
  apply isAlgebraic_algebraMap

theorem exists_elliptic_model [CharZero K] (genus : genusFF K F = 1) (P : Place K F) :
    ∃ (W : WeierstrassCurve K) (x y : F), W.IsElliptic ∧
      (W.baseChange F).toAffine.Equation x y ∧
      IntermediateField.adjoin K ({x, y} : Set F) = ⊤ := by
  obtain ⟨x, y, nx, ny, hx, hy, ox, oy, gen⟩ := generators genus P
  obtain ⟨W, X, Y, eq, generated⟩ := CurveWeierstrassRelation.exists_model P nx ny hx hy ox oy
    (ell_single genus P 6 (by decide)) gen
  exact ⟨W, X, Y, CurveWeierstrassSmooth.isElliptic W eq generated (not_rational genus),
    eq, generated⟩

theorem exists_model_of_genus_one [CharZero K] (genus : genusFF K F = 1) :
    ∃ (W : WeierstrassCurve K) (x y : F), W.IsElliptic ∧
      (W.baseChange F).toAffine.Equation x y ∧
      IntermediateField.adjoin K ({x, y} : Set F) = ⊤ := by
  classical
  obtain ⟨t, ht, hf, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  haveI : FiniteDimensional K⟮t⟯ F := hf
  have place : Nonempty (Place K F) := by
    by_contra none
    have mem : t ∈ LSpace (0 : Divisor K F) :=
      mem_lSpace_iff_ord.mpr (.inr (fun P => (none ⟨P⟩).elim))
    rw [show LSpace (0 : Divisor K F) = LinearMap.range (Algebra.linearMap K F) from
      constantsAreBase_of_isAlgClosed_of_transcendental t ht] at mem
    obtain ⟨a, ha⟩ := mem
    change algebraMap K F a = t at ha
    rw [← ha] at ht
    apply ht
    apply isAlgebraic_algebraMap
  exact exists_elliptic_model genus place.some

end Q476.CurveGenusOneRR
