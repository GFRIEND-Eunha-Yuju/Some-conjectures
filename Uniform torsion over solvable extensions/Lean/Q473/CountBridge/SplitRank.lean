import Q473.CountBridge.GeomFibers
import Q473.CountBridge.Descent

open AlgebraicGeometry CategoryTheory Topology

namespace Q473.CountBridge

universe u

/-- Contraction of a closed point through a finite-type map over a Jacobson ring. -/
theorem maximal_under_finite_type {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [IsJacobsonRing R] [Algebra.FiniteType R S]
    (P : Ideal S) [P.IsMaximal] : (P.under R).IsMaximal := by
  let := Ideal.Quotient.field P
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType R S)
  have h := MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing
    ((Ideal.Quotient.mk P).comp f.toRingHom)
    (by
      intro y
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨w, rfl⟩ := hf s
      exact ⟨w, rfl⟩)
  have he : ((Ideal.Quotient.mk P).comp f.toRingHom).comp MvPolynomial.C =
      (Ideal.Quotient.mk P).comp (algebraMap R S) :=
    RingHom.ext fun t => congrArg (Ideal.Quotient.mk P) (f.commutes t)
  rw [he] at h
  have hp : P.under R = Ideal.comap ((Ideal.Quotient.mk P).comp (algebraMap R S)) ⊥ := by
    ext t
    change algebraMap R S t ∈ P ↔ Ideal.Quotient.mk P (algebraMap R S t) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  rw [hp]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ h ⊥

/-- Each variable contributes one to the height of a closed point. -/
theorem height_ge_variables {K : Type*} [Field K] (n : ℕ)
    (P : Ideal (MvPolynomial (Fin n) K)) [P.IsMaximal] : (n : ℕ∞) ≤ P.height := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).symm.toRingEquiv
    let Q := P.comap e
    have : Q.IsMaximal := Ideal.comap_isMaximal_of_equiv e
    have : (Q.under (MvPolynomial (Fin n) K)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hlie : Q.LiesOver (Q.under (MvPolynomial (Fin n) K)) := ⟨rfl⟩
    rw [← e.height_comap P, Polynomial.height_eq_height_add_one
      (Q.under (MvPolynomial (Fin n) K)) Q, Nat.cast_succ]
    exact add_le_add (ih _) le_rfl

/-- An étale chart is flat, so a prime over a closed point has height at least
that of its contraction. Nonemptiness supplies one such point. -/
theorem dim_ge_of_standardSmooth {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {r : ℕ} {f : R →+* S} (h : f.IsStandardSmoothOfRelativeDimension r)
    (hR : IsField R) : (r : WithBot ℕ∞) ≤ ringKrullDim S := by
  let := hR.toField
  obtain ⟨g, _, hg⟩ := h.exists_etale_mvPolynomial
  let := g.toAlgebra
  let : Algebra.Etale (MvPolynomial (Fin r) R) S := hg.toAlgebra
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin r) R) S
  obtain ⟨P, hP⟩ := Ideal.exists_maximal S
  have : (P.under (MvPolynomial (Fin r) R)).IsMaximal :=
    maximal_under_finite_type P
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_isPrime (I := P))
  rw [← WithBot.coe_natCast, WithBot.coe_le_coe,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (P.under (MvPolynomial (Fin r) R)) P]
  exact le_trans (height_ge_variables r _) le_self_add

section Fibers

variable {X B : Scheme.{u}} (x : X ⟶ B) (r : ℕ) [hsmooth : SmoothOfRelativeDimension r x]
include hsmooth

theorem dim_ge_smooth_over_field [IsIntegral B] [Subsingleton B] [Nonempty X] :
    (r : WithBot ℕ∞) ≤ topologicalKrullDim X := by
  obtain ⟨z⟩ := ‹Nonempty X›
  obtain ⟨U, _, V, hV, hz, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := r) (f := x) z
  have hU : U = ⊤ := by
    apply top_unique
    intro b _
    rw [Subsingleton.elim b (x z)]
    exact e hz
  subst U
  have : Nonempty ↥V := ⟨⟨z, hz⟩⟩
  have hd := dim_ge_of_standardSmooth hs (isField_of_isIntegral_of_subsingleton B)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at hd
  change (r : WithBot ℕ∞) ≤ topologicalKrullDim (Spec Γ(X, V)) at hd
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hV.isoSpec.hom.homeomorph.isHomeomorph] at hd
  exact hd.trans (topologicalKrullDim_subspace_le X V)

theorem dim_eq_smooth_over_field [IsIntegral B] [Subsingleton B] [Nonempty X] :
    topologicalKrullDim X = r :=
  le_antisymm (dim_le_smooth_over_field x r) (dim_ge_smooth_over_field x r)

theorem dim_eq_smoothFiber [GeometricallyIrreducible x] (t : B) :
    topologicalKrullDim {z : X // x z = t} = r := by
  rw [← dim_schemeFiber_eq x t]
  let := smooth_fiberOverField x r t
  let : Subsingleton (Spec (B.residueField t)) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (B.residueField t)).injective
      (Subsingleton.elim (α := PrimeSpectrum (B.residueField t)) _ _)⟩
  exact dim_eq_smooth_over_field (x.fiberToSpecResidueField t) r

end Fibers

private theorem inducing_nested_subtype {Y : Type u} [TopologicalSpace Y] (s : Set Y)
    (t : Set s) : IsInducing (fun z : t => z.val.val) :=
  IsInducing.subtypeVal.comp IsInducing.subtypeVal

/-- A preimmersion of total spaces restricts to an inducing map into the chosen
fiber locus. The map on the bases needs only to land in the parameter set. -/
theorem piece_fiber_rank {k : Type u} [Field k] {P : Problem k} {r d : ℕ}
    (hrank : P.rankBelow r d) {X B : Scheme.{u}} [Nonempty B]
    (x : X ⟶ B) (j : X ⟶ P.X) [IsPreimmersion j] (b : B ⟶ P.B)
    (hcomm : j ≫ P.x = x ≫ b) (hsrc : Set.range j ⊆ P.locus)
    (hbase : Set.range b ⊆ P.parameters) (e : ℕ)
    [SmoothOfRelativeDimension e x] [GeometricallyIrreducible x] : e < r := by
  obtain ⟨t⟩ := ‹Nonempty B›
  let f : {z : X // x z = t} →
      {y : {w : P.X // P.x w = b t} // y.val ∈ P.locus} :=
    fun z => ⟨⟨j z, (congrArg (fun q : X ⟶ P.B => q z) hcomm).trans
      (congrArg b z.property)⟩, hsrc ⟨z, rfl⟩⟩
  have hf : IsInducing f := by
    have hv := inducing_nested_subtype {w : P.X | P.x w = b t} {y | y.val ∈ P.locus}
    refine (hv.of_comp_iff (f := f)).mp ?_
    have hu : IsInducing (fun z : ↥{w : X | x w = t} => z.val) :=
      IsInducing.subtypeVal
    exact j.isEmbedding.isInducing.comp hu
  have h := hf.topologicalKrullDim_le.trans_lt (hrank.1 (b t) (hbase ⟨t, rfl⟩))
  rw [dim_eq_smoothFiber x e t, Nat.cast_lt] at h
  exact h

end Q473.CountBridge
