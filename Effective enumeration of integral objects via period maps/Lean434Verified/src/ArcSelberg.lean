import PathLocalSystem
import Q478.CoverLinear

/-! A single refinement of a prescribed finite quotient excludes *all* nonidentity
finite order elements in the transport group. No integral lattice or bound on
the orders of the meridians is needed. -/

open Q478.Cover
namespace Positive.PathGeneration

variable {G K n : Type} [Group G] [Field K] [Fintype n] [DecidableEq n]

/-- A finite order element reducing to the identity is trivial when the order
is nonzero in the residue field. Cancel the geometric sum by its adjugate. -/
theorem trivial_of_reduction {A : Type} [CommRing A] [IsDomain A]
    (f : A →+* K) (U : (Matrix n n A)ˣ) (hu : reduceGL f U = 1)
    {d : ℕ} (hd : (d : K) ≠ 0) (he : U ^ d = 1) : U = 1 := by
  have hm : f.mapMatrix U.val = 1 := congrArg Units.val hu
  have hp : U.val ^ d = 1 := by simpa using congrArg Units.val he
  let S := ∑ i ∈ Finset.range d, U.val ^ i
  have hs : f.mapMatrix S = (d : K) • (1 : Matrix n n K) := by
    simp only [S, map_sum, map_pow, hm, one_pow, Finset.sum_const, Finset.card_range,
      Nat.cast_smul_eq_nsmul]
  have hdet : S.det ≠ 0 := by
    intro h
    have h' := congrArg f h
    rw [RingHom.map_det, hs, Matrix.det_smul, Matrix.det_one, mul_one, map_zero] at h'
    exact pow_ne_zero _ hd h'
  have hz : S * (U.val - 1) = 0 := by simp only [S, geom_sum_mul, hp, sub_self]
  have heq := congrArg (fun B => S.adjugate * B) hz
  rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul, mul_zero] at heq
  exact Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp heq).resolve_left hdet))

/-- The property of the kernel used for geometric circles. -/
def TorsionFreeKernel (q : FiniteImage G) : Prop :=
  ∀ g : G, q.map g = 1 → IsOfFinOrder g → g = 1

variable [CharZero K] [Group.FG G]

/-- There is a finite quotient in which only one residue characteristic
can occur as a prime order in the kernel. We may avoid any given prime. -/
private theorem one_residue (M : G →* (Matrix n n K)ˣ) (hi : Function.Injective M)
    (d : ℕ) (hd : d ≠ 0) :
    ∃ (q : FiniteImage G) (p : ℕ), p.Prime ∧ p ≠ d ∧
      ∀ g : G, q.map g = 1 → (orderOf g).Prime → orderOf g = p := by
  obtain ⟨S,eS,hS⟩ := (Subgroup.fg_iff M.range).mp
    ((Group.fg_iff_subgroup_fg M.range).mp inferInstance)
  obtain ⟨A,hA,inv,entries⟩ := finite_coefficient_ring S hS {(d : K)⁻¹} (Set.finite_singleton _)
  have ent (g : G) := entries (M g) (eS.symm ▸ (show M g ∈ M.range from ⟨g,rfl⟩))
  let L := liftRepresentation M A ent
  let : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨F,fld,fin,⟨f⟩⟩ := exists_finite_residue A
  let : Finite (Matrix n n F)ˣ := finiteGL
  let q := (reduceGL f).comp L
  have hdF : (d : F) ≠ 0 := by
    let a : A := ⟨(d : K)⁻¹, inv (Set.mem_singleton _)⟩
    have hdA : (d : A) * a = 1 := by
      apply Subtype.ext
      change A.val ((d : A) * a) = A.val 1
      rw [map_mul,map_natCast,map_one]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hd)
    have eq := congrArg f hdA
    rw [map_mul,map_natCast,map_one] at eq
    exact left_ne_zero_of_mul_eq_one eq
  refine ⟨ofHom q, ringChar F, CharP.char_is_prime F _, ?_, ?_⟩
  · intro h
    exact hdF ((CharP.cast_eq_zero_iff F (ringChar F) d).mpr (dvd_of_eq h))
  intro g hg hp
  have hr : reduceGL f (L g) = 1 := congrArg (fun z : q.range => z.val) hg
  by_contra h
  have hcast : (orderOf g : F) ≠ 0 := fun h0 => h (CharP.ringChar_of_prime_eq_zero hp h0).symm
  have hl : L g = 1 := trivial_of_reduction f (L g) hr hcast (by
    rw [← map_pow, pow_orderOf_eq_one, map_one])
  have he : g = 1 := by
    apply hi
    apply Units.ext
    ext i j
    rw [← liftRepresentation_entry M A ent, ← liftRepresentation_entry M A ent 1]
    change ((L g).val i j : K) = ((L 1).val i j : K)
    rw [hl,map_one]
  exact hp.ne_one (orderOf_eq_one_iff.mpr he)

/-- Selberg refinement, with the original finite quotient retained as a factor. -/
theorem torsionFree_refinement (M : G →* (Matrix n n K)ˣ) (hi : Function.Injective M)
    (q₀ : FiniteImage G) : ∃ q : FiniteImage G, q.map.ker ≤ q₀.map.ker ∧ TorsionFreeKernel q := by
  obtain ⟨q₁,p,hp,_,h₁⟩ := one_residue M hi 1 one_ne_zero
  obtain ⟨q₂,r,_,hne,h₂⟩ := one_residue M hi p hp.ne_zero
  let f := q₀.map.prod (q₁.map.prod q₂.map)
  have project (g : G) (hg : (ofHom f).map g = 1) : f g = 1 :=
    congrArg (fun z : f.range => z.val) hg
  refine ⟨ofHom f, fun g hg => congrArg Prod.fst (project g hg), ?_⟩
  intro g hg hfin
  by_contra h
  obtain ⟨l,hl,hdvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp h)
  let u := g ^ (orderOf g / l)
  have hu : (orderOf u).Prime := (orderOf_pow_orderOf_div hfin.orderOf_pos.ne' hdvd).symm ▸ hl
  have eq : f u = 1 := by rw [show u = g ^ (orderOf g / l) from rfl, map_pow, project g hg, one_pow]
  exact hne ((h₂ u (congrArg (fun t => t.2.2) eq) hu).symm.trans
    (h₁ u (congrArg (fun t => t.2.1) eq) hu))

#print axioms torsionFree_refinement
end Positive.PathGeneration
