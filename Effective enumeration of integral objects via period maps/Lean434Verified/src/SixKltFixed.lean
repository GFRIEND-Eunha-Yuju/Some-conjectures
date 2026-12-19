import SixKltPrime

/-!
# §6.1. Fixed branches dominated by a regular quotient chart

The branch stalk itself may be singular. The chart below has **no** chosen lift of
its deck transformation. We produce one using orbit polynomials and simultaneous
separation. Its order can jump from `p` to a higher power of `p`, even for cyclic
quotients. Slicing an action of prime-power period deals with this jump.
-/

noncomputable section
open Set AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.TheoremSix.KltFixed
open KltGerm KltPrime
open private fourier eigen prime_parameter eventually_avoids stalk_square sp_inj
  basic_avoid basic_near on_stalk from SixKltPrime

section Weights
variable {R : Type} [CommRing R] [IsLocalRing R] {m : ℕ}

/-- For composite period the nontrivial Fourier characters need not be primitive. -/
private theorem weight (s : ℂ →+* R) (σ : R →+* R) (hs : ∀ z, σ (s z) = s z)
    (per : ∀ x, σ^[m] x = x) (pos : 0 < m)
    (hm : ∀ x ∈ maximalIdeal R, σ x ∈ maximalIdeal R)
    (J : Ideal R) {x : R} (hx : x ∈ maximalIdeal R) (hx' : x ∉ J) :
    ∃ (u : R) (a : ℂ), u ∈ maximalIdeal R ∧ u ∉ J ∧ a ^ m = 1 ∧ s a * σ u = u := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑m)
  have hz : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m pos.ne'
  have cancel (k : ℕ) (hk : k < m) (h : k ≠ 0) : ∑ j ∈ Finset.range m, (ζ ^ k) ^ j = 0 := by
    apply (mul_eq_zero.mp (show (∑ j ∈ Finset.range m, (ζ ^ k) ^ j) * (ζ ^ k - 1) = 0 by
      rw [geom_sum_mul,← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow,sub_self])).resolve_right
    exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt h hk)
  have total : ∑ j ∈ Finset.range m, fourier s σ m (ζ ^ j) x = s (m : ℂ) * x := by
    change ∑ j ∈ Finset.range m, (∑ k ∈ Finset.range m, s ((ζ ^ j) ^ k) * σ^[k] x) = _
    rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr pos)]
    · simp
    intro k hk hk0
    have E (j : ℕ) : (ζ ^ j) ^ k = (ζ ^ k) ^ j := by rw [← pow_mul,← pow_mul,mul_comm]
    simp_rw [E]
    rw [← Finset.sum_mul,← map_sum,cancel k (Finset.mem_range.mp hk) hk0,map_zero,zero_mul]
  have it (k : ℕ) : σ^[k] x ∈ maximalIdeal R := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hm _ ih
  by_contra fail
  have every (j : ℕ) : fourier s σ m (ζ ^ j) x ∈ J := by
    by_contra bad
    have hj : (ζ ^ j) ^ m = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    exact fail ⟨_,_,Ideal.sum_mem _ (fun k _ ↦ Ideal.mul_mem_left _ _ (it k)),bad,hj,
      eigen s σ hs per hj x⟩
  have mem : s (m : ℂ) * x ∈ J := total ▸ Ideal.sum_mem J fun j _ ↦ every j
  have unit := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr pos.ne' : (m : ℂ) ≠ 0)).map s
  apply hx'
  simpa only [← mul_assoc,unit.val_inv_mul,one_mul] using J.mul_mem_left (↑(unit.unit⁻¹) : R) mem

private theorem comparable {p k : ℕ} (hp : p.Prime) {a b : ℂ} (ha : a ^ (p ^ k) = 1)
    (hb : b ^ (p ^ k) = 1) : (∃ j : ℕ, b ^ j = a) ∨ ∃ j : ℕ, a ^ j = b := by
  have aux {x y : ℂ} (h : orderOf x ∣ orderOf y) (hy : y ^ (p ^ k) = 1) :
      ∃ j : ℕ, y ^ j = x := by
    have : NeZero (orderOf y) := ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne_zero)
      (orderOf_dvd_of_pow_eq_one hy)⟩
    have hx : x ^ orderOf y = 1 := by
      obtain ⟨n,hn⟩ := h
      rw [hn,pow_mul,pow_orderOf_eq_one,one_pow]
    obtain ⟨j,_,hj⟩ := (IsPrimitiveRoot.orderOf y).eq_pow_of_pow_eq_one hx
    exact ⟨j,hj⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one ha)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hb)
  rcases le_total i j with h|h
  · exact Or.inl (aux (by rw [hi,hj]; exact Nat.pow_dvd_pow _ h) hb)
  · exact Or.inr (aux (by rw [hi,hj]; exact Nat.pow_dvd_pow _ h) ha)

end Weights

section Slices
variable {R : Type} [CommRing R] [IsRegularLocalRing R] {p k m : ℕ}

/-- Fix the exponent and vary the scalar instead. The weight is unchanged over this pencil. -/
private theorem pencil (s : ℂ →+* R) (σ : R →+* R) (hs : ∀ z, σ (s z) = s z)
    (pos : 0 < m) {f u v : R} (hf : f ≠ 0) (hu : u ∈ maximalIdeal R)
    (hu' : u ∉ maximalIdeal R ^ 2) (hv : v ∈ maximalIdeal R) (nd : ¬ u ∣ v)
    {a b : ℂ} (hb : b ^ m = 1) (eu : s a * σ u = u) (ev : s b * σ v = v)
    {j : ℕ} (hj : b ^ j = a) :
    ∃ w : R, w ∈ maximalIdeal R ∧ w ∉ maximalIdeal R ^ 2 ∧ ¬ w ∣ f ∧ w ∣ σ w := by
  have := IsRegularLocalRing.isDomain R
  let d := j + m * 2
  have hd : 2 ≤ d := by unfold d; omega
  have hd0 : d ≠ 0 := by omega
  have ba : b ^ d = a := by unfold d; rw [pow_add,pow_mul,hb,one_pow,mul_one,hj]
  let q (l : ℕ) := u + s (l : ℂ) * v ^ d
  have mem (l : ℕ) : s (l : ℂ) * v ^ d ∈ maximalIdeal R ^ 2 :=
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right hd (Ideal.pow_mem_pow hv _))
  have qm (l : ℕ) : q l ∈ maximalIdeal R :=
    Ideal.add_mem _ hu (Ideal.pow_le_self (by decide : 2 ≠ 0) (mem l))
  have qn (l : ℕ) : q l ∉ maximalIdeal R ^ 2 := fun h ↦
    hu' (by simpa [q] using Ideal.sub_mem _ h (mem l))
  have qp (l : ℕ) := prime_parameter (qm l) (qn l)
  have sep (l r : ℕ) (hl : l < r) (h : q l ∣ q r) : False := by
    have sub : q l ∣ s ((l : ℂ) - r) * v ^ d := by
      rw [map_sub,sub_mul]; simpa [q] using dvd_sub (dvd_refl (q l)) h
    have unit := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
      (show (l : ℂ) ≠ r from Nat.cast_injective.ne hl.ne))).map s
    have dv := (qp l).dvd_of_dvd_pow (((qp l).dvd_or_dvd sub).resolve_left
      (fun h' ↦ (qp l).not_isUnit (isUnit_of_dvd_unit h' unit)))
    have du : q l ∣ u := by
      simpa [q] using dvd_sub (dvd_refl (q l)) (dvd_mul_of_dvd_right (dvd_pow dv hd0) (s (l : ℂ)))
    exact nd (((qp l).irreducible.associated_of_dvd (prime_parameter hu hu').irreducible du).symm.dvd.trans dv)
  obtain ⟨l,h⟩ := eventually_avoids q qp sep f hf
  refine ⟨q l,qm l,qn l,h l le_rfl,?_⟩
  have eig : s a * σ (q l) = q l := by
    unfold q
    rw [map_add,mul_add,eu,map_mul,hs,map_pow,mul_left_comm,← ba,map_pow,← mul_pow,ev]
  have bn : b ≠ 0 := by intro e; rw [e,zero_pow pos.ne'] at hb; exact zero_ne_one hb
  have unit := (isUnit_iff_ne_zero.mpr (show a ≠ 0 by rw [← hj]; exact pow_ne_zero _ bn)).map s
  exact ⟨↑(unit.unit⁻¹),by rw [mul_comm,← eig,← mul_assoc,unit.val_inv_mul,one_mul,eig]⟩

private theorem cut (s : ℂ →+* R) (σ : R →+* R) (hs : ∀ z, σ (s z) = s z)
    (per : ∀ y, σ^[p ^ k] y = y) (hp : p.Prime)
    (hm : ∀ y ∈ maximalIdeal R, σ y ∈ maximalIdeal R) (hd : 1 < embeddingDim R)
    {f : R} (hf : f ≠ 0) :
    ∃ w : R, w ∈ maximalIdeal R ∧ w ∉ maximalIdeal R ^ 2 ∧ ¬ w ∣ f ∧ w ∣ σ w := by
  have := IsRegularLocalRing.isDomain R
  have pos : 0 < p ^ k := pow_pos hp.pos _
  have nf : ¬ IsField R := fun h ↦ by have := (embeddingDim_eq_zero_iff R).mpr h; omega
  obtain ⟨x,hx,hx',_⟩ := IsRegularLocalRing.exists_parameter R nf
  obtain ⟨u,a,hu,hu',ha,eu⟩ := weight s σ hs per pos hm _ hx hx'
  let I := Ideal.span ({u} : Set R)
  let Q := R ⧸ I
  let q : R →+* Q := Ideal.Quotient.mk I
  have : IsRegularLocalRing Q := IsRegularLocalRing.quotient_singleton hu hu'
  have dim : embeddingDim R = 1 + embeddingDim Q := embeddingDim_quotient_singleton u hu hu'
  have nq : ¬ IsField Q := fun h ↦ by have := (embeddingDim_eq_zero_iff Q).mpr h; omega
  obtain ⟨y,hy,hy',_⟩ := IsRegularLocalRing.exists_parameter Q nq
  obtain ⟨z,rfl⟩ := (show Function.Surjective q from Ideal.Quotient.mk_surjective) y
  have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have mz : z ∈ maximalIdeal R := by rw [← maximalIdeal_comap q]; exact hy
  let J := Ideal.comap q (maximalIdeal Q ^ 2)
  obtain ⟨v,b,hv,hv',hb,ev⟩ := weight s σ hs per pos hm J mz hy'
  have m2 : maximalIdeal R ^ 2 ≤ J := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap q).symm.le) 2
  have v2 : v ∉ maximalIdeal R ^ 2 := fun h ↦ hv' (m2 h)
  have vu : ¬ u ∣ v := by
    intro h
    have zero : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    exact hv' (show q v ∈ maximalIdeal Q ^ 2 by rw [zero]; exact Ideal.zero_mem _)
  rcases comparable hp ha hb with ⟨_,h⟩|⟨_,h⟩
  · exact pencil s σ hs pos hf hu hu' hv vu hb eu ev h
  · have uv : ¬ v ∣ u := fun h ↦ vu (((prime_parameter hv v2).irreducible.associated_of_dvd
      (prime_parameter hu hu').irreducible h).symm.dvd)
    exact pencil s σ hs pos hf hv v2 hu uv ha ev eu h

/-- Prime-power variant for a lift of a deck transformation. The period is an
upper bound in the divisibility sense, not an assumption of faithful action. -/
theorem slice_prime_power (s : ℂ →+* R) (e : R →+* ℂ) (σ : R →+* R)
    (he : ∀ z, e (s z) = z) (hs : ∀ z, σ (s z) = s z) (fix : ∀ y, e (σ y) = e y)
    (per : ∀ y, σ^[p ^ k] y = y) (hp : p.Prime) {f : R} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : R →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      Function.Surjective q ∧ q f ≠ 0 ∧ a.comp q = e ∧ τ.comp q = q.comp σ ∧
      a.comp τ = a ∧ ∀ y, τ^[p ^ k] y = y := by
  let d := embeddingDim R
  have bound : embeddingDim R ≤ d := le_rfl
  clear_value d
  revert bound
  induction d using Nat.strong_induction_on generalizing R with
  | h d ih =>
    intro bound
    by_cases hd : embeddingDim R ≤ 1
    · have := IsRegularLocalRing.isDomain R
      have hv : ValuationRing R :=
        ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 6 2).mp hd
      exact ⟨R,_,inferInstance,hv,RingHom.id R,e,σ,inferInstance,Function.surjective_id,hf,rfl,rfl,
        RingHom.ext fix,per⟩
    have ker := ker_eq_maximalIdeal e (fun z ↦ ⟨s z,he z⟩)
    have hm (y : R) (hy : y ∈ maximalIdeal R) : σ y ∈ maximalIdeal R := by
      rw [← ker,RingHom.mem_ker] at hy ⊢; exact (fix y).trans hy
    obtain ⟨w,hw,hw',nd,dv⟩ := cut s σ hs per hp hm (lt_of_not_ge hd) hf
    let I := Ideal.span ({w} : Set R)
    let B := R ⧸ I
    let r : R →+* B := Ideal.Quotient.mk I
    have sur : Function.Surjective r := Ideal.Quotient.mk_surjective
    have : IsRegularLocalRing B := IsRegularLocalRing.quotient_singleton hw hw'
    have dim : embeddingDim R = 1 + embeddingDim B := embeddingDim_quotient_singleton w hw hw'
    have ep : I ≤ RingHom.ker e := (Ideal.span_singleton_le_iff_mem _).mpr (ker.symm ▸ hw)
    have sp : I ≤ RingHom.ker (r.comp σ) := (Ideal.span_singleton_le_iff_mem _).mpr
      (show r (σ w) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dv))
    let b : B →+* ℂ := Ideal.Quotient.lift I e (fun y hy ↦ ep hy)
    let ρ : B →+* B := Ideal.Quotient.lift I (r.comp σ) (fun y hy ↦ sp hy)
    have inter : Function.Semiconj r σ ρ := fun y ↦ rfl
    have fixed (y : B) : b (ρ y) = b y := by obtain ⟨x,rfl⟩ := sur y; exact fix x
    have periodic (y : B) : ρ^[p ^ k] y = y := by
      obtain ⟨x,rfl⟩ := sur y
      rw [← (inter.iterate_right _) x,per]
    have scalar (z : ℂ) : ρ ((r.comp s) z) = (r.comp s) z := congrArg r (hs z)
    have nf : r f ≠ 0 := fun h ↦ nd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
    obtain ⟨A,_,da,va,q,a,τ,noeth,sq,nq,aq,tq,at',pt⟩ := ih (embeddingDim B) (by omega)
      (r.comp s) b ρ he scalar fixed periodic nf le_rfl
    exact ⟨A,_,da,va,q.comp r,a,τ,noeth,sq.comp sur,nq,congrArg (·.comp r) aq,
      congrArg (·.comp r) tq,at',pt⟩

end Slices

section Orbits
open Polynomial MulSemiringAction
variable {B R S G : Type} [CommRing B] [CommRing R] [CommRing S]
    [Group G] [Finite G] [MulSemiringAction G S]

/-- An orbit polynomial descends even if the image of the base strictly contains
all the invariants. This is useful for intermediate quotients. -/
private theorem orbit_polynomial (G : Type) [Group G] [Fintype G] [MulSemiringAction G S]
    (c : B →+* S) (inv : ∀ y : S, (∀ g : G, g • y = y) → ∃ b, c b = y) (y : S) :
    ∃ P : B[X], P.map c = charpoly G y ∧ P.Monic := by
  have lifts : charpoly G y ∈ Polynomial.lifts c := (lifts_iff_coeff_lifts _).mpr
    fun n ↦ inv _ (smul_coeff_charpoly y n)
  obtain ⟨P,hP,_,mon⟩ := lifts_and_natDegree_eq_and_monic lifts (monic_charpoly G y)
  exact ⟨P,hP,mon⟩

theorem integral_of_invariants (G : Type) [Group G] [Finite G] [MulSemiringAction G S]
    (c : B →+* S) (inv : ∀ y : S, (∀ g : G, g • y = y) → ∃ b, c b = y) : c.IsIntegral := by
  cases nonempty_fintype G
  intro y
  obtain ⟨P,hP,mon⟩ := orbit_polynomial G c inv y
  exact ⟨P,mon,by rw [← Polynomial.eval_map,hP,eval_charpoly]⟩

/-- Simultaneous, not elementwise, choice of a member of a finite family of maps.
Test the pencil `x + n*y` at two distinct integers with the same witness. -/
private theorem simultaneous [IsDomain S] (s : ℂ →+* S) {ι : Type} [Finite ι]
    (f : R →+* S) (h : ι → R →+* S) (cover : ∀ x, ∃ i, f x = h i x) : ∃ i, f = h i := by
  classical
  by_contra! bad
  have avoid (t : Finset ι) : ∃ x, ∀ i ∈ t, f x ≠ h i x := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨x,hx⟩ := ih
      obtain ⟨y,hy⟩ : ∃ y, f y ≠ h i y := by
        by_contra! he; exact bad i (RingHom.ext he)
      by_contra! all
      have get (n : ℕ) : ∃ j : ↥(insert i t : Finset ι),
          f (x + (n : R) * y) = h j.val (x + (n : R) * y) := by
        obtain ⟨j,hj,e⟩ := all (x + (n : R) * y)
        exact ⟨⟨j,hj⟩,e⟩
      choose u hu using get
      obtain ⟨m,n,diff,mn⟩ := Finite.exists_ne_map_eq_of_infinite u
      have em := hu m
      have en := hu n
      rw [mn] at em
      simp only [map_add,map_mul,map_natCast] at em en
      have ne : (m : S) ≠ n := by
        intro eq
        exact diff (Nat.cast_injective (R := ℂ) (s.injective (by simpa using eq)))
      have ey : f y = h (u n).val y := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
        rw [sub_mul,sub_mul]
        simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) em en
      rcases Finset.mem_insert.mp (u n).property with eq | ht
      · exact hy (eq ▸ ey)
      · rw [ey] at en; exact hx _ ht (add_right_cancel en)
  let := Fintype.ofFinite ι
  obtain ⟨x,hx⟩ := avoid Finset.univ
  obtain ⟨i,hi⟩ := cover x
  exact hx i (Finset.mem_univ _) hi

/-- Lift *any* base-preserving endomorphism of the intermediate domain. The
invariant-ring condition does not involve the endomorphism, nor a lift of it. -/
theorem lift_quotient [IsDomain S] (s : ℂ →+* S) (b : B →+* R) (j : R →+* S)
    (inj : Function.Injective j) (inv : ∀ y : S, (∀ g : G, g • y = y) → ∃ x, j (b x) = y)
    (σ : R →+* R) (base : σ.comp b = b) : ∃ g : G, ∀ x, g • j x = j (σ x) := by
  classical
  let := Fintype.ofFinite G
  have one (x : R) : ∃ g : G, j (σ x) = g • j x := by
    obtain ⟨P,hP,_⟩ := orbit_polynomial G (j.comp b) inv (j x)
    have zero : (P.map b).eval x = 0 := by
      apply inj
      rw [← eval₂_at_apply,← Polynomial.eval_map,map_map,hP,eval_charpoly,map_zero]
    have second : (P.map b).eval (σ x) = 0 := by
      have t := congrArg σ zero
      rwa [← eval₂_at_apply,← Polynomial.eval_map,map_map,base,map_zero] at t
    have root := congrArg j second
    rw [← eval₂_at_apply,← Polynomial.eval_map,map_map,hP,map_zero,charpoly_eq,eval_prod] at root
    simpa only [eval_sub,eval_C,eval_X,Finset.prod_eq_zero_iff,Finset.mem_univ,true_and,
      sub_eq_zero] using root
  obtain ⟨g,hg⟩ := simultaneous s (j.comp σ) (fun g : G ↦ (toRingHom G S g).comp j) one
  exact ⟨g,fun y ↦ (RingHom.congr_fun hg y).symm⟩

/-- Pass to the primary part while retaining the *specified* generator downstairs. -/
theorem primary_lift [IsDomain S] (s : ℂ →+* S) (b : B →+* R) (j : R →+* S)
    (inj : Function.Injective j) (inv : ∀ y : S, (∀ g : G, g • y = y) → ∃ x, j (b x) = y)
    (σ : R →+* R) (base : σ.comp b = b) {p : ℕ} (hp : p.Prime) (per : ∀ x, σ^[p] x = x) :
    ∃ (g : G) (k : ℕ), g ^ (p ^ k) = 1 ∧ ∀ x, g • j x = j (σ x) := by
  obtain ⟨g,hg⟩ := lift_quotient s b j inj inv σ base
  obtain ⟨k,m,hm,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne' p hp.ne_one
  let l := m ^ p.totient
  have ml : m ∣ l := dvd_pow_self _ (Nat.totient_pos.mpr hp.pos).ne'
  have mod : l % p = 1 % p := Nat.ModEq.pow_totient (hp.coprime_iff_not_dvd.mpr hm).symm
  refine ⟨g ^ l,k,?_,?_⟩
  · rw [← pow_mul,mul_comm]
    obtain ⟨t,ht⟩ := ml
    rw [ht,← mul_assoc,← eq,pow_mul,pow_card_eq_one',one_pow]
  intro x
  have sem : Function.Semiconj j σ (fun y ↦ g • y) := fun y ↦ (hg y).symm
  have it := (sem.iterate_right l) x
  have point : Function.IsPeriodicPt σ p x := per x
  rw [smul_iterate,← point.iterate_mod_apply l,mod,point.iterate_mod_apply] at it
  exact it.symm

end Orbits

section Evaluation
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- A local map with a specified complex section has only one complex reduction. -/
private theorem unique_reduction (s : ℂ →+* R) (e a : R →+* ℂ) (he : ∀ z, e (s z) = z)
    (ha : ∀ z, a (s z) = z) : a = e := by
  have eq : RingHom.ker e = RingHom.ker a := (ker_eq_maximalIdeal e (fun z ↦ ⟨_,he z⟩)).trans
    (ker_eq_maximalIdeal a (fun z ↦ ⟨_,ha z⟩)).symm
  apply RingHom.ext
  intro x
  have h : x - s (e x) ∈ RingHom.ker e := by rw [RingHom.mem_ker,map_sub,he,sub_self]
  rwa [eq,RingHom.mem_ker,map_sub,ha,sub_eq_zero] at h

/-- No choice of a residue point on the quotient chart is required. -/
theorem extend_reduction (s : ℂ →+* R) (e : R →+* ℂ) (he : ∀ z, e (s z) = z)
    (j : R →+* S) (inj : Function.Injective j) (integral : j.IsIntegral) :
    ∃ a : S →+* ℂ, a.comp j = e := by
  have : IsLocalHom j := integral.isLocalHom inj
  let c := (residue S).comp (j.comp s)
  have eq : c.comp e = (residue S).comp j := by
    apply RingHom.ext
    intro x
    have h : x - s (e x) ∈ RingHom.ker e := by rw [RingHom.mem_ker,map_sub,he,sub_self]
    rw [ker_eq_maximalIdeal e (fun z ↦ ⟨_,he z⟩),← maximalIdeal_comap j,
      Ideal.mem_comap,← residue_eq_zero_iff,map_sub,map_sub,sub_eq_zero] at h
    exact h.symm
  have int : c.IsIntegral := by
    apply RingHom.IsIntegral.tower_top e c
    rw [eq]
    exact RingHom.IsIntegral.trans _ _ integral
      (RingHom.isIntegral_of_surjective _ residue_surjective)
  let f := RingEquiv.ofBijective c (IsAlgClosed.ringHom_bijective_of_isIntegral c int)
  refine ⟨f.symm.toRingHom.comp (residue S),?_⟩
  apply RingHom.ext
  intro x
  change f.symm ((residue S).comp j x) = e x
  rw [← eq]; exact f.symm_apply_apply _

end Evaluation

/-- A regular local domain above the branch. The invariant subring need only lie
in the image of the base. Neither a lifted action of the obstruction group nor
any condition on its order relative to the chart degree is part of the data. -/
def QuotientChart {B R : Type} [CommRing B] [CommRing R] (b : B →+* R) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsRegularLocalRing S)
    (G : Type) (_ : Group G) (_ : Finite G) (_ : MulSemiringAction G S)
    (j : R →+* S), Function.Injective j ∧
    ∀ y : S, (∀ g : G, g • y = y) → ∃ x, j (b x) = y

/-- Slice the intermediate ring, not necessarily regular. Its map to the
valuation domain need not be onto; only the regular chart is cut by parameters. -/
theorem slice_quotient {B R : Type} [CommRing B] [CommRing R] [IsLocalRing R]
    (b : B →+* R) (chart : QuotientChart b) (s : ℂ →+* R) (e : R →+* ℂ) (σ : R →+* R)
    (he : ∀ z, e (s z) = z) (hs : ∀ z, σ (s z) = s z) (base : σ.comp b = b)
    {p : ℕ} (hp : p.Prime) (per : ∀ y, σ^[p] y = y) {f : R} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : R →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      q f ≠ 0 ∧ a.comp q = e ∧ τ.comp q = q.comp σ ∧ a.comp τ = a := by
  obtain ⟨S,_,reg,G,_,_,_,j,inj,inv⟩ := chart
  have := IsRegularLocalRing.isDomain S
  obtain ⟨g,k,pow,act⟩ := primary_lift (j.comp s) b j inj inv σ base hp per
  let δ := MulSemiringAction.toRingHom G S g
  have fj : δ.comp j = j.comp σ := RingHom.ext act
  have sc (z : ℂ) : δ ((j.comp s) z) = (j.comp s) z := (act _).trans (congrArg j (hs z))
  have periodic (y : S) : δ^[p ^ k] y = y := by
    change (fun x ↦ g • x)^[p ^ k] y = _
    rw [smul_iterate,pow]; exact one_smul G y
  have integral := RingHom.IsIntegral.tower_top b j (integral_of_invariants G (j.comp b) inv)
  obtain ⟨w,ew⟩ := extend_reduction s e he j inj integral
  have we (z : ℂ) : w ((j.comp s) z) = z := (RingHom.congr_fun ew _).trans (he z)
  have fixed : w.comp δ = w := unique_reduction (j.comp s) w _ we
    (fun z ↦ by rw [RingHom.comp_apply,sc,we])
  have jf : j f ≠ 0 := fun h ↦ hf (inj (h.trans (map_zero _).symm))
  obtain ⟨A,_,da,va,q,a,τ,noeth,_,nf,aq,tq,at',_⟩ :=
    slice_prime_power (j.comp s) w δ we sc (RingHom.congr_fun fixed) periodic hp jf
  refine ⟨A,_,da,va,q.comp j,a,τ,noeth,nf,?_,?_,at'⟩
  · rw [← RingHom.comp_assoc,aq,ew]
  · rw [← RingHom.comp_assoc,tq,RingHom.comp_assoc,fj,RingHom.comp_assoc]

section Geometry
variable {X N I : Scheme.{0}}

/-- Fixed points on singular intermediate covers admit invariant traits if they
are dominated by a regular local quotient of the base and meet the original open. -/
theorem invariantTrait_of_quotient {i : I ⟶ X} [IsOpenImmersion i] (π : X ⟶ Sp ℂ)
    (r : N ⟶ X) (D : End N) (t : N.pt ℂ) (ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ))
    (base : D ≫ r = r) (fix : D.pt t = t) {p : ℕ} (hp : p.Prime) (period : D ^ p = 1)
    (chart : QuotientChart (r.mapOs t.support))
    (meets : ∃ y : N, y ⤳ t.support ∧ r y ∈ range i) : InvariantTrait i r D t := by
  obtain ⟨f,hf,hfo⟩ := basic_near r i t meets
  let R := N.Os t.support
  let b : Sp R ⟶ N := (N.ptOs t.support).hom
  let e : R →+* ℂ := t.evalOs
  let s : ℂ →+* R := Sp.pre (b ≫ r ≫ π)
  have eq := congrArg Scheme.pt.support fix
  let σ : R →+* R := Scheme.Hom.mapOs' D t.support t.support eq
  have comm : Sp.map σ ≫ b = b ≫ D := stalk_square D eq
  have eb : Sp.map e ≫ b = t.hom := congrArg Scheme.pt.hom (Scheme.pt.ptOs_map_evalOs t)
  have sb : Sp.map s = b ≫ r ≫ π := Sp.map_pre _
  have es : e.comp s = RingHom.id ℂ := by
    apply sp_inj
    rw [Sp.map_comp,sb,← Category.assoc,eb,ht,Sp.map_id]
  have ss : σ.comp s = s := by
    apply sp_inj
    rw [Sp.map_comp,sb,← Category.assoc,comm,Category.assoc,← Category.assoc D,base]
  have overBase : σ.comp (r.mapOs t.support) = r.mapOs t.support := by
    have sq : Sp.map (r.mapOs t.support) ≫ (X.ptOs (r t.support)).hom = b ≫ r :=
      (congrArg Scheme.pt.hom (Scheme.pt_ptOs r t.support)).symm
    apply sp_inj
    apply (cancel_mono (X.ptOs (r t.support)).hom).mp
    rw [Sp.map_comp,Category.assoc,sq,← Category.assoc,comm,Category.assoc,base]
  obtain ⟨A,_,da,va,q,a,τ,_,nf,aq,tq,at'⟩ := slice_quotient _ chart s e σ
    (RingHom.congr_fun es) (RingHom.congr_fun ss) overBase hp (on_stalk D b σ comm period) hf
  refine ⟨A,_,da,va,Sp.map q ≫ b,Sp.map a,Sp.map τ,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← Sp.map_comp,aq,eb]
  · rw [← Sp.map_comp,at']
  · rw [← Category.assoc,← Sp.map_comp,tq,Sp.map_comp,Category.assoc,comm,Category.assoc]
  · let y : X.pt (FractionRing A) :=
      ⟨Sp.map (algebraMap A (FractionRing A)) ≫ (Sp.map q ≫ b) ≫ r⟩
    have good : y.support ∈ range i := hfo (basic_avoid q nf)
    obtain ⟨j,hj⟩ := (Scheme.pt.mem_range_pt_iff i y).mpr good
    exact ⟨j.hom,congrArg Scheme.pt.hom hj⟩

end Geometry

section Resolution
open Topology Filter CategoryTheory.Limits KltTopology Positive.PathGeneration
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open private lift_normalization from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- For a connected finite étale cover of the actual resolution, density gives
access to the original open on the component through *any* such fixed point. -/
theorem invariantTrait_of_normalization (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (x : π.An s₀) (D : End (e ≫ p).normalization) (t : (e ≫ p).fromNormalization.An x.val)
    (base : D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization)
    (fix : D.pt t.val = t.val) {n : ℕ} (hn : n.Prime) (pow : D ^ n = 1)
    (chart : QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support)) :
    InvariantTrait i (e ≫ p).fromNormalization D t.val := by
  have := IsQuasiProjective.isSeparated P.π
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : AlgebraicGeometry.IsIntegral A := (g ≫ π).isIntegral_of_smooth
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  apply invariantTrait_of_quotient π r D t.val ht base fix hn pow chart
  obtain ⟨z,hz⟩ := lift_normalization g x.val t
  let a : (e ≫ P.π).An s₀ := ⟨z.val,by
    rw [← hp.over,← Category.assoc,Scheme.pt.pt_comp,z.property,x.property]⟩
  have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
  obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
    ((e.isOpenMap_an (s := s₀) (π' := P.π) rfl).image_mem_nhds (univ_mem (f := 𝓝 a)))
  refine ⟨u (genericPoint A),?_,?_⟩
  · rw [← hz]; exact (genericPoint_specializes z.val.support).map u.continuous
  rw [← Scheme.Hom.comp_apply,g.toNormalization_fromNormalization]
  exact (genericPoint_specializes y.val.support).mem_open
    ((IsOpenImmersion.isOpen_range i).preimage g.continuous) hy

/-- Every prime in the actual fibre monodromy forces a ramified singular point
*outside* the regular quotient class, on a connected finite étale cover. -/
theorem nonquotient_normalization_of_prime (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (n : ℕ) (hn : n.Prime) (div : n ∣ Nat.card (mon h
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (D : End (e ≫ p).normalization)
      (t : (e ≫ p).fromNormalization.An x.val),
      Etale e ∧ ConnectedSpace A ∧ D ^ n = 1 ∧
      D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization ∧ D.pt t.val = t.val ∧
      ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) ∧
      ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) ∧
      ¬ InvariantTrait i (e ≫ p).fromNormalization D t.val ∧
      ¬ QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,hf,D,t,he,con,pow,base,fix,ram,sing,no⟩ :=
    singular_normalization_of_prime hp hd h x a n hn div
  exact ⟨A,e,hf,D,t,he,con,pow,base,fix,ram,sing,no,fun chart ↦
    no (invariantTrait_of_normalization hp hd e x D t base fix hn pow chart)⟩

/-- A pointwise test, with no connectedness assumption on the resolution fibre.
Only singular ramified points of the normalization need a chart. -/
theorem mon_card_one_of_quotients (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (charts : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
              ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e], Etale e → ConnectedSpace A →
                ∀ t : (e ≫ p).fromNormalization.An x.val,
                ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
                ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) →
                QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support)) :
    Nat.card (mon h (⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range = 1 := by
  by_contra bad
  obtain ⟨n,hn,div⟩ := Nat.exists_prime_and_dvd bad
  obtain ⟨A,e,hf,_,t,he,con,_,_,_,ram,sing,_,fail⟩ :=
    nonquotient_normalization_of_prime hp hd h x a n hn div
  exact fail (charts A e he con t ram sing)

/-- The global germ interface, restricted to exceptional fibres and the
singular ramification locus, not a claim that arbitrary klt spaces have charts. -/
theorem componentFixed_of_quotients (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (charts : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
              ∀ x ∉ locus i π s₀, ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e],
                Etale e → ConnectedSpace A → ∀ t : (e ≫ p).fromNormalization.An x.val,
                ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
                ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) →
                QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support)) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,ha⟩ := (hc x).nonempty
  exact ⟨⟨a,ha⟩,mon_card_one_of_quotients hp hd h x ⟨a,ha⟩ (charts x hx)⟩

end Resolution

section Intermediate

/-- Canonical nonempty family of chart data: `Sᴳ ⊆ Sᴴ ⊆ S` for *any* subgroup.
In particular no regularity assumption on the intermediate fixed ring occurs. -/
theorem quotientChart_intermediate (S G : Type) [CommRing S] [IsRegularLocalRing S]
    [Group G] [Finite G] [MulSemiringAction G S] (H : Subgroup G) :
    QuotientChart (Subring.inclusion (S := FixedPoints.subring S G)
      (T := FixedPoints.subring S H) (fun _ hx g ↦ hx g.val)) := by
  exact ⟨S,_,inferInstance,G,_,inferInstance,inferInstance,(FixedPoints.subring S H).subtype,
    Subtype.val_injective,fun y hy ↦ ⟨⟨y,hy⟩,rfl⟩⟩

variable {B R L : Type} [CommRing B] [CommRing R] [Field L] [Algebra B L]

/-- Integrality alone lets the generic embedding land in the integral closure. -/
private theorem lift_integral (b : B →+* R) (f : R →+* L) (hf : Function.Injective f)
    (compat : f.comp b = algebraMap B L) (hb : b.IsIntegral) :
    ∃ j : R →+* integralClosure B L, Function.Injective j ∧
      j.comp b = algebraMap B (integralClosure B L) := by
  have into (x : R) : f x ∈ integralClosure B L := by
    have h := (hb x).map f
    rw [compat] at h
    exact h
  let j := f.codRestrict (integralClosure B L) into
  exact ⟨j,fun _ _ e ↦ hf (congrArg Subtype.val e),
    RingHom.ext fun x ↦ Subtype.ext (RingHom.congr_fun compat x)⟩

/-- A stalk of a finite morphism need not be integral over the base stalk.
If a dominating field extension has *local* integral closure, the intermediate
closure is local as well. Denominators used in the stalk are already units there. -/
theorem integral_of_local_closure [IsLocalRing B] [IsLocalRing R]
    [IsLocalRing (integralClosure B L)] (b : B →+* R) [IsLocalHom b]
    (f : R →+* L) (hf : Function.Injective f) (compat : f.comp b = algebraMap B L)
    (fractions : ∀ x : R, ∃ d : R, IsUnit d ∧ b.IsIntegralElem d ∧ b.IsIntegralElem (x*d)) :
    b.IsIntegral := by
  let := b.toAlgebra
  let C := integralClosure B R
  let S := integralClosure B L
  let v : C →+* R := (integralClosure B R).val.toRingHom
  let c := algebraMap B C
  have vc : v.comp c = b := rfl
  have int : c.IsIntegral := fun y ↦ integralClosure.isIntegral y
  obtain ⟨u,inj,eq⟩ := lift_integral c (f.comp v) (hf.comp Subtype.val_injective)
    (by rw [RingHom.comp_assoc,vc,compat]) int
  have ju : u.IsIntegral := RingHom.IsIntegral.tower_top c u (by
    rw [eq]; exact fun y ↦ integralClosure.isIntegral y)
  have : IsLocalHom u := ju.isLocalHom inj
  have : IsLocalRing C := by
    apply of_isUnit_or_isUnit_one_sub_self
    intro a
    rw [← isUnit_map_iff u,← isUnit_map_iff u (1-a),map_sub,map_one]
    exact isUnit_or_isUnit_one_sub_self _
  have m : (maximalIdeal R).comap v = maximalIdeal C := by
    apply eq_maximalIdeal
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap c int
    rw [Ideal.comap_comap,vc,maximalIdeal_comap]; infer_instance
  intro x
  obtain ⟨d,hd,id',ia⟩ := fractions x
  let D : C := ⟨d,id'⟩
  let a : C := ⟨x*d,ia⟩
  have unit : IsUnit D := by
    rw [← notMem_maximalIdeal,← m]; exact notMem_maximalIdeal.mpr hd
  have e : v (a * ↑(unit.unit⁻¹)) = x := by
    apply hd.mul_right_cancel
    change _ * v D = v a
    rw [← map_mul,mul_assoc,unit.val_inv_mul,mul_one]
  rw [← e]
  exact (a * ↑(unit.unit⁻¹) : C).property

/-- Fractions over *integral elements*, not a blanket integrality assumption on
`mapOs`. Take sections over the full inverse image of an affine neighbourhood. -/
theorem stalk_fractions {N X : Scheme.{0}} (r : N ⟶ X) [IsIntegralHom r] (z : N)
    (x : N.Os z) : ∃ d : N.Os z, IsUnit d ∧ (r.mapOs z).IsIntegralElem d ∧
      (r.mapOs z).IsIntegralElem (x*d) := by
  obtain ⟨U,hU,hu,_⟩ := exists_isAffineOpen_mem_and_subset (show r z ∈ (⊤ : X.Opens) from trivial)
  let V := r ⁻¹ᵁ U
  let w : V := ⟨z,hu⟩
  let g := N.germOs V z hu
  have integral (a : Γ(N,V)) : (r.mapOs z).IsIntegralElem (g a) := by
    have h := (IsIntegralHom.isIntegral_app r U hU a).map g
    have sq : g.comp (r.app U).hom = (r.mapOs z).comp (X.germOs U (r z) hu) :=
      RingHom.ext fun s ↦ (r.mapOs_germOs U z hu s).symm
    rw [sq] at h
    exact h.of_comp
  let := N.presheaf.algebra_section_stalk w
  have hV : IsAffineOpen V := hU.preimage r
  have := hV.isLocalization_stalk w
  obtain ⟨⟨a,d⟩,e⟩ := IsLocalization.surj (hV.primeIdealOf w).asIdeal.primeCompl
    (S := N.presheaf.stalk w) x
  refine ⟨g d.val,IsLocalization.map_units (N.presheaf.stalk w) d,integral _,?_⟩
  rw [show x * g d.val = g a from e]; exact integral _

/-- It suffices to embed the branch generically in a finite Galois extension
with regular local integral closure. No embedding into that *ring* is supplied. -/
theorem quotientChart_of_galois {N X : Scheme.{0}} (r : N ⟶ X) [IsIntegralHom r] (z : N)
    [IsDomain (X.Os (r z))] [IsIntegrallyClosed (X.Os (r z))]
    (K L : Type) [Field K] [Field L] [Algebra (X.Os (r z)) K] [IsFractionRing (X.Os (r z)) K]
    [Algebra K L] [Algebra (X.Os (r z)) L] [IsScalarTower (X.Os (r z)) K L]
    [FiniteDimensional K L] [IsGalois K L] [IsRegularLocalRing (integralClosure (X.Os (r z)) L)]
    (f : N.Os z →+* L) (hf : Function.Injective f)
    (compat : f.comp (r.mapOs z) = algebraMap (X.Os (r z)) L) : QuotientChart (r.mapOs z) := by
  let B := X.Os (r z)
  let S := integralClosure B L
  have int := integral_of_local_closure (r.mapOs z) f hf compat (stalk_fractions r z)
  obtain ⟨j,inj,eq⟩ := lift_integral _ _ hf compat int
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension B K L S
  let := IsIntegralClosure.MulSemiringAction B K L S
  have inv := Algebra.isInvariant_of_isGalois B K L S
  refine ⟨S,_,inferInstance,Gal(L/K),_,inferInstance,inferInstance,j,inj,fun y hy ↦ ?_⟩
  obtain ⟨a,ha⟩ := inv.1 y hy
  exact ⟨a,(RingHom.congr_fun eq a).trans ha⟩

end Intermediate

/-! ### A singular ramified example: the scalar order-four action on the plane

Localize the polynomial ring at the origin. Between the full fixed ring and
the plane take invariants of the square (simultaneous negation). The induced
involution on this intermediate ring is nontrivial. We check singularity and
nonreducedness of the fibre, rather than just omitting regularity from a type.
-/
namespace ScalarPlane
open MvPolynomial
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 420000

private abbrev P := MvPolynomial Bool ℂ
private def origin : Ideal P := RingHom.ker constantCoeff
private instance : origin.IsPrime := RingHom.ker_isPrime _
private abbrev S := Localization.AtPrime origin
private abbrev loc := algebraMap P S
private def c := loc.comp C
private abbrev x (i : Bool) := loc (X i)

private theorem ext_loc {A : Type} [CommRing A] {f g : S →+* A}
    (hc : ∀ z, f (c z) = g (c z)) (hx : ∀ i, f (x i) = g (x i)) : f = g :=
  IsLocalization.ringHom_ext origin.primeCompl (MvPolynomial.ringHom_ext hc hx)

private theorem lift_plane {A : Type} [CommRing A] (s : ℂ →+* A) (v : Bool → A)
    (a : A →+* ℂ) (hs : ∀ z, a (s z) = z) (hv : ∀ i, a (v i) = 0)
    (unit : ∀ y, a y ≠ 0 → IsUnit y) :
    ∃ f : S →+* A, (∀ z, f (c z) = s z) ∧ ∀ i, f (x i) = v i := by
  let h := eval₂Hom s v
  have eq : a.comp h = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro z; rw [RingHom.comp_apply,constantCoeff_C,eval₂Hom_C,hs]
    intro i; rw [RingHom.comp_apply,constantCoeff_X,eval₂Hom_X',hv]
  have hu (y : origin.primeCompl) : IsUnit (h y.val) := by
    apply unit
    rw [← RingHom.comp_apply,eq]
    exact y.property
  exact ⟨IsLocalization.lift hu,fun z ↦ (IsLocalization.lift_eq hu (C z)).trans (eval₂Hom_C ..),
    fun i ↦ (IsLocalization.lift_eq hu (X i)).trans (eval₂Hom_X' ..)⟩

private theorem rotation : ∃ d : S →+* S, (∀ z, d (c z) = c z) ∧
    ∀ i, d (x i) = c Complex.I * x i := by
  obtain ⟨a,ha,ax⟩ := lift_plane (RingHom.id ℂ) (fun _ ↦ 0) (RingHom.id ℂ) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ h ↦ isUnit_iff_ne_zero.mpr h)
  apply lift_plane _ _ a ha (fun i ↦ by rw [map_mul,ax,mul_zero])
  intro y hy
  rw [← notMem_maximalIdeal,← ker_eq_maximalIdeal a (fun z ↦ ⟨c z,ha z⟩)]
  exact hy

private def d := rotation.choose
private theorem dc (z : ℂ) : d (c z) = c z := rotation.choose_spec.1 z
private theorem dx (i : Bool) : d (x i) = c Complex.I * x i := rotation.choose_spec.2 i
private theorem dx2 (i : Bool) : d (d (x i)) = -x i := by
  rw [dx,map_mul,dc,dx,← mul_assoc,← sq,← map_pow,Complex.I_sq,map_neg,map_one]
  exact neg_one_mul (x i)
private theorem d4 (y : S) : d (d (d (d y))) = y := by
  have eq : (d.comp d).comp (d.comp d) = RingHom.id S := by
    apply ext_loc
    · intro z; simp only [RingHom.comp_apply,dc,RingHom.id_apply]
    intro i; simp only [RingHom.comp_apply,dx2,map_neg,neg_neg,RingHom.id_apply]
  exact RingHom.congr_fun eq y

private theorem axes (k : Bool) : ∃ f : S →+* PowerSeries ℂ,
    (∀ z, f (c z) = PowerSeries.C z) ∧ ∀ i, f (x i) = if i = k then PowerSeries.X else 0 := by
  apply lift_plane _ _ PowerSeries.constantCoeff PowerSeries.constantCoeff_C
  · intro i; split <;> simp
  exact fun _ h ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h)

private def axis (k : Bool) := (axes k).choose
private theorem ac (k : Bool) (z : ℂ) : axis k (c z) = PowerSeries.C z :=
  (axes k).choose_spec.1 z
private theorem ax (k i : Bool) : axis k (x i) = if i = k then PowerSeries.X else 0 :=
  (axes k).choose_spec.2 i
private theorem rescale (y : S) : axis false (d y) = PowerSeries.rescale Complex.I (axis false y) := by
  have eq : (axis false).comp d = (PowerSeries.rescale Complex.I).comp (axis false) := by
    apply ext_loc
    · intro z
      rw [RingHom.comp_apply,RingHom.comp_apply,dc,ac]
      ext n
      rw [PowerSeries.coeff_rescale,PowerSeries.coeff_C]
      split <;> rename_i h <;> simp [h]
    intro i
    rw [RingHom.comp_apply,RingHom.comp_apply,dx,map_mul,ac,ax]
    split <;> simp [PowerSeries.rescale_X]
  exact RingHom.congr_fun eq y

/-- Base of the local double cover. -/
def base : Subring S := d.eqLocus (RingHom.id S)
/-- Invariants of simultaneous negation in the local plane. -/
def branch : Subring S := (d.comp d).eqLocus (RingHom.id S)
/-- The intermediate inclusion. -/
def inclusion : base →+* branch := Subring.inclusion (by
  intro y hy
  change d y = y at hy
  change d (d y) = y
  rw [hy,hy])

private theorem cyclic_data {A : Type} [CommRing A] [IsRegularLocalRing A]
    (T U : Subring A) (b : T →+* U) (hb : ∀ a, (b a).val = a.val)
    (e : RingAut A) (per : e ^ 4 = 1) (fixed : ∀ y, e y = y → y ∈ T) :
    QuotientChart b ∧ IsLocalRing T ∧ IsLocalRing U := by
  let G := Subgroup.zpowers e
  have fin : IsOfFinOrder e := isOfFinOrder_iff_pow_eq_one.mpr ⟨4,by decide,per⟩
  have : Finite G := fin.finite_zpowers
  have inv (y : A) (hy : ∀ g : G, g • y = y) : ∃ a : T, a.val = y :=
    ⟨⟨y,fixed y (hy ⟨e,Subgroup.mem_zpowers e⟩)⟩,rfl⟩
  have inv' (y : A) (hy : ∀ g : G, g • y = y) : ∃ a : T, U.subtype (b a) = y := by
    obtain ⟨a,rfl⟩ := inv y hy; exact ⟨a,hb a⟩
  have loc (V : Subring A) (int : V.subtype.IsIntegral) : IsLocalRing V := by
    have : IsLocalHom V.subtype := int.isLocalHom Subtype.val_injective
    apply of_isUnit_or_isUnit_one_sub_self
    intro a
    rw [← isUnit_map_iff V.subtype,← isUnit_map_iff V.subtype (1-a),map_sub,map_one]
    exact isUnit_or_isUnit_one_sub_self _
  exact ⟨⟨A,_,inferInstance,G,_,inferInstance,inferInstance,U.subtype,Subtype.val_injective,inv'⟩,
    loc T (integral_of_invariants G T.subtype inv),loc U (RingHom.IsIntegral.tower_top b _
      (integral_of_invariants G (U.subtype.comp b) inv'))⟩

private theorem data : QuotientChart inclusion ∧ IsLocalRing base ∧ IsLocalRing branch := by
  let e : RingAut S := RingEquiv.ofBijective d (Function.bijective_iff_has_inverse.mpr
    ⟨fun y ↦ d (d (d y)),d4,d4⟩)
  have : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization origin
  apply cyclic_data _ _ inclusion (fun _ ↦ rfl) e _ (fun _ h ↦ h)
  apply RingEquiv.ext
  intro y
  rw [show 4 = 2 + 2 by rfl,pow_add,sq,RingAut.mul_apply,RingAut.mul_apply,
    RingAut.mul_apply,RingAut.one_apply]
  exact d4 y

theorem chart : QuotientChart inclusion := data.1
instance : IsLocalRing base := data.2.1
instance : IsLocalRing branch := data.2.2

/-- Residual involution induced by multiplication by `I` on both coordinates. -/
def deck : branch →+* branch := (d.comp branch.subtype).codRestrict branch (by
  intro a
  change d (d (d a.val)) = d a.val
  exact congrArg d (show d (d a.val) = a.val from a.property))

private def s : ℂ →+* branch := c.codRestrict branch (fun z ↦
  (show d (d (c z)) = c z by rw [dc,dc]))
private def jet : branch →+* PowerSeries ℂ := (axis false).comp branch.subtype
/-- The origin of the intermediate quotient. -/
def point : branch →+* ℂ := PowerSeries.constantCoeff.comp jet
private theorem section_point (z : ℂ) : point (s z) = z := by
  change PowerSeries.constantCoeff (axis false (c z)) = z
  rw [ac,PowerSeries.constantCoeff_C]

private theorem jet_deck (a : branch) (n : ℕ) :
    PowerSeries.coeff n (jet (deck a)) = Complex.I ^ n * PowerSeries.coeff n (jet a) := by
  change PowerSeries.coeff n (axis false (d a.val)) = _
  rw [rescale,PowerSeries.coeff_rescale]; rfl

theorem deck_square (a : branch) : deck (deck a) = a := Subtype.ext a.property

theorem deck_base : deck.comp inclusion = inclusion :=
  RingHom.ext fun a ↦ Subtype.ext a.property

theorem deck_fixed : point.comp deck = point := by
  apply RingHom.ext
  intro a
  change PowerSeries.constantCoeff (jet (deck a)) = PowerSeries.constantCoeff (jet a)
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff,pow_zero,one_mul] using jet_deck a 0

private def quad (i j : Bool) : branch := ⟨x i * x j,by
  change d (d (x i * x j)) = x i * x j
  rw [map_mul,map_mul,dx2,dx2]
  exact neg_mul_neg (x i) (x j)⟩
private abbrev u := quad false false
private theorem jet_u : jet u = PowerSeries.X ^ 2 := by
  change axis false (x false * x false) = _
  simp [ax,sq]
private theorem u_zero : point u = 0 := by
  rw [point,RingHom.comp_apply,jet_u,map_pow,PowerSeries.constantCoeff_X]; norm_num
private theorem u_neg : deck u = -u := by
  apply Subtype.ext
  change d (x false * x false) = -(x false * x false)
  rw [map_mul,dx,mul_mul_mul_comm,← sq,← map_pow,Complex.I_sq,map_neg,map_one]
  exact neg_one_mul (x false * x false)

theorem deck_nontrivial : deck ≠ RingHom.id branch := by
  intro h
  have eq := jet_deck u 2
  norm_num [h,jet_u,Complex.I_sq,PowerSeries.coeff_X_pow] at eq

private theorem zero_jet {a : branch} (ha : a ∈ maximalIdeal branch) :
    PowerSeries.coeff 0 (jet a) = 0 := by
  rw [← ker_eq_maximalIdeal point (fun z ↦ ⟨_,section_point z⟩)] at ha
  rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact ha

private theorem linear_jet (a : branch) : PowerSeries.coeff 1 (jet a) = 0 := by
  have eq := jet_deck (deck a) 1
  rw [deck_square,jet_deck,pow_one,← mul_assoc,Complex.I_mul_I,neg_one_mul] at eq
  exact neg_eq_self.mp eq.symm

private theorem quadratic_jet (a : base) : PowerSeries.coeff 2 (jet (inclusion a)) = 0 := by
  have eq := jet_deck (inclusion a) 2
  rw [show deck (inclusion a) = inclusion a from RingHom.congr_fun deck_base a,
    Complex.I_sq,neg_one_mul] at eq
  exact neg_eq_self.mp eq.symm

private theorem low_order {a : branch} (ha : a ∈ maximalIdeal branch) :
    PowerSeries.X ^ 2 ∣ jet a := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  interval_cases n
  · exact zero_jet ha
  · exact linear_jet _

private theorem order_two {m : ℕ} (hm : 2 < m) : ¬ PowerSeries.X ^ m ∣ jet u := by
  intro h
  have eq := PowerSeries.X_pow_dvd_iff.mp h 2 hm
  simp [jet_u,PowerSeries.coeff_X_pow] at eq

private theorem no_square : u ∉ maximalIdeal branch ^ 2 := by
  let J := Ideal.span ({PowerSeries.X ^ 4} : Set (PowerSeries ℂ))
  have le : maximalIdeal branch ^ 2 ≤ J.comap jet := by
    rw [sq]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    rw [Ideal.mem_comap,map_mul]
    apply Ideal.mem_span_singleton.mpr
    rw [show 4 = 2 + 2 by rfl,pow_add]
    exact mul_dvd_mul (low_order ha) (low_order hb)
  exact fun h ↦ order_two (by decide : 2 < 4) (Ideal.mem_span_singleton.mp (le h))

private theorem no_division : ¬ u ∣ quad false true := by
  rintro ⟨a,ha⟩
  have eq : x false * x true = x false * x false * a.val := congrArg Subtype.val ha
  have ne : x false ≠ 0 := by
    intro h
    have t := ax false false
    simp [h] at t
    exact PowerSeries.X_ne_zero t.symm
  rw [mul_assoc] at eq
  have bad := congrArg (axis true) (mul_left_cancel₀ ne eq)
  simp [ax,PowerSeries.X_ne_zero] at bad

/-- `x²` is a cotangent direction, but is not prime since it divides `(xy)²`
without dividing `xy`. This certifies singularity of the intermediate stalk. -/
theorem singular : ¬ IsRegularLocalRing branch := by
  intro reg
  have m : u ∈ maximalIdeal branch := by
    rw [← ker_eq_maximalIdeal point (fun z ↦ ⟨_,section_point z⟩)]; exact u_zero
  apply no_division
  apply (prime_parameter m no_square).dvd_of_dvd_pow (n := 2)
  refine ⟨quad true true,Subtype.ext ?_⟩
  change (x false * x true)^2 = x false * x false * (x true * x true)
  rw [mul_pow,sq,sq]

/-- The class of `x²` is a nonzero square-zero element in the closed fibre. -/
theorem ramified : ¬ _root_.IsReduced (branch ⧸ (maximalIdeal base).map inclusion) := by
  let I := (maximalIdeal base).map inclusion
  let J := Ideal.span ({PowerSeries.X ^ 3} : Set (PowerSeries ℂ))
  let v : base := ⟨(u ^ 2 : branch).val,by
    change d (u.val ^ 2) = u.val ^ 2
    rw [map_pow,show d u.val = -u.val from congrArg Subtype.val u_neg]
    exact neg_sq u.val⟩
  have ker : RingHom.ker (point.comp inclusion) = maximalIdeal base := by
    apply ker_eq_maximalIdeal
    intro z
    exact ⟨⟨c z,dc z⟩,section_point z⟩
  have m : v ∈ maximalIdeal base := by
    rw [← ker,RingHom.mem_ker]
    change point (u ^ 2) = 0
    rw [map_pow,u_zero]; norm_num
  have le : I ≤ J.comap jet := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    rw [Ideal.mem_comap,Ideal.mem_comap]
    apply Ideal.mem_span_singleton.mpr
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    interval_cases n
    · rw [PowerSeries.coeff_zero_eq_constantCoeff,show PowerSeries.constantCoeff
        (jet (inclusion a)) = (point.comp inclusion) a from rfl]
      rwa [← RingHom.mem_ker,ker]
    · exact linear_jet _
    · exact quadratic_jet _
  intro red
  have nil : IsNilpotent (Ideal.Quotient.mk I u) := by
    refine ⟨2,?_⟩
    rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem inclusion m
  exact order_two (by decide : 2 < 3)
    (Ideal.mem_span_singleton.mp (le (Ideal.Quotient.eq_zero_iff_mem.mp nil.eq_zero)))

/-- Equivariant traits on a verified singular, ramified, nontrivial order-two
branch, avoiding an arbitrary prescribed nonzero element. -/
theorem slice {f : branch} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : branch →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      q f ≠ 0 ∧ a.comp q = point ∧ τ.comp q = q.comp deck ∧ a.comp τ = a :=
  slice_quotient inclusion chart s point deck section_point (fun z ↦ Subtype.ext (dc z))
    deck_base Nat.prime_two deck_square hf

end ScalarPlane

/-- Finiteness and noetherian descent for a fixed subring of an involution
when two is invertible. Use the ideal of differences for finiteness, and
contraction of extended ideals for descent. -/
theorem finite_involution {B R : Type} [CommRing B] [CommRing R] [IsNoetherianRing R]
    (f : B →+* R) (inj : Function.Injective f) (σ : R →+* R) (per : ∀ x, σ (σ x) = x)
    (fix : ∀ a, σ (f a) = f a) (inv : ∀ x, σ x = x → ∃ a, f a = x)
    (t : B) (half : t + t = 1) : f.Finite ∧ IsNoetherianRing B := by
  have tr (x : R) : ∃ a, f a = x + σ x := inv _ (by rw [map_add,per,add_comm])
  have split (x : R) : f t * x + f t * x = x := by rw [← add_mul,← map_add,half,map_one,one_mul]
  constructor
  · let := f.toAlgebra
    let D : Set R := {x | σ x = -x}
    obtain ⟨w,hw,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset D).mp
      (IsNoetherian.noetherian (Submodule.span R D))
    let M := Submodule.span B (insert (1 : R) (↑w : Set R))
    have mul (b : B) (x : R) (hx : x ∈ M) : f b * x ∈ M := by
      simpa only [Algebra.smul_def,RingHom.algebraMap_toAlgebra] using M.smul_mem b hx
    have anti (x : R) (hx : x ∈ Submodule.span R (w : Set R)) :
        ∀ z : R, z * x - σ (z * x) ∈ M := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        intro z
        obtain ⟨a,ha⟩ := tr z
        rw [map_mul,show σ y = -y from hw hy,mul_neg,sub_neg_eq_add,← add_mul,← ha]
        exact mul a _ (Submodule.subset_span (Set.mem_insert_of_mem _ hy))
      | zero => intro z; simp
      | add x y _ _ h k =>
        intro z
        rw [mul_add,map_add,add_sub_add_comm]
        exact M.add_mem (h z) (k z)
      | smul a x _ h => intro z; rw [smul_eq_mul,← mul_assoc]; exact h _
    have all : M = ⊤ := by
      apply Submodule.eq_top_iff'.mpr
      intro x
      let y := f t * x
      have dif : σ (y - σ y) = -(y - σ y) := by rw [map_sub,per,neg_sub]
      have h := anti (y - σ y) (by rw [← he]; exact Submodule.subset_span dif) (f t)
      rw [map_mul σ (f t) (y - σ y),fix t,dif,mul_neg,sub_neg_eq_add,split] at h
      obtain ⟨a,ha⟩ := tr y
      have add : y + σ y ∈ M := by
        rw [← ha,← mul_one (f a)]; exact mul a _ (Submodule.subset_span (Set.mem_insert _ _))
      have m := M.add_mem add h
      rwa [show y + σ y + (y - σ y) = y + y by abel,show y + y = x from split x] at m
    change Module.Finite B R
    apply Module.Finite.of_fg_top
    rw [← all]; exact Submodule.fg_span (w.finite_toSet.insert _)
  have descend (I : Ideal B) (x : R) (hx : x ∈ I.map f) :
      ∀ z : R, ∃ y ∈ I, f y = z*x + σ (z*x) := by
    change x ∈ Submodule.span R (f '' (I : Set B)) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro z
      obtain ⟨a,ha,rfl⟩ := hy
      obtain ⟨b,hb⟩ := tr z
      exact ⟨b*a,I.mul_mem_left b ha,by rw [map_mul,hb,add_mul,map_mul,fix]⟩
    | zero => intro z; exact ⟨0,I.zero_mem,by simp⟩
    | add x y _ _ h k =>
      intro z
      obtain ⟨a,ha,ea⟩ := h z
      obtain ⟨b,hb,eb⟩ := k z
      exact ⟨a+b,I.add_mem ha hb,by rw [map_add,ea,eb,mul_add,map_add,add_add_add_comm]⟩
    | smul a x _ h => intro z; rw [smul_eq_mul,← mul_assoc]; exact h _
  have mono : StrictMono (Ideal.map f) := by
    intro I J lt
    refine lt_of_le_not_ge (Ideal.map_mono lt.le) fun h ↦ lt.not_ge ?_
    intro a ha
    obtain ⟨b,hb,e⟩ := descend I (f a) (h (Ideal.mem_map_of_mem f ha)) (f t)
    rw [map_mul,fix,fix,split] at e
    exact inj e ▸ hb
  exact isNoetherian_iff.mpr mono.wellFoundedGT

namespace ScalarPlane
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 450000

/-- Both local quotient maps are genuinely finite, including the singular middle step. -/
theorem finite : branch.subtype.Finite ∧ inclusion.Finite := by
  have reg : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization origin
  have : IsNoetherianRing S := by infer_instance
  let b : base := ⟨c (1/2),dc _⟩
  have h : b + b = 1 := by
    apply Subtype.ext
    change c (1/2) + c (1/2) = 1
    rw [← map_add,show (1:ℂ)/2 + 1/2 = 1 by norm_num,map_one]
  obtain ⟨fin,noeth⟩ := finite_involution branch.subtype Subtype.val_injective (d.comp d)
    d4 (fun y ↦ y.property) (fun y hy ↦ ⟨⟨y,hy⟩,rfl⟩) (inclusion b)
    (by rw [← map_add,h,map_one])
  refine ⟨fin,(finite_involution inclusion (fun _ _ e ↦ Subtype.ext (congrArg (fun a : branch ↦ a.val) e))
    deck deck_square (RingHom.congr_fun deck_base) ?_ b h).1⟩
  intro y hy
  exact ⟨⟨y.val,congrArg (fun a : branch ↦ a.val) hy⟩,rfl⟩

end ScalarPlane

#print axioms slice_prime_power
#print axioms integral_of_invariants
#print axioms lift_quotient
#print axioms primary_lift
#print axioms extend_reduction
#print axioms slice_quotient
#print axioms invariantTrait_of_quotient
#print axioms invariantTrait_of_normalization
#print axioms nonquotient_normalization_of_prime
#print axioms mon_card_one_of_quotients
#print axioms componentFixed_of_quotients
#print axioms quotientChart_intermediate
#print axioms integral_of_local_closure
#print axioms stalk_fractions
#print axioms quotientChart_of_galois
#print axioms ScalarPlane.chart
#print axioms ScalarPlane.deck_square
#print axioms ScalarPlane.deck_base
#print axioms ScalarPlane.deck_fixed
#print axioms ScalarPlane.deck_nontrivial
#print axioms ScalarPlane.singular
#print axioms ScalarPlane.ramified
#print axioms ScalarPlane.slice
#print axioms finite_involution
#print axioms ScalarPlane.finite

end Positive.TheoremSix.KltFixed

/-!
## §6.1. A projective obstruction, independent of local embedding dimension

Use the ordinary degree and the character of a prime cyclic group as a single
bigrading. A nonvertex complex point of the cone supported on just one character
represents a projectively fixed point. The argument below works also for
nonreduced coordinate rings. It does not assume a Lefschetz formula.
-/
namespace Positive.TheoremSix.KltFixed.Cone
open DirectSum Filter Module

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra ℂ R]
    (G : ℕ × ZMod p → Submodule ℂ R) [GradedAlgebra G]

/-- The nonvertex evaluation maps of the affine cone. -/
def Point := {f : R →ₐ[ℂ] ℂ // ∃ a : ZMod p, ∃ x ∈ G (1,a), f x ≠ 0}

/-- A line of eigenvectors, stated in terms of degree-one coordinates. -/
def Single (f : Point G) : Prop :=
  ∃ a : ZMod p, ∀ b : ZMod p, b ≠ a → ∀ x ∈ G (1,b), f.val x = 0

private def coords : Set R := {x | ∃ a : ZMod p, x ∈ G (1,a)}

private def stable (J : Ideal R) : Prop :=
  ∀ r ∈ J, ∀ i, GradedAlgebra.proj G i r ∈ J

private theorem proj_mul {a : ZMod p} {x : R} (hx : x ∈ G (1,a)) (y : R) (i : ℕ × ZMod p) :
    GradedAlgebra.proj G ((1,a) + i) (x * y) = x * GradedAlgebra.proj G i y :=
  coe_decompose_mul_add_of_left_mem G hx

private theorem stable_colon {J : Ideal R} (hJ : stable G J) {a : ZMod p} {x : R}
    (hx : x ∈ G (1,a)) : stable G (J.colon {x}) := by
  intro y hy i
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, ← proj_mul G hx]
  apply hJ
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp hy

private theorem stable_cut {J : Ideal R} (hJ : stable G J) {a : ZMod p} {x : R}
    (hx : x ∈ G (1,a)) : stable G (J ⊔ Ideal.span {x}) := by
  rintro r hr i
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hr
  obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [map_add]
  refine Submodule.add_mem_sup (hJ _ hy _) ?_
  clear hr hz hy y
  induction v using DirectSum.Decomposition.inductionOn G with
  | zero => simp
  | @homogeneous j v =>
    have hm := SetLike.mul_mem_graded hx v.property
    rw [GradedAlgebra.proj_apply]
    by_cases e : (1,a) + j = i
    · subst i
      rw [decompose_of_mem_same G hm]
      exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    rw [decompose_of_mem_ne G hm e]
    exact zero_mem _
  | add v w hv hw => rw [mul_add,map_add]; exact add_mem hv hw

/-- Dimension of the image of a homogeneous piece modulo an ideal. -/
private def size (J : Ideal R) (V : Submodule ℂ R) : ℕ :=
  finrank ℂ V - finrank ℂ (V ⊓ J.restrictScalars ℂ : Submodule ℂ R)

private theorem rankOn {T : Type} [AddCommGroup T] [Module ℂ T]
    (f : R →ₗ[ℂ] T) (V : Submodule ℂ R) [FiniteDimensional ℂ V] :
    finrank ℂ (V.map f) + finrank ℂ (V ⊓ LinearMap.ker f : Submodule ℂ R) = finrank ℂ V := by
  have h := (f.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype] at h
  exact h

/-- Degree-by-degree exact sequence for multiplication by one coordinate.
The annihilator is retained: the coordinate need not be regular. -/
private theorem cut_size (fd : ∀ i, FiniteDimensional ℂ (G i)) {J : Ideal R}
    (hJ : stable G J) {a : ZMod p} {x : R} (hx : x ∈ G (1,a)) (i : ℕ × ZMod p) :
    size J (G ((1,a) + i)) = size (J ⊔ Ideal.span {x}) (G ((1,a) + i)) +
      size (J.colon {x}) (G i) := by
  let B := J.restrictScalars ℂ
  let C := (J ⊔ Ideal.span {x} : Ideal R).restrictScalars ℂ
  let V := G ((1,a) + i)
  let W := G i
  let q := B.mkQ
  let m := LinearMap.mul ℂ R x
  have : FiniteDimensional ℂ V := fd _
  have : FiniteDimensional ℂ W := fd _
  have le : B ≤ C := fun _ h ↦ (le_sup_left : J ≤ J ⊔ Ideal.span {x}) h
  have ker : LinearMap.ker (q.comp m) = (J.colon {x}).restrictScalars ℂ := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    ext y
    change x * y ∈ J ↔ y ∈ J.colon {x}
    rw [Submodule.mem_colon_singleton,smul_eq_mul,mul_comm]
  have im : W.map (q.comp m) = (V ⊓ C).map q := by
    ext u
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨x * y,⟨SetLike.mul_mem_graded hx hy,
        (le_sup_right : Ideal.span {x} ≤ J ⊔ Ideal.span {x})
          (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩,rfl⟩
    rintro ⟨y,⟨hy,hc⟩,rfl⟩
    obtain ⟨z,hz,v,hv,eq⟩ := Submodule.mem_sup.mp (show y ∈ J ⊔ Ideal.span {x} from hc)
    obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have eq' := congrArg (GradedAlgebra.proj G ((1,a) + i)) eq
    rw [map_add,proj_mul G hx,GradedAlgebra.proj_apply G _ y,decompose_of_mem_same G hy] at eq'
    refine ⟨GradedAlgebra.proj G i r,(decompose G r i).property,?_⟩
    change q (x * GradedAlgebra.proj G i r) = q y
    have zero : q (GradedAlgebra.proj G ((1,a) + i) z) = 0 :=
      (Submodule.Quotient.mk_eq_zero B).mpr (hJ _ hz _)
    rw [← eq',map_add,zero,zero_add]
  have hv := rankOn q (V ⊓ C)
  have hw := rankOn (q.comp m) W
  rw [ker,im] at hw
  rw [show LinearMap.ker q = B from Submodule.ker_mkQ _,inf_assoc,inf_eq_right.mpr le] at hv
  have hle := Submodule.finrank_mono (inf_le_left : V ⊓ C ≤ V)
  change finrank ℂ V - finrank ℂ (V ⊓ B : Submodule ℂ R) =
    finrank ℂ V - finrank ℂ (V ⊓ C : Submodule ℂ R) +
      (finrank ℂ W - finrank ℂ (W ⊓ (J.colon {x}).restrictScalars ℂ : Submodule ℂ R))
  omega

private theorem vertex (gen : Algebra.adjoin ℂ (coords G) = ⊤) {J : Ideal R}
    (hJ : stable G J) (all : coords G ⊆ J) {n : ℕ} (pos : 0 < n) (a : ZMod p) :
    G (n,a) ≤ J.restrictScalars ℂ := by
  intro x hx
  let q := Ideal.Quotient.mkₐ ℂ J
  have scalar : ∃ z : ℂ, q x = q (algebraMap ℂ R z) := by
    have mem : x ∈ Algebra.adjoin ℂ (coords G) := by rw [gen]; trivial
    clear hx
    induction mem using Algebra.adjoin_induction with
    | mem y hy => exact ⟨0,by rw [map_zero,map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (all hy)⟩
    | algebraMap c => exact ⟨c,rfl⟩
    | add u v _ _ hu hv =>
      obtain ⟨r,hr⟩ := hu
      obtain ⟨s,hs⟩ := hv
      exact ⟨r+s,by rw [map_add,map_add,map_add,hr,hs]⟩
    | mul u v _ _ hu hv =>
      obtain ⟨r,hr⟩ := hu
      obtain ⟨s,hs⟩ := hv
      exact ⟨r*s,by rw [map_mul,map_mul,map_mul,hr,hs]⟩
  obtain ⟨z,hz⟩ := scalar
  have mem : x - algebraMap ℂ R z ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q _ = 0
    rw [map_sub,hz,sub_self]
  have h := hJ _ mem (n,a)
  have ne : (0 : ℕ × ZMod p) ≠ (n,a) := fun e ↦ pos.ne (congrArg Prod.fst e)
  rw [map_sub,GradedAlgebra.proj_apply,GradedAlgebra.proj_apply,decompose_of_mem_same G hx,
    decompose_of_mem_ne G (SetLike.algebraMap_mem_graded G z) ne,sub_zero] at h
  exact h

/-- A coordinate regular modulo `J` and not in `J` is nonzero at a complex
point of `V(J)`. In particular the witness is not just a scheme point. -/
private theorem evaluate [Algebra.FiniteType ℂ R] {J : Ideal R} {x : R}
    (out : x ∉ J) (reg : J.colon {x} = J) :
    ∃ f : R →ₐ[ℂ] ℂ, f x ≠ 0 ∧ ∀ y ∈ J, f y = 0 := by
  have : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  have avoid : x ∉ J.radical := by
    rintro ⟨n,hn⟩
    induction n with
    | zero => rw [pow_zero] at hn; exact out (by simpa using J.mul_mem_left x hn)
    | succ n ih =>
      apply ih
      rw [← reg,Submodule.mem_colon_singleton,smul_eq_mul]
      rwa [pow_succ] at hn
  rw [Ideal.radical_eq_jacobson,Ideal.jacobson,Submodule.mem_sInf] at avoid
  push Not at avoid
  obtain ⟨M,⟨le,hm⟩,ne⟩ := avoid
  let := Ideal.Quotient.field M
  have : Module.Finite ℂ (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℂ _
  let g : (R ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨g.comp (Ideal.Quotient.mkₐ ℂ M),fun e ↦ ne (Ideal.Quotient.eq_zero_iff_mem.mp
    (g.injective (e.trans (map_zero g).symm))),?_⟩
  intro y hy
  exact (congrArg g (Ideal.Quotient.eq_zero_iff_mem.mpr (le hy))).trans (map_zero g)

private theorem shift_constant (F : ZMod p → ℕ) {a b : ZMod p} (ne : b ≠ a)
    (step : ∀ t, F (a+t) = F (b+t)) (i j : ZMod p) : F i = F j := by
  have tr (u : ZMod p) : F u = F (u + (b-a)) := by
    simpa only [add_sub_cancel,show a+(u-a) = u by abel,show b+(u-a) = u+(b-a) by abel]
      using step (u-a)
  have it (k : ℕ) : F i = F (i + k • (b-a)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul,← add_assoc]; exact ih.trans (tr _)
  have h := it ((j-i)/(b-a)).val
  rwa [nsmul_eq_mul,ZMod.natCast_zmod_val,div_mul_cancel₀ _ (sub_ne_zero.mpr ne),
    add_sub_cancel] at h

private def uniform (J : Ideal R) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ZMod p, size J (G (n,a)) = size J (G (n,b))

/-- Noetherian induction on the homogeneous ideal. If multiplication has a
kernel, the two simpler ideals both increase strictly. Otherwise compare the
recurrences from two different characters through the same point. -/
private theorem uniform_of_free [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ (coords G) = ⊤) (fd : ∀ i, FiniteDimensional ℂ (G i))
    (free : ∀ f : Point G, ¬ Single G f) (J : Ideal R) (hJ : stable G J) : uniform G J := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  induction J using WellFoundedGT.induction with
  | ind J ih =>
    by_cases all : coords G ⊆ J
    · refine ⟨1,fun n hn a b ↦ ?_⟩
      unfold size
      rw [inf_eq_left.mpr (vertex G gen hJ all hn a),
        inf_eq_left.mpr (vertex G gen hJ all hn b),tsub_self,tsub_self]
    have recur (a : ZMod p) (x : R) (hx : x ∈ G (1,a)) (out : x ∉ J) :
        ∃ N : ℕ, ∀ n ≥ N, ∀ i j : ZMod p,
          (size J (G (n+1,a+i)) : ℤ) - size J (G (n+1,a+j)) =
          (size (J.colon {x}) (G (n,i)) : ℤ) - size (J.colon {x}) (G (n,j)) := by
      have lt : J < J ⊔ Ideal.span {x} := lt_of_le_not_ge le_sup_left
        (fun h ↦ out (h ((le_sup_right : Ideal.span {x} ≤ J ⊔ Ideal.span {x}) (Ideal.subset_span (Set.mem_singleton x)))))
      obtain ⟨N,hN⟩ := ih _ lt (stable_cut G hJ hx)
      refine ⟨N,fun n hn i j ↦ ?_⟩
      have eq (k : ZMod p) := cut_size G fd hJ hx (n,k)
      simp only [Prod.mk_add_mk, Nat.add_comm 1 n] at eq
      rw [eq i,eq j,hN (n+1) (by omega) (a+i) (a+j)]
      omega
    by_cases reg : ∀ a : ZMod p, ∀ x ∈ G (1,a), x ∉ J → J.colon {x} = J
    · obtain ⟨x,⟨a,hx⟩,out⟩ := Set.not_subset.mp all
      obtain ⟨f,nz,kill⟩ := evaluate out (reg a x hx out)
      have other : ¬ ∀ b : ZMod p, b ≠ a → ∀ y ∈ G (1,b), f y = 0 :=
        fun h ↦ free ⟨f,a,x,hx,nz⟩ ⟨a,h⟩
      push Not at other
      obtain ⟨b,ne,y,hy,ny⟩ := other
      have out' : y ∉ J := fun h ↦ ny (kill _ h)
      obtain ⟨L,hL⟩ := recur a x hx out
      obtain ⟨M,hM⟩ := recur b y hy out'
      rw [reg a x hx out] at hL
      rw [reg b y hy out'] at hM
      refine ⟨max L M + 1,?_⟩
      rintro (_|n) hn i j
      · omega
      let F := fun k : ZMod p ↦ (size J (G (n+1,k)) : ℤ)
      have cross (k : ZMod p) : F (a+k) - F (b+k) = F (a+0) - F (b+0) := by
        have e : F (a+k) - F (a+0) = F (b+k) - F (b+0) :=
          (hL n (by omega) k 0).trans (hM n (by omega) k 0).symm
        omega
      have eqsum (u : ZMod p) : ∑ k, F (u+k) = ∑ k, F k :=
        Fintype.sum_equiv (Equiv.addLeft u) _ _ (fun _ ↦ rfl)
      have zero : (p : ℤ) * (F (a+0) - F (b+0)) = 0 := by
        have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ ↦ cross k)
        rw [Finset.sum_sub_distrib,eqsum,eqsum,sub_self,Finset.sum_const,Finset.card_univ,
          ZMod.card,nsmul_eq_mul] at h
        exact h.symm
      have z := (mul_eq_zero.mp zero).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
      exact shift_constant (fun k ↦ size J (G (n+1,k))) ne (fun k ↦ by
        exact Int.ofNat_injective (sub_eq_zero.mp ((cross k).trans z))) i j
    push Not at reg
    obtain ⟨a,x,hx,out,ne⟩ := reg
    have lt : J < J.colon {x} := lt_of_le_of_ne (fun r hr ↦
      Submodule.mem_colon_singleton.mpr (J.mul_mem_right _ hr)) ne.symm
    obtain ⟨L,hL⟩ := ih _ lt (stable_colon G hJ hx)
    obtain ⟨M,hM⟩ := recur a x hx out
    refine ⟨max L M + 1,?_⟩
    rintro (_|n) hn i j
    · omega
    have eq := hM n (by omega) (i-a) (j-a)
    rw [hL n (by omega) (i-a) (j-a),add_sub_cancel,add_sub_cancel,sub_self] at eq
    exact_mod_cast sub_eq_zero.mp eq

/-- For a free projective prime cyclic action the character multiplicities
are *equal*, not just congruent modulo the prime, in every high degree. -/
theorem equal_weights [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ {x | ∃ a : ZMod p, x ∈ G (1,a)} = ⊤)
    (fd : ∀ i, FiniteDimensional ℂ (G i)) (free : ∀ f : Point G, ¬ Single G f) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a b : ZMod p, finrank ℂ (G (n,a)) = finrank ℂ (G (n,b)) := by
  have stable0 : stable G ⊥ := by
    intro r hr i
    rw [Ideal.mem_bot] at hr
    rw [hr,map_zero]; exact zero_mem _
  have bot : (⊥ : Ideal R).restrictScalars ℂ = ⊥ := by ext; rfl
  obtain ⟨N,hN⟩ := uniform_of_free G gen fd free ⊥ stable0
  refine ⟨N,fun n hn a b ↦ ?_⟩
  have eq := hN n hn a b
  unfold size at eq
  rw [bot,inf_bot_eq,inf_bot_eq,finrank_bot,tsub_zero,tsub_zero] at eq
  exact eq

/-- Forget the character, retaining the ordinary degree. -/
def piece (n : ℕ) : Submodule ℂ R := ⨆ a : ZMod p, G (n,a)

private theorem dim_piece (fd : ∀ i, FiniteDimensional ℂ (G i)) (n : ℕ) :
    finrank ℂ (piece G n) = ∑ a : ZMod p, finrank ℂ (G (n,a)) := by
  let W (a : ZMod p) := G (n,a)
  have ind : iSupIndep W := (DirectSum.Decomposition.isInternal G).submodule_iSupIndep.comp
    (f := fun a : ZMod p ↦ (n,a)) (fun _ _ e ↦ congrArg Prod.snd e)
  have inj : Function.Injective (DirectSum.coeLinearMap W) := ind.dfinsupp_lsum_injective
  let _ : ∀ a, FiniteDimensional ℂ (W a) := fun a ↦ fd (n,a)
  change finrank ℂ (⨆ a, W a : Submodule ℂ R) = _
  rw [← DirectSum.range_coeLinearMap,LinearMap.finrank_range_of_inj inj]
  exact Module.finrank_directSum ℂ (fun a ↦ ↥(W a))

/-- No fixed line forces divisibility of the entire tail of the Hilbert function. -/
theorem dvd_high [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ {x | ∃ a : ZMod p, x ∈ G (1,a)} = ⊤)
    (fd : ∀ i, FiniteDimensional ℂ (G i)) (free : ∀ f : Point G, ¬ Single G f) :
    ∃ N : ℕ, ∀ n ≥ N, p ∣ finrank ℂ (piece G n) := by
  obtain ⟨N,hN⟩ := equal_weights G gen fd free
  refine ⟨N,fun n hn ↦ ⟨finrank ℂ (G (n,0)),?_⟩⟩
  rw [dim_piece G fd, Finset.sum_congr rfl (fun a _ ↦ hN n hn a 0),Finset.sum_const,
    Finset.card_univ,ZMod.card,smul_eq_mul]

/-- Extrapolate a lattice condition from high degrees down to zero. No
integrality of the coefficients (and no restriction on the degree) is needed. -/
private theorem extrapolate (p : ℕ) (k : ℕ) (f : ℚ → ℚ) (zero : (fwdDiff 1)^[k] f = 0)
    (N : ℕ) (tail : ∀ n : ℕ, N ≤ n → ∃ z : ℤ, f n = p * (z : ℚ)) :
    ∀ n : ℕ, ∃ z : ℤ, f n = p * (z : ℚ) := by
  induction k generalizing f with
  | zero =>
    change f = 0 at zero
    exact fun n ↦ ⟨0,by simp [zero]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at zero
    have step := ih (fwdDiff 1 f) zero (by
      intro n hn
      obtain ⟨s,hs⟩ := tail (n+1) (by omega)
      obtain ⟨t,ht⟩ := tail n hn
      refine ⟨s-t,?_⟩
      simp only [fwdDiff,Nat.cast_add,Nat.cast_one,Int.cast_sub,mul_sub] at *
      rw [hs,ht])
    intro n
    by_cases hn : N ≤ n
    · exact tail n hn
    have le : n ≤ N := by omega
    clear hn
    induction le using Nat.decreasingInduction with
    | self => exact tail N le_rfl
    | of_succ m _ prev =>
      obtain ⟨s,hs⟩ := prev
      obtain ⟨t,ht⟩ := step m
      refine ⟨s-t,?_⟩
      simp only [fwdDiff,Nat.cast_add,Nat.cast_one,Int.cast_sub,mul_sub] at hs ht ⊢
      rw [← hs,← ht,sub_sub_cancel]

/-- For a fixed-point-free prime action the Hilbert polynomial at zero
is an integral multiple of the prime, including in characteristic-zero
models with rational (not necessarily integral) polynomial coefficients. -/
theorem dvd_constant [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ {x | ∃ a : ZMod p, x ∈ G (1,a)} = ⊤)
    (fd : ∀ i, FiniteDimensional ℂ (G i)) (free : ∀ f : Point G, ¬ Single G f)
    (P : Polynomial ℚ) (N : ℕ) (hilb : ∀ n ≥ N, P.eval (n : ℚ) = (finrank ℂ (piece G n) : ℚ)) :
    ∃ z : ℤ, P.eval 0 = p * (z : ℚ) := by
  obtain ⟨M,hM⟩ := dvd_high G gen fd free
  simpa using extrapolate p (P.natDegree + 1) (fun x ↦ P.eval x)
    (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)) (max N M) (by
      intro n hn
      obtain ⟨z,hz⟩ := hM n (by omega)
      exact ⟨z,by rw [hilb n (by omega),hz]; push_cast; rfl⟩) 0

/-- A Hilbert polynomial of constant term one forces a fixed line. -/
theorem exists_single [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ {x | ∃ a : ZMod p, x ∈ G (1,a)} = ⊤)
    (fd : ∀ i, FiniteDimensional ℂ (G i)) (P : Polynomial ℚ) (N : ℕ)
    (hilb : ∀ n ≥ N, P.eval (n : ℚ) = (finrank ℂ (piece G n) : ℚ)) (one : P.eval 0 = 1) :
    ∃ f : Point G, Single G f := by
  by_contra! free
  obtain ⟨z,hz⟩ := dvd_constant G gen fd free P N hilb
  rw [one] at hz
  have hd : (p : ℤ) ∣ 1 := ⟨z, by exact_mod_cast hz⟩
  exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast hd)

/-!
### From vanishing to the obstruction, without inputting a Hilbert polynomial

The vertical complex may be infinite-dimensional. The horizontal one is built
here, not supplied by the caller. Add the coordinates one at a time as mapping
cones. Horizontal homotopies and chartwise division make every row exact.
Vertical acyclicity lifts this exactness to sections. Only the latter spaces
enter the finite-dimensional rank argument.
-/
namespace Vanishing
variable {E : Type} [AddCommGroup E] [Module ℂ E] {ι : Type} [Fintype ι]

/-- Positive cohomology vanishes; `W j` is the space of cochains of degree `j`. -/
def Acyclic (W : ℕ → Submodule ℂ E) (δ : E →ₗ[ℂ] E) : Prop :=
  ∀ j, ∀ x ∈ W (j+1), δ x = 0 → ∃ y ∈ W j, δ y = x

/-- Degree-zero cocycles (no augmentation). -/
def sections (W : ℕ → Submodule ℂ E) (δ : E →ₗ[ℂ] E) := W 0 ⊓ LinearMap.ker δ

/-- Horizontal degree, twist, vertical degree. `R i` means divide on those
intersections assigned to chart `i` and return zero elsewhere. It does *not*
need to commute with the vertical differential. -/
private structure Cube (ι : Type) [Fintype ι] (E : Type) [AddCommGroup E] [Module ℂ E] where
  W : ℤ → ℤ → ℕ → Submodule ℂ E
  δ : E →ₗ[ℂ] E
  D : E →ₗ[ℂ] E
  T : ι → E →ₗ[ℂ] E
  R : ι → E →ₗ[ℂ] E
  neg : ∀ k, k < 0 → ∀ n j, W k n j = ⊥
  bd : ∃ r : ℕ, ∀ k : ℤ, r < k → ∀ n j, W k n j = ⊥
  vert : ∀ k n j, ∀ x ∈ W k n j, δ x ∈ W k n (j+1)
  hor : ∀ k n j, ∀ x ∈ W k n j, D x ∈ W (k+1) (n+1) j
  twist : ∀ i k n j, ∀ x ∈ W k n j, T i x ∈ W k (n+1) j
  div : ∀ i k n j, ∀ x ∈ W k n j, R i x ∈ W k (n-1) j
  vv : ∀ x, δ (δ x) = 0
  hh : ∀ x, D (D x) = 0
  vh : ∀ x, δ (D x) = D (δ x)
  vt : ∀ i x, δ (T i x) = T i (δ x)
  ht : ∀ i x, D (T i x) = T i (D x)
  hr : ∀ i x, D (R i x) = R i (D x)
  tt : ∀ i l x, T i (T l x) = T l (T i x)
  tr : ∀ i l x, T i (R l x) = R l (T i x)
  partition : ∀ x, ∑ i, R i (T i x) = x
  ac : ∀ k n, 0 ≤ n → Acyclic (W k n) δ
  fd : ∀ k n, 0 ≤ n → FiniteDimensional ℂ (sections (W k n) δ)

namespace Cube
variable (C : Cube ι E)

private def killed (i : ι) : Prop :=
  ∃ H : E →ₗ[ℂ] E, (∀ k n j, ∀ x ∈ C.W k n j, H x ∈ C.W (k-1) n j) ∧
    (∀ l x, H (C.T l x) = C.T l (H x)) ∧ ∀ x, C.D (H x) + H (C.D x) = C.T i x

private theorem exactRow (h : ∀ i, C.killed i) (k : ℤ) (j : ℕ)
    {x : E} (hx : x ∈ C.W k k j) (dx : C.D x = 0) :
    ∃ y ∈ C.W (k-1) (k-1) j, C.D y = x := by
  choose H hH _ comm using h
  refine ⟨∑ i, C.R i (H i x), Submodule.sum_mem _ (fun i _ ↦ C.div i _ _ _ _ (hH i _ _ _ _ hx)),?_⟩
  rw [map_sum]
  exact (Finset.sum_congr rfl fun i _ ↦ by
    rw [C.hr,show C.D (H i x) = C.T i x by simpa [dx] using comm i x]).trans (C.partition x)

private theorem liftRow (h : ∀ i, C.killed i) (k j : ℕ)
    {x : E} (hx : x ∈ C.W k k j) (dx : C.D x = 0) (vx : C.δ x = 0) :
    ∃ y ∈ C.W (k-1) (k-1) j, C.D y = x ∧ C.δ y = 0 := by
  induction k generalizing x j with
  | zero =>
    obtain ⟨y,hy,e⟩ := C.exactRow h 0 j hx dx
    rw [C.neg _ (by decide),Submodule.mem_bot] at hy
    exact ⟨y,by simp [hy],e,by rw [hy,map_zero]⟩
  | succ k ih =>
    obtain ⟨y,hy,e⟩ := C.exactRow h (k+1) j hx dx
    simp only [add_sub_cancel_right] at hy
    obtain ⟨z,hz,dz,vz⟩ := ih (j+1) (C.vert _ _ _ _ hy) (by rw [← C.vh,e,vx]) (C.vv _)
    have prev : ∃ w ∈ C.W (k-1) (k-1) j, C.δ w = z := by
      by_cases le : 0 ≤ (k:ℤ)-1
      · exact C.ac _ _ le j z hz vz
      rw [C.neg _ (lt_of_not_ge le),Submodule.mem_bot] at hz
      exact ⟨0,zero_mem _,by rw [hz,map_zero]⟩
    obtain ⟨w,hw,vw⟩ := prev
    refine ⟨y-C.D w,?_,by rw [map_sub,e,C.hh,sub_zero],by rw [map_sub,C.vh,vw,dz,sub_self]⟩
    simp only [Nat.cast_succ,add_sub_cancel_right]
    exact sub_mem hy (by simpa using C.hor _ _ _ _ hw)

private theorem rankSum (D : E →ₗ[ℂ] E) (U : Submodule ℂ E) [FiniteDimensional ℂ U] :
    finrank ℂ (U.map D) + finrank ℂ (U ⊓ LinearMap.ker D : Submodule ℂ E) = finrank ℂ U := by
  let f := D.comp U.subtype
  have a : LinearMap.range f = U.map D := by
    ext x; exact ⟨fun ⟨y,hy⟩ ↦ ⟨y,y.property,hy⟩,fun ⟨y,hy,e⟩ ↦ ⟨⟨y,hy⟩,e⟩⟩
  have b : (LinearMap.ker f).map U.subtype = U ⊓ LinearMap.ker D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩
    · rintro ⟨hx,dx⟩; exact ⟨⟨x,hx⟩,dx,rfl⟩
  rw [← a,← b,Submodule.finrank_map_subtype_eq]; exact f.finrank_range_add_finrank_ker

private def multiple (p : ℕ) : Prop :=
  ∀ k n, 0 < n → p ∣ finrank ℂ (sections (C.W k n) C.δ)

private theorem finish {p : ℕ} (dvd : C.multiple p) (h : ∀ i, C.killed i) :
    p ∣ finrank ℂ (sections (C.W 0 0) C.δ) := by
  let U (k : ℕ) := sections (C.W k k) C.δ
  let Z (k : ℕ) := U k ⊓ LinearMap.ker C.D
  have seq (k : ℕ) : finrank ℂ (Z (k+1)) + finrank ℂ (Z k) = finrank ℂ (U k) := by
    have eq : (U k).map C.D = Z (k+1) := by
      ext x
      constructor
      · rintro ⟨y,⟨hy,vy⟩,rfl⟩
        exact ⟨⟨by simpa using C.hor _ _ _ _ hy,LinearMap.mem_ker.mpr
          (by rw [C.vh,LinearMap.mem_ker.mp vy,map_zero])⟩,C.hh _⟩
      · rintro ⟨⟨hx,vx⟩,dx⟩
        obtain ⟨y,hy,e,vy⟩ := C.liftRow h (k+1) 0 hx dx vx
        exact ⟨y,⟨by simpa using hy,vy⟩,e⟩
    have : FiniteDimensional ℂ (U k) := C.fd _ _ (by omega)
    rw [← eq]; exact rankSum _ _
  have bot : Z 0 = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro x ⟨⟨hx,_⟩,dx⟩
    obtain ⟨y,hy,rfl⟩ := C.exactRow h 0 0 hx dx
    rw [C.neg _ (by decide),Submodule.mem_bot] at hy
    simp [hy]
  obtain ⟨r,hr⟩ := C.bd
  have mult (k : ℕ) (hk : k ≤ r) : p ∣ finrank ℂ (Z (k+1)) := by
    induction hk using Nat.decreasingInduction with
    | self =>
      have top : Z (r+1) = ⊥ := by simp [Z,U,sections,hr _ (show (r:ℤ) < ↑r+1 by omega)]
      rw [top,finrank_bot]; exact dvd_zero _
    | of_succ k _ ih =>
      rw [Nat.dvd_add_iff_right ih,seq]; exact dvd _ _ (by omega)
  change p ∣ finrank ℂ (U 0)
  rw [← seq,bot,finrank_bot,add_zero]; exact mult 0 (Nat.zero_le _)

private theorem sec_prod (W V : ℕ → Submodule ℂ E) (δ : E →ₗ[ℂ] E) :
    sections (fun j ↦ (W j).prod (V j)) (δ.prodMap δ) = (sections W δ).prod (sections V δ) := by
  ext ⟨x,y⟩
  simp only [sections,LinearMap.ker_prodMap,Submodule.mem_inf,Submodule.mem_prod]
  tauto

private def stepD (i : ι) : E × E →ₗ[ℂ] E × E :=
  let a := LinearMap.fst ℂ E E
  let b := LinearMap.snd ℂ E E
  (C.D.comp a).prod ((C.T i).comp a - C.D.comp b)

private theorem stepD_apply (i : ι) (z : E × E) :
    C.stepD i z = (C.D z.1,C.T i z.1 - C.D z.2) := rfl

private def step (i : ι) : Cube ι (E × E) where
  W k n j := (C.W k n j).prod (C.W (k-1) n j)
  δ := C.δ.prodMap C.δ
  D := C.stepD i
  T l := (C.T l).prodMap (C.T l)
  R l := (C.R l).prodMap (C.R l)
  neg k hk n j := by rw [C.neg k hk,C.neg (k-1) (by omega),Submodule.prod_bot]
  bd := by
    obtain ⟨r,hr⟩ := C.bd
    exact ⟨r+1,fun k hk n j ↦ by rw [hr k (by omega),hr (k-1) (by omega),Submodule.prod_bot]⟩
  vert k n j x hx := ⟨C.vert _ _ _ _ hx.1,C.vert _ _ _ _ hx.2⟩
  hor k n j x hx := by
    rw [stepD_apply,Submodule.mem_prod,add_sub_cancel_right]
    exact ⟨C.hor _ _ _ _ hx.1,sub_mem (C.twist i _ _ _ _ hx.1) (by simpa using C.hor _ _ _ _ hx.2)⟩
  twist l k n j x hx := ⟨C.twist l _ _ _ _ hx.1,C.twist l _ _ _ _ hx.2⟩
  div l k n j x hx := ⟨C.div l _ _ _ _ hx.1,C.div l _ _ _ _ hx.2⟩
  vv x := Prod.ext (C.vv x.1) (C.vv x.2)
  hh x := by simp [stepD_apply,C.hh,C.ht,Prod.mk_zero_zero]
  vh x := by simp only [stepD_apply,LinearMap.prodMap_apply,map_sub,C.vh,C.vt]
  vt l x := Prod.ext (C.vt l x.1) (C.vt l x.2)
  ht l x := by simp only [stepD_apply,LinearMap.prodMap_apply,map_sub,C.ht,C.tt i l]
  hr l x := by simp only [stepD_apply,LinearMap.prodMap_apply,map_sub,C.hr,C.tr]
  tt l m x := Prod.ext (C.tt l m x.1) (C.tt l m x.2)
  tr l m x := Prod.ext (C.tr l m x.1) (C.tr l m x.2)
  partition x := by
    apply Prod.ext
    · rw [Prod.fst_sum]; exact C.partition x.1
    · rw [Prod.snd_sum]; exact C.partition x.2
  ac k n hn j x hx dx := by
    obtain ⟨a,ha,ea⟩ := C.ac k n hn j _ hx.1 (congrArg Prod.fst dx)
    obtain ⟨b,hb,eb⟩ := C.ac (k-1) n hn j _ hx.2 (congrArg Prod.snd dx)
    exact ⟨(a,b),⟨ha,hb⟩,Prod.ext ea eb⟩
  fd k n hn := by
    rw [sec_prod]
    have := C.fd k n hn
    have := C.fd (k-1) n hn
    exact Module.Finite.equiv (Submodule.prodEquiv _ _).symm

private theorem step_rank (i : ι) (k n : ℤ) (hn : 0 ≤ n) :
    finrank ℂ (sections ((C.step i).W k n) (C.step i).δ) =
    finrank ℂ (sections (C.W k n) C.δ) + finrank ℂ (sections (C.W (k-1) n) C.δ) := by
  have := C.fd k n hn
  have := C.fd (k-1) n hn
  have eq : sections ((C.step i).W k n) (C.step i).δ =
      (sections (C.W k n) C.δ).prod (sections (C.W (k-1) n) C.δ) :=
    sec_prod (C.W k n) (C.W (k-1) n) C.δ
  rw [eq,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod]

private theorem killed_step (i : ι) : (C.step i).killed i := by
  refine ⟨(LinearMap.snd ℂ E E).prod 0,fun k n j x hx ↦ ⟨hx.2,zero_mem _⟩,?_,?_⟩
  · intro l x; apply Prod.ext; · rfl
    exact (map_zero (C.T l)).symm
  · intro x
    change (C.D x.2,C.T i x.2 - C.D 0) + (C.T i x.1 - C.D x.2,0) = (C.T i x.1,C.T i x.2)
    simp

private theorem killed_keep (i l : ι) (h : C.killed l) : (C.step i).killed l := by
  obtain ⟨H,mem,comm,hom⟩ := h
  refine ⟨H.prodMap (-H),fun k n j x hx ↦ ⟨mem _ _ _ _ hx.1,neg_mem (mem _ _ _ _ hx.2)⟩,?_,?_⟩
  · intro m x
    exact Prod.ext (comm m x.1) (show -H (C.T m x.2) = C.T m (-H x.2) by rw [comm,map_neg])
  · intro x
    refine Prod.ext (hom x.1) ?_
    change C.T i (H x.1) - C.D (-H x.2) + -H (C.T i x.1 - C.D x.2) = C.T l x.2
    rw [map_neg,map_sub,comm,← hom x.2]; abel

private theorem descent (s : Finset ι) (p : ℕ) (dvd : C.multiple p)
    (h : ∀ i ∉ s, C.killed i) : p ∣ finrank ℂ (sections (C.W 0 0) C.δ) := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty => exact C.finish dvd (fun i ↦ h i (by simp))
  | @insert i s _ ih =>
    have m : (C.step i).multiple p := by
      intro k n hn
      rw [C.step_rank i k n hn.le]; exact dvd_add (dvd _ _ hn) (dvd _ _ hn)
    have a := ih (C.step i) m (fun l hl ↦ by
      by_cases eq : l = i
      · exact eq.symm ▸ C.killed_step i
      exact C.killed_keep i l (h l (by simp [eq,hl])))
    rw [C.step_rank i 0 0 le_rfl] at a
    have e : sections (C.W (0-1) 0) C.δ = ⊥ := by
      unfold sections; rw [C.neg _ (by decide),bot_inf_eq]
    rw [e,finrank_bot,add_zero] at a; exact a

end Cube

/-- Descent of divisibility from all positive twists to twist zero. No Euler
characteristic formula, trace, or cohomology of a quotient is assumed. -/
theorem dvd_sections (W : ℤ → ℕ → Submodule ℂ E) (δ : E →ₗ[ℂ] E)
    (T R : ι → E →ₗ[ℂ] E)
    (vert : ∀ n j, ∀ x ∈ W n j, δ x ∈ W n (j+1)) (vv : ∀ x, δ (δ x) = 0)
    (twist : ∀ i n j, ∀ x ∈ W n j, T i x ∈ W (n+1) j)
    (div : ∀ i n j, ∀ x ∈ W n j, R i x ∈ W (n-1) j)
    (vt : ∀ i x, δ (T i x) = T i (δ x))
    (tt : ∀ i l x, T i (T l x) = T l (T i x))
    (tr : ∀ i l x, T i (R l x) = R l (T i x))
    (partition : ∀ x, ∑ i, R i (T i x) = x)
    (ac : ∀ n, 0 ≤ n → Acyclic (W n) δ)
    (fd : ∀ n, 0 ≤ n → FiniteDimensional ℂ (sections (W n) δ))
    {p : ℕ} (dvd : ∀ n, 0 < n → p ∣ finrank ℂ (sections (W n) δ)) :
    p ∣ finrank ℂ (sections (W 0) δ) := by
  let C : Cube ι E := {
    W := fun k n j ↦ if k = 0 then W n j else ⊥
    δ := δ, D := 0, T := T, R := R
    neg := fun _ h _ _ ↦ ite_eq_right h.ne
    bd := ⟨0,fun k hk _ _ ↦ ite_eq_right (by omega)⟩
    vert := by
      intro k n j x hx
      split_ifs at hx ⊢ with e
      · exact vert _ _ _ hx
      simp_all only [Submodule.mem_bot,map_zero]
    hor := by intros; exact zero_mem _
    twist := by
      intro i k n j x hx
      split_ifs at hx ⊢ with e
      · exact twist _ _ _ _ hx
      simp_all only [Submodule.mem_bot,map_zero]
    div := by
      intro i k n j x hx
      split_ifs at hx ⊢ with e
      · exact div _ _ _ _ hx
      simp_all only [Submodule.mem_bot,map_zero]
    vv := vv, hh := fun _ ↦ rfl, vh := fun _ ↦ map_zero δ
    vt := vt, ht := fun i _ ↦ (map_zero (T i)).symm, hr := fun i _ ↦ (map_zero (R i)).symm
    tt := tt, tr := tr, partition := partition
    ac := by
      intro k n hn
      by_cases e : k = 0
      · subst k; exact ac n hn
      intro j x hx _; simp [e] at hx; exact ⟨0,zero_mem _,(map_zero δ).trans hx.symm⟩
    fd := by
      intro k n hn
      by_cases e : k = 0
      · subst k; exact fd n hn
      have z : sections (fun j ↦ if k = 0 then W n j else ⊥) δ = ⊥ := by simp [sections,e]
      rw [z]; infer_instance }
  have m : C.multiple p := by
    intro k n hn
    by_cases e : k = 0
    · subst k; exact dvd n hn
    have z : sections (C.W k n) C.δ = ⊥ := by simp [C,sections,e]
    rw [z,finrank_bot]; exact dvd_zero _
  exact C.descent Finset.univ p m (fun i h ↦ (h (Finset.mem_univ i)).elim)

variable {B : Type}

/-- A finite chart cover acting on cochains, represented as functions on
points of the disjoint union of all ordered intersections in all degrees.
`a` picks one chart containing that intersection. The division axiom only
asks for closure under multiplication by its reciprocal on that summand.
Neither finite-dimensional cochains nor equivariance of the cover is needed. -/
structure Charts (ι B : Type) [DecidableEq ι] where
  W : ℤ → ℕ → Submodule ℂ (B → ℂ)
  δ : (B → ℂ) →ₗ[ℂ] (B → ℂ)
  f : ι → B → ℂ
  a : B → ι
  unit : ∀ b, f (a b) b ≠ 0
  vert : ∀ n j, ∀ x ∈ W n j, δ x ∈ W n (j+1)
  square : ∀ x, δ (δ x) = 0
  twist : ∀ i n j, ∀ x ∈ W n j, f i * x ∈ W (n+1) j
  divide : ∀ i n j, ∀ x ∈ W n j,
    (fun b ↦ if a b = i then (f i b)⁻¹ * x b else 0) ∈ W (n-1) j
  comm : ∀ i x, δ (f i * x) = f i * δ x

namespace Charts
variable [DecidableEq ι] (C : Charts ι B)

private def inv (i : ι) (b : B) : ℂ := if C.a b = i then (C.f i b)⁻¹ else 0

omit [Fintype ι] in
private theorem iterate (g : B → ℂ) (s : ℤ)
    (hg : ∀ n j, ∀ x ∈ C.W n j, g * x ∈ C.W (n+s) j) (m : ℕ) (n : ℤ) (j : ℕ)
    (x) (hx : x ∈ C.W n j) : g ^ m * x ∈ C.W (n+m*s) j := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_assoc,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact hg _ _ _ ih

/-- Structure-sheaf vanishing in twist zero and eventual Serre-type vanishing
suffice. We pass to a large power of each chart coordinate ourselves. -/
theorem dvd_zero_of_high (ac0 : Acyclic (C.W 0) C.δ)
    (fd0 : FiniteDimensional ℂ (sections (C.W 0) C.δ)) (p N : ℕ)
    (tail : ∀ n : ℕ, N ≤ n → Acyclic (C.W n) C.δ ∧
      FiniteDimensional ℂ (sections (C.W n) C.δ) ∧ p ∣ finrank ℂ (sections (C.W n) C.δ)) :
    p ∣ finrank ℂ (sections (C.W 0) C.δ) := by
  let m := N+1
  let W := fun n : ℤ ↦ C.W (n*m)
  let T (i) := LinearMap.mul ℂ (B → ℂ) ((C.f i)^m)
  let R (i) := LinearMap.mul ℂ (B → ℂ) ((C.inv i)^m)
  have high (n : ℤ) (hn : 0 < n) : Acyclic (W n) C.δ ∧
      FiniteDimensional ℂ (sections (W n) C.δ) ∧ p ∣ finrank ℂ (sections (W n) C.δ) := by
    have le : N ≤ n.toNat * m := by
      have := Nat.mul_le_mul_right m (show 1 ≤ n.toNat by omega); unfold m at *; omega
    have h := tail _ le
    rw [Nat.cast_mul,Int.toNat_of_nonneg hn.le] at h; exact h
  have eq : W 0 = C.W 0 := by simp [W]
  rw [← eq]
  apply dvd_sections W C.δ T R (fun _ ↦ C.vert _) C.square
  · intro i n j x hx
    unfold W; rw [add_mul,one_mul]
    have h := C.iterate (C.f i) 1 (C.twist i) m (n*m) j x hx
    rw [mul_one] at h; exact h
  · intro i n j x hx
    have hi : ∀ k j, ∀ y ∈ C.W k j, C.inv i * y ∈ C.W (k+ -1) j := by
      intro k l y hy
      have e : C.inv i * y = fun b ↦ if C.a b = i then (C.f i b)⁻¹ * y b else 0 := by
        ext b; simp [inv,ite_mul]
      rw [e,← sub_eq_add_neg]; exact C.divide i _ _ _ hy
    unfold W; rw [sub_mul,one_mul]
    have h := C.iterate (C.inv i) (-1) hi m (n*m) j x hx
    rw [mul_neg_one,← sub_eq_add_neg] at h; exact h
  · intro i x
    change C.δ (C.f i ^ m * x) = C.f i ^ m * C.δ x
    suffices ∀ k : ℕ, C.δ (C.f i ^ k * x) = C.f i ^ k * C.δ x from this m
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_assoc,C.comm,ih,mul_assoc]
  · exact fun i l x ↦ mul_left_comm _ _ _
  · exact fun i l x ↦ mul_left_comm _ _ _
  · intro x
    funext b
    rw [Finset.sum_apply,Finset.sum_eq_single (C.a b)]
    · change C.inv (C.a b) b ^ m * (C.f (C.a b) b ^ m * x b) = x b
      simp [inv,inv_mul_cancel_left₀ (pow_ne_zero m (C.unit b))]
    · intro i _ ne
      change C.inv i b ^ m * _ = 0
      rw [show C.inv i b = 0 from ite_eq_right (Ne.symm ne),zero_pow (Nat.succ_ne_zero N),zero_mul]
    · simp
  · intro n hn; rcases hn.eq_or_lt with rfl | pos
    · exact eq.symm ▸ ac0
    exact (high n pos).1
  · intro n hn; rcases hn.eq_or_lt with rfl | pos
    · rw [eq]; exact fd0
    exact (high n pos).2.1
  · exact fun n hn ↦ (high n hn).2.2

end Charts
end Vanishing

/-- Either use the Hilbert polynomial, or work directly with sections. In the
second case require only acyclicity at zero and in high twists, constants at
zero, and identification with the product spaces in high twists. -/
def OneTest {S : Type} (L : Submodule ℂ (S → ℂ)) : Prop :=
  (∃ (P : Polynomial ℚ) (N : ℕ), P.eval 0 = 1 ∧
    ∀ n ≥ N, P.eval (n : ℚ) = (finrank ℂ (L ^ n : Submodule ℂ (S → ℂ)) : ℚ)) ∨
  ∃ (r : ℕ) (B : Type) (C : Vanishing.Charts (Fin r) B) (N : ℕ),
    Vanishing.Acyclic (C.W 0) C.δ ∧ Nonempty (Vanishing.sections (C.W 0) C.δ ≃ₗ[ℂ] ℂ) ∧
    ∀ n ≥ N, Vanishing.Acyclic (C.W n) C.δ ∧
      Nonempty (Vanishing.sections (C.W n) C.δ ≃ₗ[ℂ] ↥(L ^ n : Submodule ℂ (S → ℂ)))

/-- In particular the cochain route needs no Hilbert polynomial or Lefschetz
formula; even the eventual congruence alone would contradict its vanishing data. -/
theorem OneTest.not_dvd_high {S : Type} {L : Submodule ℂ (S → ℂ)} (test : OneTest L)
    (fg : L.FG) (p : ℕ) [Fact p.Prime] :
    ¬ ∃ M : ℕ, ∀ n ≥ M, p ∣ finrank ℂ (L ^ n : Submodule ℂ (S → ℂ)) := by
  rintro ⟨M,hM⟩
  apply (Fact.out : p.Prime).not_dvd_one
  rcases test with ⟨P,N,one,hilb⟩ | ⟨r,B,C,N,ac0,⟨base⟩,high⟩
  · obtain ⟨z,hz⟩ := extrapolate p (P.natDegree + 1) (fun x ↦ P.eval x)
      (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)) (max N M) (by
        intro n hn
        obtain ⟨z,hz⟩ := hM n (by omega)
        exact ⟨z,by rw [hilb n (by omega),hz]; push_cast; rfl⟩) 0
    rw [Nat.cast_zero,one] at hz
    have hd : (p : ℤ) ∣ 1 := ⟨z,by exact_mod_cast hz⟩
    exact_mod_cast hd
  · have z := C.dvd_zero_of_high ac0 (Module.Finite.equiv base.symm) p (max M N) (by
      intro n hn
      obtain ⟨ac,⟨e⟩⟩ := high n (by omega)
      have : FiniteDimensional ℂ ↥(L ^ n : Submodule ℂ (S → ℂ)) := Module.Finite.iff_fg.mpr (fg.pow n)
      exact ⟨ac,Module.Finite.equiv e.symm,by rw [e.finrank_eq]; exact hM n (by omega)⟩)
    rw [base.finrank_eq,Module.finrank_self] at z; exact z

section Linearization
open private fourier eigen fourier_sum from SixKltPrime

variable (A : ℕ → Submodule ℂ R) [GradedAlgebra A] (σ : R →ₐ[ℂ] R) {ζ : ℂ}

/-- Refine the ordinary grading by the characters of the given operator. -/
private def split (ζ : ℂ) (i : ℕ × ZMod p) : Submodule ℂ R :=
  A i.1 ⊓ Module.End.eigenspace σ.toLinearMap (ζ ^ i.2.val)

private theorem mult (hz : IsPrimitiveRoot ζ p) :
    SetLike.GradedMonoid (split (p := p) A σ ζ) where
  one_mem := by
    refine ⟨SetLike.one_mem_graded A,Module.End.mem_eigenspace_iff.mpr ?_⟩
    change σ 1 = ζ ^ (0 : ZMod p).val • (1 : R)
    simp
  mul_mem := by
    rintro ⟨m,a⟩ ⟨n,b⟩ x y ⟨hx,hax⟩ ⟨hy,hby⟩
    refine ⟨SetLike.mul_mem_graded hx hy,Module.End.mem_eigenspace_iff.mpr ?_⟩
    have ex : σ x = ζ ^ a.val • x := Module.End.mem_eigenspace_iff.mp hax
    have ey : σ y = ζ ^ b.val • y := Module.End.mem_eigenspace_iff.mp hby
    change σ (x * y) = ζ ^ (a + b).val • (x * y)
    have e : ζ ^ (a+b).val = ζ ^ a.val * ζ ^ b.val := by
      rw [ZMod.val_add,← pow_add,show (a.val + b.val) % p =
        (a.val + b.val) % orderOf ζ by rw [← hz.eq_orderOf],pow_mod_orderOf]
    rw [map_mul,ex,ey,e,smul_mul_assoc,mul_smul_comm,mul_smul]

private theorem independent (hz : IsPrimitiveRoot ζ p) :
    iSupIndep (split (p := p) A σ ζ) := by
  let E := fun a : ZMod p ↦ Module.End.eigenspace σ.toLinearMap (ζ ^ a.val)
  have ind : iSupIndep E := (Module.End.eigenspaces_iSupIndep σ.toLinearMap).comp
    (f := fun a : ZMod p ↦ ζ ^ a.val) (fun a b e ↦
      ZMod.val_injective p (hz.pow_inj a.val_lt b.val_lt e))
  rintro ⟨n,a⟩
  apply Submodule.disjoint_def.mpr
  intro x hx hx'
  let T := ⨆ b, ⨆ (_ : b ≠ a), E b
  have le : (⨆ j, ⨆ (_ : j ≠ (n,a)), split A σ ζ j) ≤
      T.comap (GradedAlgebra.proj A n) := by
    refine iSup_le fun ⟨m,b⟩ ↦ iSup_le fun h y hy ↦ ?_
    rw [Submodule.mem_comap, GradedAlgebra.proj_apply]
    have hm : y ∈ A m := hy.1
    by_cases e : m = n
    · subst m
      rw [decompose_of_mem_same A hm]
      have ne : b ≠ a := fun be ↦ h (by rw [be])
      exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem ne hy.2)
    rw [decompose_of_mem_ne A hm e]; exact zero_mem T
  apply Submodule.disjoint_def.mp (ind a) x hx.2
  have hy := le hx'
  rw [Submodule.mem_comap,GradedAlgebra.proj_apply,decompose_of_mem_same A
    (show x ∈ A n from hx.1)] at hy
  exact hy

omit [GradedAlgebra A] in
private theorem span_eigen (hz : IsPrimitiveRoot ζ p)
    (pres : ∀ n, ∀ x ∈ A n, σ x ∈ A n) (per : ∀ x, σ^[p] x = x) (n : ℕ) :
    (⨆ a : ZMod p, split A σ ζ (n,a)) = A n := by
  let W := ⨆ a : ZMod p, split A σ ζ (n,a)
  have hp : p.Prime := Fact.out
  refine le_antisymm (iSup_le fun _ ↦ inf_le_left) ?_
  intro x hx
  have iter (k : ℕ) : σ.toRingHom^[k] x ∈ A n := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact pres _ _ ih
  apply (W.smul_mem_iff (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp
  rw [Algebra.smul_def,← fourier_sum (algebraMap ℂ R) σ.toRingHom hp hz.inv]
  apply Submodule.sum_mem
  intro j hj
  let y := fourier (algebraMap ℂ R) σ.toRingHom p (ζ⁻¹ ^ j) x
  refine Submodule.mem_iSup_of_mem (j : ZMod p) ⟨?_,Module.End.mem_eigenspace_iff.mpr ?_⟩
  · apply Submodule.sum_mem
    intro k _
    rw [← Algebra.smul_def]
    exact (A n).smul_mem _ (iter k)
  change σ y = ζ ^ (j : ZMod p).val • y
  have ey : (ζ⁻¹ ^ j) • σ y = y := by
    rw [Algebra.smul_def]
    exact eigen (algebraMap ℂ R) σ.toRingHom (σ.commutes) (n := p) per
      (by rw [← pow_mul,mul_comm,pow_mul,hz.inv.pow_eq_one,one_pow]) x
  rw [inv_pow] at ey
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj),← ey,
    smul_inv_smul₀ (pow_ne_zero j (hz.ne_zero hp.ne_zero)),ey]

private theorem internal (hz : IsPrimitiveRoot ζ p)
    (pres : ∀ n, ∀ x ∈ A n, σ x ∈ A n) (per : ∀ x, σ^[p] x = x) :
    DirectSum.IsInternal (split (p := p) A σ ζ) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨independent A σ hz, top_unique ?_⟩
  rw [← (DirectSum.Decomposition.isInternal A).submodule_iSup_eq_top]
  refine iSup_le fun n ↦ ?_
  rw [← span_eigen A σ hz pres per n]
  exact iSup_le fun a ↦ le_iSup _ (n,a)

/-- The ordinary homogeneous coordinate ring suffices. The automorphism acts
on functions by pullback. We construct the character grading rather than
assuming a decomposition or a formula for its character multiplicities. -/
theorem fixed_line [Algebra.FiniteType ℂ R]
    (gen : Algebra.adjoin ℂ (A 1 : Set R) = ⊤) (fd : ∀ n, FiniteDimensional ℂ (A n))
    (pres : ∀ n, ∀ x ∈ A n, σ x ∈ A n) (per : ∀ x, σ^[p] x = x)
    (nondiv : ¬ ∃ N : ℕ, ∀ n ≥ N, p ∣ finrank ℂ (A n)) :
    ∃ (f : R →ₐ[ℂ] ℂ) (c : ℂ), c ^ p = 1 ∧ (∃ x ∈ A 1, f x ≠ 0) ∧
      ∀ x ∈ A 1, f (σ x) = c * f x := by
  have hp : p.Prime := Fact.out
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑p)
  have hz : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  let B := split (p := p) A σ ζ
  have : SetLike.GradedMonoid B := mult A σ hz
  let _ : GradedAlgebra B := (internal A σ hz pres per).gradedAlgebra
  have span (n) : piece B n = A n := span_eigen A σ hz pres per n
  have genB : Algebra.adjoin ℂ {x | ∃ a : ZMod p, x ∈ B (1,a)} = ⊤ := by
    let C := Algebra.adjoin ℂ {x | ∃ a : ZMod p, x ∈ B (1,a)}
    have le : A 1 ≤ C.toSubmodule := by
      rw [← span 1]
      exact iSup_le fun a x hx ↦ Algebra.subset_adjoin ⟨a,hx⟩
    exact top_unique (gen ▸ (show Algebra.adjoin ℂ (A 1 : Set R) ≤ C from
      Algebra.adjoin_le fun _ hx ↦ le hx))
  have fdB (i) : FiniteDimensional ℂ (B i) := by
    have := fd i.1
    exact Submodule.finiteDimensional_of_le (show B i ≤ A i.1 from inf_le_left)
  have somePoint : ∃ f : Point B, Single B f := by
    by_contra! free
    obtain ⟨N,hN⟩ := dvd_high B genB fdB free
    exact nondiv ⟨N,fun n hn ↦ by rw [← span n]; exact hN n hn⟩
  obtain ⟨f,a,ha⟩ := somePoint
  obtain ⟨b,x,hx,nz⟩ := f.property
  refine ⟨f.val,ζ ^ a.val,by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow],
    ⟨x,hx.1,nz⟩,?_⟩
  intro y hy
  rw [← span 1] at hy
  refine Submodule.iSup_induction (fun b ↦ B (1,b))
    (motive := fun z ↦ f.val (σ z) = ζ ^ a.val * f.val z) hy ?_ (by simp) ?_
  · intro k z hz'
    have ev : σ z = ζ ^ k.val • z := Module.End.mem_eigenspace_iff.mp hz'.2
    rw [ev,map_smul,smul_eq_mul]
    by_cases e : k = a
    · rw [e]
    rw [ha k e _ hz',mul_zero,mul_zero]
  · intro v w hv hw
    rw [map_add,map_add,hv,hw,map_add,mul_add]

end Linearization

/-! Build the ring and its cyclic grading from a linear series of functions.
The numerical input below is on dimensions of spaces of products of functions,
not on any eigenspaces. The only closedness test is by polynomial equations. -/
section Series
variable {S : Type} (L : Submodule ℂ (S → ℂ))

/-- The affine image of the evaluation map is Zariski closed. We allow
redundant coordinates indexed by the whole finite-dimensional linear series. -/
def ClosedImage : Prop :=
  ∀ v : L → ℂ, (∀ H : MvPolynomial L ℂ,
    (∀ y : S, MvPolynomial.aeval (fun u : L ↦ u.val y) H = 0) →
    MvPolynomial.aeval v H = 0) → ∃ y : S, ∀ u : L, v u = u.val y

private abbrev ringOf := Algebra.adjoin ℂ (L : Set (S → ℂ))
private abbrev linearForms := L.comap (ringOf L).val.toLinearMap
private abbrev forms (n : ℕ) := linearForms L ^ n

private theorem map_forms (n : ℕ) :
    (forms L n).map (ringOf L).val.toLinearMap = L ^ n := by
  rw [forms,Submodule.map_pow,linearForms,Submodule.map_comap_eq_of_le]
  exact fun f hf ↦ ⟨⟨f,Algebra.subset_adjoin hf⟩,rfl⟩

private theorem generated : Algebra.adjoin ℂ (forms L 1 : Set (ringOf L)) = ⊤ := by
  rw [forms,pow_one]
  let C := Algebra.adjoin ℂ (linearForms L : Set (ringOf L))
  have le : ringOf L ≤ C.map (ringOf L).val := by
    apply Algebra.adjoin_le
    intro f hf
    exact ⟨⟨f,Algebra.subset_adjoin hf⟩,Algebra.subset_adjoin
      (show (⟨f,Algebra.subset_adjoin hf⟩ : ringOf L) ∈ linearForms L from hf),rfl⟩
  refine top_unique fun f _ ↦ ?_
  obtain ⟨u,hu,eq⟩ := le f.property
  exact (show u = f from Subtype.ext eq) ▸ hu

private theorem span_forms : (⨆ n, forms L n) = ⊤ := by
  let T := ⨆ n, forms L n
  have prod : T * T ≤ T := by
    unfold T
    rw [Submodule.iSup_mul]
    refine iSup_le fun i ↦ ?_
    rw [Submodule.mul_iSup]
    refine iSup_le fun j ↦ ?_
    rw [forms,forms,← pow_add]
    exact le_iSup (forms L) (i+j)
  refine top_unique fun f htop ↦ ?_
  clear htop
  have hf : f ∈ Algebra.adjoin ℂ (forms L 1 : Set (ringOf L)) := by rw [generated]; trivial
  induction hf using Algebra.adjoin_induction with
  | mem g hg => exact Submodule.mem_iSup_of_mem 1 hg
  | algebraMap c =>
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [forms,pow_zero]; exact Submodule.mem_one.mpr ⟨c,rfl⟩
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact prod (Submodule.mul_mem_mul hf hg)

private def pull (t : S → S) (ht : ∀ f ∈ L, f ∘ t ∈ L) : ringOf L →ₐ[ℂ] ringOf L :=
  let e : (S → ℂ) →ₐ[ℂ] (S → ℂ) := AlgHom.pi (fun y ↦ Pi.evalAlgHom ℂ _ (t y))
  (e.comp (ringOf L).val).codRestrict (ringOf L) (by
    have le : ringOf L ≤ (ringOf L).comap e :=
      Algebra.adjoin_le fun f hf ↦ Algebra.subset_adjoin (ht f hf)
    exact fun f ↦ le f.property)

private theorem pull_preserves (t : S → S) (ht : ∀ f ∈ L, f ∘ t ∈ L) (n : ℕ) :
    ∀ x ∈ forms L n, pull L t ht x ∈ forms L n := by
  have le : (linearForms L).map (pull L t ht).toLinearMap ≤ linearForms L := by
    rintro _ ⟨x,hx,rfl⟩; exact ht x.val hx
  apply (Submodule.map_le_iff_le_comap (f := (pull L t ht).toLinearMap) (p := forms L n) (q := forms L n)).mp
  rw [forms,Submodule.map_pow]
  exact pow_le_pow_left' le _

private theorem graded_forms (r : S → S) (hr : ∀ f ∈ L, f ∘ r = (2 : ℂ) • f) :
    DirectSum.IsInternal (forms L) := by
  have stableR : ∀ f ∈ L, f ∘ r ∈ L := fun f hf ↦ (hr f hf).symm ▸ L.smul_mem _ hf
  let s := pull L r stableR
  have inj : Function.Injective (fun n : ℕ ↦ (2 : ℂ)^n) := by
    intro a b h
    apply (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    exact Complex.ofReal_injective (by simpa using h)
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_,span_forms L⟩
  apply ((Module.End.eigenspaces_iSupIndep s.toLinearMap).comp inj).mono
  intro n x hx
  apply Module.End.mem_eigenspace_iff.mpr
  change s x = (2 : ℂ)^n • x
  induction n generalizing x with
  | zero =>
    rw [forms,pow_zero] at hx
    obtain ⟨z,rfl⟩ := Submodule.mem_one.mp hx
    rw [pow_zero,one_smul,s.commutes]
  | succ n ih =>
    rw [forms,pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun v ↦ s v = (2 : ℂ)^(n+1) • v) hx ?_ ?_
    · intro u hu v hv
      have hv' : s v = (2 : ℂ) • v := Subtype.ext (hr v.val hv)
      rw [map_mul,ih hu,hv',pow_succ,mul_smul,smul_mul_assoc,mul_smul_comm]
    · intro u v hu hv; rw [map_add,hu,hv,smul_add]

private def coord (f : L) : ringOf L := ⟨f.val,Algebra.subset_adjoin f.property⟩

private theorem realize (cl : ClosedImage L) (f : ringOf L →ₐ[ℂ] ℂ) :
    ∃ y : S, ∀ v : L, f (coord L v) = v.val y := by
  let e := MvPolynomial.aeval (R := ℂ) (coord L)
  have natural (g : ringOf L →ₐ[ℂ] ℂ) :
      g.comp e = MvPolynomial.aeval (fun v ↦ g (coord L v)) := by
    apply MvPolynomial.algHom_ext
    intro v; simp [e]
  apply cl
  intro H hH
  have ez : e H = 0 := by
    apply Subtype.ext
    funext y
    let g := (Pi.evalAlgHom ℂ (fun _ : S ↦ ℂ) y).comp (ringOf L).val
    change g (e H) = 0
    rw [← AlgHom.comp_apply,natural]
    exact hH y
  rw [← natural,AlgHom.comp_apply,ez,map_zero]

/-- Construct the fixed ray directly on a closed cone of evaluations. This
requires neither an action on an auxiliary ring nor a choice of its grading. -/
theorem fixed_ray (fg : L.FG) (cl : ClosedImage L)
    (r : S → S) (hr : ∀ f ∈ L, f ∘ r = (2 : ℂ) • f)
    (d : S → S) (hd : ∀ f ∈ L, f ∘ d ∈ L) (per : ∀ y, d^[p] y = y)
    (test : OneTest L) :
    ∃ (y : S) (c : ℂ), c ^ p = 1 ∧ (∃ f ∈ L, f y ≠ 0) ∧ ∀ f ∈ L, f (d y) = c * f y := by
  have ft : Algebra.FiniteType ℂ (ringOf L) := by
    refine ⟨(ringOf L).fg_top.mpr ?_⟩
    obtain ⟨s,hs⟩ := fg
    change (Algebra.adjoin ℂ (L : Set (S → ℂ))).FG
    rw [← hs,Algebra.adjoin_span]
    exact Subalgebra.fg_adjoin_finset _
  let _ : GradedAlgebra (forms L) := (graded_forms L r hr).gradedAlgebra
  have fd (n : ℕ) : FiniteDimensional ℂ (forms L n) := by
    apply Module.Finite.iff_fg.mpr
    apply Submodule.fg_of_fg_map_injective (ringOf L).val.toLinearMap Subtype.val_injective
    rw [map_forms]; exact fg.pow n
  have dim (n : ℕ) : finrank ℂ (forms L n) = finrank ℂ (L ^ n : Submodule ℂ (S → ℂ)) := by
    rw [← map_forms]
    exact (Submodule.finrank_map_subtype_eq (ringOf L).toSubmodule (forms L n)).symm
  have cycle (x : ringOf L) : (pull L d hd)^[p] x = x := by
    apply Subtype.ext
    funext y
    have iter (n : ℕ) (z : S) : ((pull L d hd)^[n] x).val z = x.val (d^[n] z) := by
      induction n generalizing z with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply d]; exact ih (d z)
    rw [iter,per]
  obtain ⟨f,c,cp,⟨x,hx,nz⟩,eig⟩ := fixed_line (forms L) (pull L d hd) (generated L) fd
    (pull_preserves L d hd) cycle (by
      rintro ⟨N,hN⟩
      exact test.not_dvd_high fg p ⟨N,fun n hn ↦ by rw [← dim]; exact hN n hn⟩)
  obtain ⟨y,hy⟩ := realize L cl f
  rw [forms,pow_one] at hx eig
  refine ⟨y,c,cp,⟨x.val,hx,?_⟩,?_⟩
  · exact fun h ↦ nz ((hy ⟨x.val,hx⟩).trans h)
  intro v hv
  exact (hy ⟨v ∘ d,hd v hv⟩).symm.trans ((eig (coord L ⟨v,hv⟩) hv).trans
    (congrArg (c * ·) (hy ⟨v,hv⟩)))

end Series

section Projective
variable {S : Type}

/-- A concrete numerical/geometric test on a linear series on `S`. Trivialize
the lines set-theoretically, so a lifted point is `(s,z)`. Equations cut out
the image including its vertex, and linear forms separate projective points.
The numerical test can instead be proved by vanishing on charts. -/
def ProjectiveOne (d : S → S) : Prop :=
  ∃ L : Submodule ℂ (S × ℂ → ℂ), L.FG ∧ ClosedImage L ∧
    (∀ f ∈ L, ∀ s z, f (s,z) = z * f (s,1)) ∧
    (∀ s t : S, ∀ c : ℂ, c ≠ 0 → (∀ f ∈ L, f (t,1) = c * f (s,1)) → t = s) ∧
    (∀ f ∈ L, f ∘ (fun y ↦ (d y.1,y.2)) ∈ L) ∧
    OneTest L

/-- Prime period is on the original points, not on a chosen lift of a
projective automorphism to a coordinate ring. -/
theorem fixed_point (d : S → S) (per : ∀ s, d^[p] s = s) (model : ProjectiveOne d) :
    ∃ s : S, d s = s := by
  obtain ⟨L,fg,cl,lin,sep,stableL,test⟩ := model
  let r : S × ℂ → S × ℂ := fun y ↦ (y.1,2*y.2)
  let D : S × ℂ → S × ℂ := fun y ↦ (d y.1,y.2)
  have hr (f) (hf : f ∈ L) : f ∘ r = (2 : ℂ) • f := by
    funext ⟨s,z⟩
    change f (s,2*z) = 2 * f (s,z)
    rw [lin f hf,lin f hf s z,mul_assoc]
  have cycle (y : S × ℂ) : D^[p] y = y := by
    have iter (n : ℕ) : D^[n] y = (d^[n] y.1,y.2) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    rw [iter,per]
  obtain ⟨⟨s,z⟩,c,cp,⟨f,hf,nz⟩,eq⟩ := fixed_ray L fg cl r hr D stableL cycle test
  have hz : z ≠ 0 := fun e ↦ nz (by rw [lin f hf,e,zero_mul])
  have hc : c ≠ 0 := fun e ↦ zero_ne_one ((zero_pow (Fact.out : p.Prime).ne_zero).symm.trans
    (e ▸ cp))
  refine ⟨s,sep s (d s) c hc fun v hv ↦ mul_left_cancel₀ hz ?_⟩
  have e : v (d s,z) = c * v (s,z) := eq v hv
  rw [lin v hv,lin v hv s z,mul_left_comm c] at e
  exact e

/-- A prime-period symmetry of an actual scheme fibre acts on its complex points. -/
def onFibre {B T : Scheme.{0}} (u : B ⟶ T) (t : T.pt ℂ) (d : End B)
    (pres : ∀ z : B.pt ℂ, u.pt z = t → u.pt (d.pt z) = t) :
    {z : B.pt ℂ // u.pt z = t} → {z : B.pt ℂ // u.pt z = t} :=
  fun z ↦ ⟨d.pt z.val,pres z.val z.property⟩

/-- No embedding-dimension bound on the finite branch is used here. -/
theorem fixed_on_fibre {B T : Scheme.{0}} (u : B ⟶ T) (t : T.pt ℂ) (d : End B)
    (pow : d ^ p = 1) (pres : ∀ z : B.pt ℂ, u.pt z = t → u.pt (d.pt z) = t)
    (model : ProjectiveOne (onFibre u t d pres)) :
    ∃ z : B.pt ℂ, u.pt z = t ∧ d.pt z = z := by
  let a := onFibre u t d pres
  have per (s) : a^[p] s = s := by
    have iter (n : ℕ) : (a^[n] s).val = (d ^ n).pt s.val := by
      induction n with
      | zero => exact Scheme.pt.ext (Category.comp_id _).symm
      | succ n ih =>
        rw [Function.iterate_succ_apply',pow_succ',End.mul_def,Scheme.pt.pt_comp,← ih]; rfl
    apply Subtype.ext
    rw [iter,pow]; exact Scheme.pt.ext (Category.comp_id _)
  obtain ⟨z,hz⟩ := fixed_point a per model
  exact ⟨z.val,z.property,congrArg Subtype.val hz⟩

end Projective

#print axioms Vanishing.dvd_sections
#print axioms Vanishing.Charts.dvd_zero_of_high
#print axioms OneTest.not_dvd_high
#print axioms equal_weights
#print axioms dvd_high
#print axioms dvd_constant
#print axioms exists_single
#print axioms fixed_line
#print axioms fixed_ray
#print axioms fixed_point
#print axioms fixed_on_fibre

end Positive.TheoremSix.KltFixed.Cone

namespace Positive.TheoremSix.KltFixed
open KltGerm KltPrime
open Topology Filter CategoryTheory.Limits KltTopology Positive.PathGeneration
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open private same_branch ramified_fixed from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Exceptional
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- Retain the prime order of the *upstairs* deck operator. The obstruction
requires a large singular ramified nonquotient branch where the projective
linear-series test fails on the fibre of the map **to** the normalization. -/
theorem projective_obstruction_of_prime (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (n : ℕ) (hn : n.Prime) (div : n ∣ Nat.card (mon h
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (d : End A)
      (t : (e ≫ p).fromNormalization.An x.val)
      (pres : ∀ z : A.pt ℂ, (e ≫ p).toNormalization.pt z = t.val →
        (e ≫ p).toNormalization.pt (d.pt z) = t.val),
      Etale e ∧ ConnectedSpace A ∧ d ≫ e = e ∧ orderOf d = n ∧
      ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) ∧
      ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) ∧
      ¬ QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support) ∧
      1 < fibreEDim ((e ≫ p).fromNormalization.mapOs t.val.support) ∧
      ¬ Cone.ProjectiveOne (Cone.onFibre (e ≫ p).toNormalization t.val d pres) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  let S := p.an hp.over ⁻¹' {x}
  have constF (u v : S) : period (p.an hp.over u.val) = period (p.an hp.over v.val) :=
    congrArg period ((show p.an hp.over u.val = x from u.property).trans
      (show p.an hp.over v.val = x from v.property).symm)
  obtain ⟨A,e,d,z,w,hf,he,hconn,de,dord,free,path,dz⟩ := prime_detector (Y := Y)
    (F := period ∘ p.an hp.over) h S a constF n hn div
  let g := e.hom ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have ge : g ≫ π = A.π := by unfold g; rw [Category.assoc,hp.over]; exact e.over
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have fin : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have ur : u ≫ r = g := g.toNormalization_fromNormalization
  have dn : d ^ n = 1 := dord ▸ pow_orderOf_eq_one d
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de]) n dn
  have fibre (y : ↥(e.pt ⁻¹' S)) : (u ≫ r).pt y.val.val = x.val := by
    rw [ur]; exact congrArg Subtype.val (show p.an hp.over (e.pt y.val) = x from y.property)
  have eq := same_branch x u r (fun y : ↥(e.pt ⁻¹' S) ↦ y.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) fibre path
  let t : r.An x.val := ⟨u.pt z.val.val,fibre z⟩
  have fix : D.pt t.val = t.val := by
    change D.pt (u.pt z.val.val) = _
    rw [← Scheme.pt.pt_comp,show u ≫ D = d ≫ u from comm,Scheme.pt.pt_comp,dz]; exact eq.symm
  have pres (b : A.X.pt ℂ) (hb : u.pt b = t.val) : u.pt (d.pt b) = t.val := by
    rw [← Scheme.pt.pt_comp,← comm,Scheme.pt.pt_comp,hb,fix]
  have bad : ¬ ∃ b : A.X.pt ℂ, u.pt b = t.val ∧ d.pt b = b := by
    rintro ⟨b,hb,db⟩
    have bg : g.pt b = x.val := by rw [← ur,Scheme.pt.pt_comp,hb]; exact t.property
    exact free ⟨b,by rw [← ge,Scheme.pt.pt_comp,bg]; exact x.property⟩ db
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  refine ⟨A.X,e.hom,hf,d,t,pres,he,hconn,de,dord,?_,?_,?_,lt_of_not_ge ?_,?_⟩
  · have ez : e.hom.pt z.val.val = e.hom.pt w.val.val := by
      rw [← dz,← Scheme.pt.pt_comp,de]
    let b (y : A.ratPt) : (e.hom ≫ P.π).An s₀ := ⟨y.val,by rw [e.over]; exact y.property⟩
    exact ramified_fixed hp hd e.hom (b z.val) (b w.val)
      (fun hzw ↦ free z.val (dz.trans hzw.symm)) ez eq
  · exact fun reg ↦ bad (fixed_of_regular_generalization hp hd e.hom d D comm base hn pow
      t.val ht t.val fix (specializes_refl _) reg)
  · intro chart
    have sq := (IsPullback.of_hasPullback e.hom P.j).paste_vert hp.isPullback
    have : IsFinite (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
    exact bad (fixed_of_trait g d D comm base t.val
      (invariantTrait_of_normalization hp hd e.hom x D t base fix hn pow chart))
  · exact fun small ↦ bad (fixed_of_small_fibre hp hd e.hom d D comm base hn pow t.val ht fix small)
  · have : Fact n.Prime := ⟨hn⟩
    exact fun model ↦ bad (Cone.fixed_on_fibre u t.val d dn pres model)

/-- Only the residual branches of deck covers have to be checked. In
particular the inequality is a *guard* on the test, not an upper bound on
the embedding dimensions of the finite fibres. `ProjectiveOne` concerns the
other morphism, from the smooth cover to its relative normalization. -/
def ProjectiveAt (hp : P.Resolves i π p) (x : π.An s₀) : Prop :=
  letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
  ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e], Etale e → ConnectedSpace A →
    ∀ d : End A, d ≫ e = e → (orderOf d).Prime →
    ∀ (t : (e ≫ p).fromNormalization.An x.val)
      (pres : ∀ z : A.pt ℂ, (e ≫ p).toNormalization.pt z = t.val →
        (e ≫ p).toNormalization.pt (d.pt z) = t.val),
      ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
      ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) →
      ¬ QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support) →
      1 < fibreEDim ((e ≫ p).fromNormalization.mapOs t.val.support) →
      Cone.ProjectiveOne (Cone.onFibre (e ≫ p).toNormalization t.val d pres)

/-- No connectedness assumption on the resolution fibre at this step. -/
theorem mon_card_one_of_projective (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (test : ProjectiveAt hp x) :
    Nat.card (mon h (⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range = 1 := by
  by_contra bad
  obtain ⟨n,hn,div⟩ := Nat.exists_prime_and_dvd bad
  obtain ⟨A,e,hf,d,t,pres,he,hc,de,ord,ram,sing,nq,large,fail⟩ :=
    projective_obstruction_of_prime hp hd h x a n hn div
  exact fail (test A e he hc d de (ord.symm ▸ hn) t pres ram sing nq large)

/-- The comparison needed by the horizontal germ covering. -/
theorem componentFixed_of_projective (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (test : ∀ x ∉ locus i π s₀, ProjectiveAt hp x) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,ha⟩ := (hc x).nonempty
  exact ⟨⟨a,ha⟩,mon_card_one_of_projective hp hd h x ⟨a,ha⟩ (test x hx)⟩

end Exceptional

section Atlas
open Positive.ResolutionArrows Positive.Active Bridge434.Cech
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}

/-- The normal affine application recovers connectedness internally. The
remaining geometric input is `ProjectiveAt`, not a klt comparison axiom. -/
theorem representatives_of_projective [IsAffine R.U] (h : Original J period)
    (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (hn : ∀ y : J.reduced.obj.X, IsDomain (J.reduced.obj.X.Os y) ∧
      IsIntegrallyClosed (J.reduced.obj.X.Os y))
    (test : ∀ x ∉ locus i J.reduced.obj.π s₀, ProjectiveAt hp x) :
    ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,he,hr⟩ := SliceEvaluation.removal J.reduced hi hd hn
  have hc := resolution_connected hp hd he.embed.continuous hr
  have hfix := componentFixed_of_projective hp hd hc hl test
  exact representatives h (atlasLifts_of_componentFixed hp hd hc h.reduction.finite hl hfix)
    (tests_of_removable he (analytic_resolution hp s₀ hd).2.1 hr)

end Atlas

#print axioms projective_obstruction_of_prime
#print axioms mon_card_one_of_projective
#print axioms componentFixed_of_projective
#print axioms representatives_of_projective

end Positive.TheoremSix.KltFixed
