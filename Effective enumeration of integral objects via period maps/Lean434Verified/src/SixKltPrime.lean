import SixKltGerm

/-!
# §6.1. Equivariant slices at prime-order fixed points

The open may miss whole divisors through the point. In a regular local ring
we cut by eigenparameters, perturbing each cut so it does not swallow a
prescribed nonzero function. No linearizing coordinates, invariant curve or
fixed point on a modification are part of the input.
-/

noncomputable section
open Set AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

namespace Positive.TheoremSix.KltPrime
open KltGerm

section Fourier
variable {R : Type} [CommRing R] {n : ℕ}

private def fourier (s : ℂ →+* R) (σ : R →+* R) (n : ℕ) (a : ℂ) (x : R) : R :=
  ∑ k ∈ Finset.range n, s (a ^ k) * σ^[k] x

private theorem eigen (s : ℂ →+* R) (σ : R →+* R) (hs : ∀ z, σ (s z) = s z)
    (hσ : ∀ y, σ^[n] y = y) {a : ℂ} (ha : a ^ n = 1) (x : R) :
    s a * σ (fourier s σ n a x) = fourier s σ n a x := by
  let f (k : ℕ) := s (a ^ k) * σ^[k] x
  have top : f n = f 0 := by unfold f; rw [ha,hσ]; simp
  have step (k : ℕ) : s a * σ (f k) = f (k+1) := by
    simp only [f,map_mul,hs,Function.iterate_succ_apply',pow_succ',mul_assoc]
  change s a * σ (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range n, f k
  rw [map_sum,Finset.mul_sum]
  simp_rw [step]
  exact add_right_cancel ((Finset.sum_range_succ' f n).symm.trans
    ((Finset.sum_range_succ f n).trans (by rw [top])))

private theorem fourier_sum (s : ℂ →+* R) (σ : R →+* R) (hn : n.Prime)
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ n) (x : R) :
    ∑ j ∈ Finset.range n, fourier s σ n (ζ ^ j) x = s (n : ℂ) * x := by
  unfold fourier
  rw [Finset.sum_comm,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn.pos)]
  · simp
  intro k hk hk0
  have ck := (hn.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) (Finset.mem_range.mp hk))).symm
  have E (j : ℕ) : (ζ ^ j) ^ k = (ζ ^ k) ^ j := by rw [← pow_mul,← pow_mul,mul_comm]
  simp_rw [E]
  rw [← Finset.sum_mul,← map_sum,(hz.pow_of_coprime k ck).geom_sum_eq_zero hn.one_lt,
    map_zero,zero_mul]

/-- Choose a weight vector outside a specified ideal, not merely nonzero. -/
private theorem eigen_outside [IsLocalRing R] (s : ℂ →+* R) (σ : R →+* R)
    (hs : ∀ z, σ (s z) = s z) (hσ : ∀ y, σ^[n] y = y) (hn : n.Prime)
    (hm : ∀ y ∈ maximalIdeal R, σ y ∈ maximalIdeal R)
    (J : Ideal R) {x : R} (hx : x ∈ maximalIdeal R) (hx' : x ∉ J) :
    ∃ (u : R) (a : ℂ), u ∈ maximalIdeal R ∧ u ∉ J ∧ a ^ n = 1 ∧ s a * σ u = u := by
  let ζ := Complex.exp (2 * ↑Real.pi * Complex.I / ↑n)
  have hz : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne_zero
  have it (k : ℕ) : σ^[k] x ∈ maximalIdeal R := by
    induction k with
    | zero => exact hx
    | succ k ih => rw [Function.iterate_succ_apply']; exact hm _ ih
  by_contra fail
  have every (j : ℕ) : fourier s σ n (ζ ^ j) x ∈ J := by
    by_contra bad
    have hj : (ζ ^ j) ^ n = 1 := by rw [← pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    exact fail ⟨_,_,Ideal.sum_mem _ (fun k _ ↦ Ideal.mul_mem_left _ _ (it k)),bad,hj,
      eigen s σ hs hσ hj x⟩
  have mem : s (n : ℂ) * x ∈ J := by
    rw [← fourier_sum s σ hn hz x]; exact Ideal.sum_mem _ fun j _ ↦ every j
  have unit := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne_zero : (n : ℂ) ≠ 0)).map s
  apply hx'
  simpa only [← mul_assoc,unit.val_inv_mul,one_mul] using J.mul_mem_left (↑(unit.unit⁻¹) : R) mem

end Fourier

section Avoidance
variable {R : Type} [CommRing R]

private theorem eventually_avoids [IsDomain R] [IsNoetherianRing R] (p : ℕ → R)
    (hp : ∀ k, Prime (p k)) (sep : ∀ k l, k < l → ¬ p k ∣ p l) (f : R) :
    f ≠ 0 → ∃ k, ∀ l ≥ k, ¬ p l ∣ f := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h ↦ (h rfl).elim
  | unit a ha => exact fun _ ↦ ⟨0,fun l _ h ↦ (hp l).not_isUnit (isUnit_of_dvd_unit h ha)⟩
  | mul a b ha hb ih =>
    intro _
    obtain ⟨k,hk⟩ := ih ha
    by_cases H : ∃ j, p j ∣ b
    · obtain ⟨j,hj⟩ := H
      refine ⟨max k (j+1),fun l hl h ↦ ?_⟩
      have d := ((hp l).dvd_or_dvd h).resolve_right (hk l (le_trans (le_max_left ..) hl))
      exact sep j l (le_trans (le_max_right ..) hl)
        (hj.trans ((hp l).irreducible.associated_of_dvd hb d).symm.dvd)
    · exact ⟨k,fun l hl h ↦ H ⟨l,((hp l).dvd_or_dvd h).resolve_right (hk l hl)⟩⟩

variable [IsRegularLocalRing R] {n : ℕ}

private theorem prime_parameter {x : R} (h : x ∈ maximalIdeal R) (h' : x ∉ maximalIdeal R ^ 2) :
    Prime x := by
  have := IsRegularLocalRing.quotient_singleton h h'
  exact (Ideal.span_singleton_prime (show x ≠ 0 from fun hx ↦ h' (hx ▸ Ideal.zero_mem _))).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (IsRegularLocalRing.isDomain _))

private theorem perturb (s : ℂ →+* R) (σ : R →+* R) (hn : n.Prime) {f u v : R} (hf : f ≠ 0)
    (hu : u ∈ maximalIdeal R) (hu' : u ∉ maximalIdeal R ^ 2)
    (hv : v ∈ maximalIdeal R) (hvu : ¬ u ∣ v) {a b : ℂ}
    (hb : b ^ n = 1) (eu : s a * σ u = u) (ev : s b * σ v = v) (j : ℕ) (hj : b ^ j = a) :
    ∃ (w : R) (c : ℂ), w ∈ maximalIdeal R ∧ w ∉ maximalIdeal R ^ 2 ∧ ¬ w ∣ f ∧
      c ^ n = 1 ∧ s c * σ w = w := by
  have := IsRegularLocalRing.isDomain R
  let e (k : ℕ) := j + n * (k+2)
  have ge (k : ℕ) : 2 ≤ e k := by
    have h := Nat.le_mul_of_pos_left (k+2) hn.pos
    unfold e; omega
  have lt (k l : ℕ) (h : k < l) : e k < e l := by
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h 2) hn.pos) j
  let p (k : ℕ) := u + v ^ e k
  have v2 (k : ℕ) : v ^ e k ∈ maximalIdeal R ^ 2 :=
    Ideal.pow_le_pow_right (ge k) (Ideal.pow_mem_pow hv _)
  have pm (k : ℕ) : p k ∈ maximalIdeal R :=
    Ideal.add_mem _ hu (Ideal.pow_le_self (by decide : 2 ≠ 0) (v2 k))
  have pm' (k : ℕ) : p k ∉ maximalIdeal R ^ 2 := by
    intro h
    exact hu' (by simpa [p] using Ideal.sub_mem _ h (v2 k))
  have hp (k : ℕ) := prime_parameter (pm k) (pm' k)
  have sep (k l : ℕ) (h : k < l) (d : p k ∣ p l) : False := by
    have eq : p k - p l = v ^ e k * (1 - v ^ (e l - e k)) := by
      rw [mul_sub,mul_one,← pow_add,Nat.add_sub_of_le (lt k l h).le]; simp [p]
    have dd := dvd_sub (dvd_refl (p k)) d
    rw [eq] at dd
    have unit := isUnit_one_sub_self_of_mem_nonunits (v ^ (e l - e k))
      ((mem_maximalIdeal _).mp (Ideal.pow_mem_of_mem _ hv _ (Nat.sub_pos_of_lt (lt k l h))))
    have dv := (hp k).dvd_of_dvd_pow (((hp k).dvd_or_dvd dd).resolve_right
      (fun h' ↦ (hp k).not_isUnit (isUnit_of_dvd_unit h' unit)))
    have du : p k ∣ u := by
      simpa [p] using dvd_sub (dvd_refl (p k)) (dvd_pow dv (by have := ge k; omega : e k ≠ 0))
    exact hvu (((hp k).irreducible.associated_of_dvd (prime_parameter hu hu').irreducible du).symm.dvd.trans dv)
  obtain ⟨k,hk⟩ := eventually_avoids p hp sep f hf
  refine ⟨p k,a,pm k,pm' k,hk k le_rfl,?_,?_⟩
  · rw [← hj,← pow_mul,mul_comm,pow_mul,hb,one_pow]
  have be : b ^ e k = a := by rw [show e k = j + n * (k+2) from rfl,pow_add,pow_mul,hb,one_pow,mul_one,hj]
  unfold p
  rw [map_add,mul_add,eu,map_pow,← be,map_pow,← mul_pow,ev]

end Avoidance

section Cut
variable {R : Type} [CommRing R] [IsRegularLocalRing R] {n : ℕ}

/-- In dimension at least two, a prime cyclic action preserves a regular
hypersurface on which a chosen nonzero element remains nonzero. -/
theorem avoiding_eigenparameter (s : ℂ →+* R) (σ : R →+* R)
    (hs : ∀ z, σ (s z) = s z) (hσ : ∀ y, σ^[n] y = y) (hn : n.Prime)
    (hm : ∀ y ∈ maximalIdeal R, σ y ∈ maximalIdeal R) (hd : 1 < embeddingDim R)
    {f : R} (hf : f ≠ 0) :
    ∃ (w : R) (c : ℂ), w ∈ maximalIdeal R ∧ w ∉ maximalIdeal R ^ 2 ∧ ¬ w ∣ f ∧
      c ^ n = 1 ∧ s c * σ w = w := by
  have := IsRegularLocalRing.isDomain R
  have nfield : ¬ IsField R := fun h ↦ by have := (embeddingDim_eq_zero_iff R).mpr h; omega
  obtain ⟨x,hx,hx',_⟩ := IsRegularLocalRing.exists_parameter R nfield
  obtain ⟨u,a,hu,hu',ha,eu⟩ := eigen_outside s σ hs hσ hn hm _ hx hx'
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
  obtain ⟨v,b,hv,hv',hb,ev⟩ := eigen_outside s σ hs hσ hn hm J mz hy'
  have m2 : maximalIdeal R ^ 2 ≤ J := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap q).symm.le) 2
  have v2 : v ∉ maximalIdeal R ^ 2 := fun h ↦ hv' (m2 h)
  have vu : ¬ u ∣ v := by
    intro h
    have zero : q v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
    exact hv' (show q v ∈ maximalIdeal Q ^ 2 by rw [zero]; exact Ideal.zero_mem _)
  have : NeZero n := ⟨hn.ne_zero⟩
  by_cases b1 : b = 1
  · have uv : ¬ v ∣ u := fun h ↦ vu (((prime_parameter hv v2).irreducible.associated_of_dvd
      (prime_parameter hu hu').irreducible h).symm.dvd)
    exact perturb s σ hn hf hv v2 hu uv ha ev eu 0 (by rw [pow_zero,b1])
  · have root := isPrimitiveRoot_of_mem_nthRootsFinset hn
      ((Polynomial.mem_nthRootsFinset hn.pos _).mpr hb) b1
    obtain ⟨j,_,hj⟩ := root.eq_pow_of_pow_eq_one ha
    exact perturb s σ hn hf hu hu' hv vu hb eu ev j hj

end Cut

section Slicing
variable {n : ℕ}

/-- An equivariant local quotient which is a Noetherian valuation domain
(possibly a field) and does not kill `f`. The period is only required to
divide the prime: on a slice the induced action can be trivial. -/
theorem valuation_slice {R : Type} [CommRing R] [IsRegularLocalRing R]
    (s : ℂ →+* R) (e : R →+* ℂ) (σ : R →+* R) (he : ∀ z, e (s z) = z)
    (hs : ∀ z, σ (s z) = s z) (hfix : ∀ y, e (σ y) = e y)
    (hσ : ∀ y, σ^[n] y = y) (hn : n.Prime) {f : R} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : R →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      Function.Surjective q ∧ q f ≠ 0 ∧ a.comp q = e ∧ τ.comp q = q.comp σ ∧
      a.comp τ = a ∧ ∀ y, τ^[n] y = y := by
  let d := embeddingDim R
  have bound : embeddingDim R ≤ d := le_rfl
  clear_value d
  revert bound
  induction d using Nat.strong_induction_on generalizing R with
  | h d ih =>
    intro bound
    by_cases hd : embeddingDim R ≤ 1
    · have := IsRegularLocalRing.isDomain R
      have hv : ValuationRing R := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 6 2).mp hd
      exact ⟨R,_,inferInstance,hv,RingHom.id R,e,σ,inferInstance,Function.surjective_id,hf,rfl,rfl,
        RingHom.ext hfix,hσ⟩
    have ker := ker_eq_maximalIdeal e (fun z ↦ ⟨s z,he z⟩)
    have hm (y : R) (hy : y ∈ maximalIdeal R) : σ y ∈ maximalIdeal R := by
      rw [← ker,RingHom.mem_ker] at hy ⊢; exact (hfix y).trans hy
    obtain ⟨w,c,hw,hw',nd,hc,ew⟩ := avoiding_eigenparameter s σ hs hσ hn hm (lt_of_not_ge hd) hf
    let I := Ideal.span ({w} : Set R)
    let B := R ⧸ I
    let p : R →+* B := Ideal.Quotient.mk I
    have sur : Function.Surjective p := Ideal.Quotient.mk_surjective
    have : IsRegularLocalRing B := IsRegularLocalRing.quotient_singleton hw hw'
    have dim : embeddingDim R = 1 + embeddingDim B := embeddingDim_quotient_singleton w hw hw'
    have ep : I ≤ RingHom.ker e := (Ideal.span_singleton_le_iff_mem _).mpr (ker.symm ▸ hw)
    have sp : I ≤ RingHom.ker (p.comp σ) := by
      apply (Ideal.span_singleton_le_iff_mem _).mpr
      change p (σ w) = 0
      have cu : IsUnit (s c) := (isUnit_iff_ne_zero.mpr (show c ≠ 0 by
        intro h; rw [h,zero_pow hn.ne_zero] at hc; exact zero_ne_one hc)).map s
      have dv : w ∣ σ w := ⟨↑(cu.unit⁻¹),by
        calc
          σ w = ↑(cu.unit⁻¹) * (s c * σ w) := by rw [← mul_assoc,cu.val_inv_mul,one_mul]
          _ = w * ↑(cu.unit⁻¹) := by rw [ew,mul_comm]⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dv)
    let b : B →+* ℂ := Ideal.Quotient.lift I e (fun y hy ↦ ep hy)
    let ρ : B →+* B := Ideal.Quotient.lift I (p.comp σ) (fun y hy ↦ sp hy)
    have intertwine : Function.Semiconj p σ ρ := fun y ↦ rfl
    have fixed (y : B) : b (ρ y) = b y := by obtain ⟨x,rfl⟩ := sur y; exact hfix x
    have per (y : B) : ρ^[n] y = y := by
      obtain ⟨x,rfl⟩ := sur y
      rw [← (intertwine.iterate_right n) x,hσ]
    have scalar (z : ℂ) : ρ ((p.comp s) z) = (p.comp s) z := congrArg p (hs z)
    have nf : p f ≠ 0 := fun h ↦ nd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))
    obtain ⟨A,_,da,va,q,a,τ,noeth,sq,nq,aq,tq,at',pt⟩ := ih (embeddingDim B) (by omega)
      (p.comp s) b ρ he scalar fixed per nf le_rfl
    exact ⟨A,_,da,va,q.comp p,a,τ,noeth,sq.comp sur,nq,congrArg (·.comp p) aq,
      congrArg (·.comp p) tq,at',pt⟩

end Slicing

section Geometry
variable {R A : Type} [CommRing R] [CommRing A] {C X I N : Scheme.{0}} {n : ℕ}

private theorem sp_inj {f g : R →+* A} (h : Sp.map f = Sp.map g) : f = g := by
  simpa only [Sp.pre_map] using congrArg Sp.pre h

private theorem stalk_square (D : C ⟶ C) {x y : C} (h : D x = y) :
    Sp.map (D.mapOs' x y h) ≫ (C.ptOs y).hom = (C.ptOs x).hom ≫ D := by
  subst y
  exact (congrArg Scheme.pt.hom (Scheme.pt_ptOs D x)).symm

private theorem on_stalk (D : End C) (b : Sp R ⟶ C) [Mono b] (σ : R →+* R)
    (comm : Sp.map σ ≫ b = b ≫ D) (per : D ^ n = 1) : ∀ y, σ^[n] y = y := by
  let p : ℕ → R →+* R := Nat.rec (RingHom.id R) (fun _ a ↦ σ.comp a)
  have toFun (m : ℕ) (y : R) : p m y = σ^[m] y := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',← ih]; rfl
  have eq (m : ℕ) : Sp.map (p m) ≫ b = b ≫ D ^ m := by
    induction m with
    | zero =>
      change Sp.map (RingHom.id R) ≫ b = _
      rw [Sp.map_id,pow_zero,End.one_def,Category.id_comp,Category.comp_id]
    | succ m ih =>
      change Sp.map (σ.comp (p m)) ≫ b = _
      rw [Sp.map_comp,Category.assoc,ih,← Category.assoc,comm,Category.assoc,pow_succ,End.mul_def]
  have id : p n = RingHom.id R := by
    apply sp_inj
    apply (cancel_mono b).mp
    rw [eq,per,End.one_def,Sp.map_id,Category.comp_id,Category.id_comp]
  intro y
  rw [← toFun,id]; rfl

private theorem basic_avoid [IsDomain A] (q : R →+* A) {f : R} (hf : q f ≠ 0) :
    (Sp.map (algebraMap A (FractionRing A)) ≫ Sp.map q) (closedPoint (FractionRing A)) ∈
      PrimeSpectrum.basicOpen f := by
  rw [PrimeSpectrum.mem_basicOpen]
  change algebraMap A (FractionRing A) (q f) ∉ maximalIdeal (FractionRing A)
  rw [maximalIdeal_eq_bot,Ideal.mem_bot]
  exact fun h ↦ hf (IsFractionRing.injective A (FractionRing A) (h.trans (map_zero _).symm))

private theorem basic_near (r : C ⟶ X) (i : I ⟶ X) [IsOpenImmersion i] (w : C.pt ℂ)
    (meets : ∃ y : C, y ⤳ w.support ∧ r y ∈ range i) :
    ∃ f : C.Os w.support, f ≠ 0 ∧ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (C.Os w.support))) ⊆
      ((C.ptOs w.support).hom ≫ r) ⁻¹' range i := by
  obtain ⟨y,hy,hi⟩ := meets
  obtain ⟨z,hz⟩ : y ∈ range (C.ptOs w.support).hom := by
    change y ∈ range (C.fromSpecStalk w.support)
    rw [Scheme.range_fromSpecStalk]; exact hy
  have mem : z ∈ ((C.ptOs w.support).hom ≫ r) ⁻¹' range i := by
    rw [mem_preimage,Scheme.Hom.comp_apply,hz]; exact hi
  obtain ⟨_,⟨f,rfl⟩,hzf,hfi⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    mem ((IsOpenImmersion.isOpen_range i).preimage (Scheme.Hom.continuous _))
  refine ⟨f,?_,hfi⟩
  exact fun h ↦ (PrimeSpectrum.mem_basicOpen f z).mp hzf (h ▸ Ideal.zero_mem _)

/-- Through a fixed regular complex point with a generalization in the open,
construct an invariant valuation trait. The ambient scheme need not be regular
or integral. -/
theorem invariantTrait_of_regular {i : I ⟶ X} [IsOpenImmersion i] (π : X ⟶ Sp ℂ)
    (r : N ⟶ X) (D : End N) (t : N.pt ℂ) (ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ))
    (base : D ≫ r = r) (fix : D.pt t = t) (hn : n.Prime) (period : D ^ n = 1)
    (reg : IsRegularLocalRing (N.Os t.support))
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
  have ef : e.comp σ = e := by
    apply sp_inj
    apply (cancel_mono b).mp
    rw [Sp.map_comp,Category.assoc,comm,← Category.assoc,eb]
    exact congrArg Scheme.pt.hom fix
  obtain ⟨A,_,da,va,q,a,τ,_,_,nf,aq,tq,at',_⟩ := valuation_slice s e σ
    (RingHom.congr_fun es) (RingHom.congr_fun ss) (RingHom.congr_fun ef)
    (on_stalk D b σ comm period) hn hf
  refine ⟨A,_,da,va,Sp.map q ≫ b,Sp.map a,Sp.map τ,?_,?_,?_,?_⟩
  · rw [← Category.assoc,← Sp.map_comp,aq,eb]
  · rw [← Sp.map_comp,at']
  · rw [← Category.assoc,← Sp.map_comp,tq,Sp.map_comp,Category.assoc,comm,Category.assoc]
  · let y : X.pt (FractionRing A) :=
      ⟨Sp.map (algebraMap A (FractionRing A)) ≫ (Sp.map q ≫ b) ≫ r⟩
    have good : y.support ∈ range i := hfo (basic_avoid q nf)
    obtain ⟨j,hj⟩ := (Scheme.pt.mem_range_pt_iff i y).mpr good
    exact ⟨j.hom,congrArg Scheme.pt.hom hj⟩

/-- Equivariant testing is functorial even for a non-dominant parameter space. -/
theorem trait_map {i : I ⟶ X} (r : N ⟶ X) (D : End N) (t : N.pt ℂ)
    (j : C ⟶ N) (δ : End C) (comm : δ ≫ j = j ≫ D) (w : j.An t)
    (trait : InvariantTrait i (j ≫ r) δ w.val) : InvariantTrait i r D t := by
  obtain ⟨B,_,db,vb,c,k,τ,kc,kt,tc,l,hl⟩ := trait
  refine ⟨B,_,db,vb,c ≫ j,k,τ,?_,kt,?_,l,?_⟩
  · rw [← Category.assoc,kc]; exact congrArg Scheme.pt.hom w.property
  · rw [← Category.assoc,tc,Category.assoc,comm,Category.assoc]
  · rw [Category.assoc c j r]; exact hl

/-- No chosen fixed lift: a finite invariant family in the complex fibre of
an equivariant parameter space, of size prime to `n`, suffices. The parameter
space need only be regular at those points and may be disconnected. -/
theorem invariantTrait_of_coprime_fibre {i : I ⟶ X} [IsOpenImmersion i] (π : X ⟶ Sp ℂ)
    (r : N ⟶ X) (D : End N) (t : N.pt ℂ) (ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ))
    (base : D ≫ r = r) (hn : n.Prime) (j : C ⟶ N) (δ : End C)
    (comm : δ ≫ j = j ≫ D) (per : δ ^ n = 1)
    (S : Set (j.An t)) (stable : ∀ w ∈ S, ∃ v ∈ S, δ.pt w.val = v.val)
    (size : ¬ n ∣ Nat.card S)
    (reg : ∀ w ∈ S, IsRegularLocalRing (C.Os w.val.support))
    (meets : ∀ w ∈ S, ∃ y : C, y ⤳ w.val.support ∧ (j ≫ r) y ∈ range i) :
    InvariantTrait i r D t := by
  classical
  have : Finite S := Nat.finite_of_card_ne_zero (fun h ↦ size (h ▸ dvd_zero _))
  let := Fintype.ofFinite S
  have : Fact n.Prime := ⟨hn⟩
  choose f fs hf using fun w : S ↦ stable w.val w.property
  let g : Function.End S := fun w ↦ ⟨f w,fs w⟩
  have iterate (k : ℕ) (w : S) : ((g ^ k) w).val.val = (δ ^ k).pt w.val.val := by
    induction k with
    | zero => exact Scheme.pt.ext (Category.comp_id _).symm
    | succ k ih =>
      rw [pow_succ',pow_succ',End.mul_def,Scheme.pt.pt_comp,← ih]
      exact (hf _).symm
  have pow : g ^ n ^ 1 = 1 := by
    rw [pow_one]
    funext w
    apply Subtype.ext; apply Subtype.ext
    rw [iterate,per,End.one_def]; exact Scheme.pt.ext (Category.comp_id _)
  have hcard := Equiv.Perm.card_fixedPoints_modEq pow
  have nonempty : Nonempty (Function.fixedPoints g) := by
    by_contra! empty
    rw [Fintype.card_eq_zero_iff.mpr empty,← Nat.card_eq_fintype_card] at hcard
    exact size (Nat.modEq_zero_iff_dvd.mp hcard)
  obtain ⟨⟨w,hw⟩⟩ := nonempty
  have fw : δ.pt w.val.val = w.val.val :=
    (hf w).trans (congrArg (fun z : S ↦ z.val.val) (show g w = w from hw))
  have hw' : w.val.val.hom ≫ (j ≫ r) ≫ π = 𝟙 (Sp ℂ) := by
    rw [Category.assoc j,← Category.assoc,← Scheme.pt.hom_pt j w.val.val,w.val.property,ht]
  exact trait_map r D t j δ comm w.val (invariantTrait_of_regular π (j ≫ r) δ w.val.val hw'
    (by rw [← Category.assoc,comm,Category.assoc,base]) fw hn per (reg _ w.property) (meets _ w.property))

end Geometry

section Local
open CategoryTheory.Limits
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X N I : Scheme.{0}} {π : X ⟶ Sp ℂ} {i : I ⟶ X} [IsOpenImmersion i]

/-- At a nonreduced point the generic point cannot stay over the same
base point. This rules out the zero-dimensional vertical case even for the
literal `PrimeObstruction`, which does not require dominance. -/
theorem generic_differs [AlgebraicGeometry.IsIntegral N] (r : N ⟶ X) [LocallyQuasiFinite r]
    (z : N) (bad : ¬ _root_.IsReduced (BranchRing r z)) : r (genericPoint N) ≠ r z := by
  intro eq
  have ez : genericPoint N = z := (r.isDiscrete_preimage_singleton (r z)).eq_of_specializes
    (genericPoint_specializes z) eq rfl
  subst z
  have field : IsField (N.Os (genericPoint N)) :=
    isField_stalk_of_closure_mem_irreducibleComponents N _ (by simp [irreducibleComponents_eq_singleton])
  have sub := Ideal.map_le_iff_le_comap.mpr (maximalIdeal_comap (r.mapOs (genericPoint N))).ge
  rw [isField_iff_maximalIdeal_eq.mp field] at sub
  apply bad
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  rw [le_bot_iff.mp sub]
  exact (inferInstance : (⊥ : Ideal (N.Os (genericPoint N))).IsPrime).isRadical

/-- Height at most one ascends along a quasi-finite morphism, expressed
using chains of specializations. Normality then makes the stalk regular. -/
theorem regular_over_short_chain (r : N ⟶ X) [LocallyQuasiFinite r] [IsLocallyNoetherian N]
    (z : N) (normal : IsDomain (N.Os z) ∧ IsIntegrallyClosed (N.Os z))
    (short : ∀ a b : X, a ⤳ b → b ⤳ r z → a = b ∨ b = r z) :
    IsRegularLocalRing (N.Os z) := by
  let R := N.Os z
  have : IsDomain R := normal.1
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (N.presheaf.stalk z))
  let k : Sp R ⟶ N := N.fromSpecStalk z
  have inj {u v : PrimeSpectrum R} (huv : u ⤳ v) (eq : r (k u) = r (k v)) : u = v :=
    k.injective ((r.isDiscrete_preimage_singleton (r (k v))).eq_of_specializes
      (huv.map k.continuous) eq rfl)
  have pid : IsPrincipalIdealRing R := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R).out 4 1).mp
    refine ⟨normal.2,?_⟩
    intro P hP hp
    let u : PrimeSpectrum R := ⟨⊥,inferInstance⟩
    let v : PrimeSpectrum R := ⟨P,hp⟩
    have uv : u ⤳ v := (PrimeSpectrum.le_iff_specializes u v).mp (show (⊥ : Ideal R) ≤ P from bot_le)
    have vc := specializes_closedPoint v
    have kc : k (closedPoint R) = z := Scheme.fromSpecStalk_closedPoint
    have last := (vc.map k.continuous).map r.continuous
    rw [kc] at last
    rcases short _ _ ((uv.map k.continuous).map r.continuous) last with eq | eq
    · exact (hP (congrArg PrimeSpectrum.asIdeal (inj uv eq).symm)).elim
    · exact congrArg PrimeSpectrum.asIdeal (inj vc (eq.trans (congrArg r kc).symm))
  exact inferInstanceAs (IsRegularLocalRing R)

/-- If the punctured local base is in the original open, the obstruction
can only occur at a singular point of a finite normal cover. -/
theorem singular_of_prime_obstruction (x : π.An s₀) {n : ℕ} (hn : n.Prime)
    (punct : ∀ y : X, y ⤳ x.val.support → y ≠ x.val.support → y ∈ range i)
    (obs : PrimeObstruction i π x n) :
    ∃ (N : Scheme.{0}) (r : N ⟶ X) (D : End N) (t : r.An x.val),
      AlgebraicGeometry.IsIntegral N ∧ nnNormal N ∧ IsFinite r ∧ Etale (pullback.snd r i) ∧
      D ≫ r = r ∧ orderOf D = n ∧ D.pt t.val = t.val ∧
      ¬ _root_.IsReduced (BranchRing r t.val.support) ∧ ¬ IsRegularLocalRing (N.Os t.val.support) := by
  obtain ⟨N,r,D,t,int,normal,fin,et,base,ord,_,fix,bad,no⟩ := obs
  refine ⟨N,r,D,t,int,normal,fin,et,base,ord,fix,bad,?_⟩
  intro regular
  have overPt : r t.val.support = x.val.support := congrArg Scheme.pt.support t.property
  have hit : r (genericPoint N) ∈ range i := punct _
    (by rw [← overPt]; exact (genericPoint_specializes _).map r.continuous)
    (by rw [← overPt]; exact generic_differs r t.val.support bad)
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  exact no (invariantTrait_of_regular π r D t.val ht base fix hn (ord ▸ pow_orderOf_eq_one D)
    regular ⟨_,genericPoint_specializes _,hit⟩)

/-- A local, base-only exclusion. No smoothness, lifts, fundamental group
comparison or regularity assumption on any cover is needed here. -/
theorem no_prime_obstruction_of_short_chain [LocallyOfFiniteType π] (x : π.An s₀)
    (punct : ∀ y : X, y ⤳ x.val.support → y ≠ x.val.support → y ∈ range i)
    (short : ∀ a b : X, a ⤳ b → b ⤳ x.val.support → a = b ∨ b = x.val.support)
    (n : ℕ) (hn : n.Prime) : ¬ PrimeObstruction i π x n := by
  intro obs
  obtain ⟨N,r,_,t,_,norm,fin,_,_,_,_,_,sing⟩ := singular_of_prime_obstruction x hn punct obs
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  apply sing
  apply regular_over_short_chain r _ (norm _)
  rwa [show r t.val.support = x.val.support from congrArg Scheme.pt.support t.property]

end Local

section Resolution
open Topology Filter CategoryTheory.Limits KltTopology Positive.PathGeneration
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open private same_branch ramified_fixed from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- For a prime actually detected on the resolution, the fixed point on the
relative normalization is singular, not merely ramified. In contrast to the
abstract obstruction, no punctured-neighbourhood condition is necessary:
étaleness and density force this component to meet the open. -/
theorem singular_normalization_of_prime (hp : P.Resolves i π p) (hd : DenseRange i)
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
      ¬ InvariantTrait i (e ≫ p).fromNormalization D t.val := by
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
  have sq := (IsPullback.of_hasPullback e.hom P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de]) n
    (dord ▸ pow_orderOf_eq_one d)
  have fibre (y : ↥(e.pt ⁻¹' S)) : (u ≫ r).pt y.val.val = x.val := by
    rw [ur]; exact congrArg Subtype.val (show p.an hp.over (e.pt y.val) = x from y.property)
  have eq := same_branch x u r (fun y : ↥(e.pt ⁻¹' S) ↦ y.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) fibre path
  let t : r.An x.val := ⟨u.pt z.val.val,fibre z⟩
  have fix : D.pt t.val = t.val := by
    change D.pt (u.pt z.val.val) = _
    rw [← Scheme.pt.pt_comp,show u ≫ D = d ≫ u from comm,Scheme.pt.pt_comp,dz]; exact eq.symm
  have no : ¬ InvariantTrait i r D t.val := by
    intro ht
    obtain ⟨b,hb,fixb⟩ := fixed_of_trait g d D comm base t.val ht
    have bg : g.pt b = x.val := by rw [← ur,Scheme.pt.pt_comp,hb]; exact t.property
    exact free ⟨b,by rw [← ge,Scheme.pt.pt_comp,bg]; exact x.property⟩ fixb
  refine ⟨A.X,e.hom,hf,D,t,he,hconn,pow,base,fix,?_,?_,no⟩
  · have ez : e.hom.pt z.val.val = e.hom.pt w.val.val := by
      rw [← dz,← Scheme.pt.pt_comp,de]
    let b (y : A.ratPt) : (e.hom ≫ P.π).An s₀ := ⟨y.val,by rw [e.over]; exact y.property⟩
    exact ramified_fixed hp hd e.hom (b z.val) (b w.val)
      (fun hzw ↦ free z.val (dz.trans hzw.symm)) ez eq
  intro reg
  have : AlgebraicGeometry.IsIntegral A.X := (g ≫ π).isIntegral_of_smooth
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  apply no
  apply invariantTrait_of_regular π r D t.val ht base fix hn pow reg
  have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
  obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
    ((e.hom.isOpenMap_an (s := s₀) e.over).image_mem_nhds (univ_mem (α := A.ratPt) (f := 𝓝 z.val)))
  refine ⟨u (genericPoint A.X),(genericPoint_specializes z.val.val.support).map u.continuous,?_⟩
  rw [← Scheme.Hom.comp_apply,ur]
  exact (genericPoint_specializes y.val.support).mem_open
    ((IsOpenImmersion.isOpen_range i).preimage g.continuous) hy

/-- On connected finite étale covers of the resolution, regularity is tested
only at ramified points of the relative normalization over exceptional fibres.
There is no assertion that a general klt singularity passes this test. -/
theorem componentFixed_of_regular_normalizations (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (reg : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
           ∀ x ∉ locus i π s₀, ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e],
             Etale e → ConnectedSpace A → ∀ t : (e ≫ p).fromNormalization.An x.val,
             ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
             IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support)) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,ha⟩ := (hc x).nonempty
  refine ⟨⟨a,ha⟩,?_⟩
  by_contra bad
  obtain ⟨n,hn,div⟩ := Nat.exists_prime_and_dvd bad
  obtain ⟨A,e,hf,_,t,he,con,_,_,_,ram,sing,_⟩ :=
    singular_normalization_of_prime hp hd h x ⟨a,ha⟩ n hn div
  exact sing (reg x hx A e he con t ram)

end Resolution

#print axioms avoiding_eigenparameter
#print axioms valuation_slice
#print axioms invariantTrait_of_regular
#print axioms trait_map
#print axioms invariantTrait_of_coprime_fibre
#print axioms generic_differs
#print axioms regular_over_short_chain
#print axioms singular_of_prime_obstruction
#print axioms no_prime_obstruction_of_short_chain
#print axioms singular_normalization_of_prime
#print axioms componentFixed_of_regular_normalizations

end Positive.TheoremSix.KltPrime

/-!
## Moving the fixed point instead of resolving its singularity

A fixed branch need not be regular or given by a quotient chart.  The ideal of
its fixed scheme is generated by the differences of lifts of generators of the
maximal ideal of the *scheme-theoretic* local fibre.  Consequently a fixed
branch of small fibre embedding dimension deforms to a regular fixed point
unless the singular locus has correspondingly small codimension.  The new
point need not lie over the original complex point of the base.  This is why
we work with an actual deck transformation on the whole finite étale cover.
-/

namespace Positive.TheoremSix.KltPrime
open KltGerm

section Differences
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

/-- Embedding dimension of the unreduced closed fibre of a local map. -/
def fibreEDim (b : R →+* S) [IsLocalHom b] : ℕ :=
  let J := (maximalIdeal R).map b
  letI : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top (map_maximalIdeal_le b))
  letI := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  embeddingDim (S ⧸ J)

/-- Lift a minimal set of generators of the closed fibre, without assuming
that the map of local rings is finite, flat or unramified. -/
private theorem fibre_generators [IsNoetherianRing S] (b : R →+* S) [IsLocalHom b] :
    ∃ u : Finset S, u.card ≤ fibreEDim b ∧
      Ideal.span ((u : Set S) ∪ b '' (maximalIdeal R : Set R)) = maximalIdeal S := by
  classical
  let J := (maximalIdeal R).map b
  let q := Ideal.Quotient.mk J
  have sur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top (map_maximalIdeal_le b))
  have := IsLocalRing.of_surjective' q sur
  obtain ⟨s,hc,hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank
    (p := maximalIdeal (S ⧸ J)) (maximalIdeal (S ⧸ J)).fg_of_isNoetherianRing
  choose v hv using sur
  refine ⟨s.image v,Finset.card_image_le.trans ?_,?_⟩
  · rw [hc,spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]; exact le_rfl
  have ker : Ideal.comap q ⊥ = J := (RingHom.ker_eq_comap_bot q).symm.trans Ideal.mk_ker
  have eq : Ideal.map q (Ideal.span (↑(s.image v) : Set S)) = maximalIdeal (S ⧸ J) := by
    rw [Ideal.map_span,Finset.coe_image,Set.image_image,show (fun x ↦ q (v x)) = id from funext hv,
      Set.image_id]; exact hs
  have sur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalHom q := IsLocalHom.of_surjective q sur
  rw [Ideal.span_union]
  have H := Ideal.comap_map_of_surjective q sur (Ideal.span (↑(s.image v) : Set S))
  rw [eq,maximalIdeal_comap,ker] at H
  exact H.symm

/-- Relative generators suffice for all differences: the product rule leaves
an error in `m * I`, where `I` is the full difference ideal. -/
private theorem difference_span [IsNoetherianRing S] (σ : S →+* S) (U : Set S)
    (gen : Ideal.span U = maximalIdeal S) (L : Ideal S)
    (hU : ∀ x ∈ U, σ x - x ∈ L)
    (reduce : ∀ x, ∃ y ∈ maximalIdeal S, σ x - x = σ y - y) :
    ∀ x, σ x - x ∈ L := by
  let I : Ideal S := Ideal.span (range fun x ↦ σ x - x)
  have mem (x : S) : σ x - x ∈ I := Ideal.subset_span (mem_range_self x)
  suffices I ≤ L from fun x ↦ this (mem x)
  apply Submodule.le_of_le_smul_of_le_jacobson_bot I.fg_of_isNoetherianRing
    (maximalIdeal_le_jacobson ⊥)
  let H := L ⊔ maximalIdeal S * I
  change I ≤ H
  apply Ideal.span_le.mpr
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,eq⟩ := reduce x
  change σ x - x ∈ H
  rw [eq]
  clear eq
  rw [← gen] at hy
  change y ∈ Submodule.span S U at hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact (show L ≤ H from le_sup_left) (hU y hy)
  | zero => simp
  | add y z _ _ ih jh =>
    rw [map_add,add_sub_add_comm]; exact H.add_mem ih jh
  | smul a y hy ih =>
    have hy' : y ∈ maximalIdeal S := gen ▸ (show y ∈ Ideal.span U from hy)
    rw [smul_eq_mul,map_mul,show σ a * σ y - a * y = σ a * (σ y - y) + y * (σ a - a) by ring]
    exact H.add_mem (H.mul_mem_left _ ih) ((show maximalIdeal S * I ≤ H from le_sup_right)
      (Ideal.mul_mem_mul hy' (mem a)))

/-- A relative fixed point has a fixed generalization of codimension at most
its fibre embedding dimension. The action need not have finite order. -/
theorem fixed_prime_of_fibre [IsNoetherianRing S] (b : R →+* S) [IsLocalHom b]
    (σ : S →+* S) (hbase : σ.comp b = b) (s : ℂ →+* S) (e : S →+* ℂ)
    (he : e.comp s = RingHom.id ℂ) (hs : σ.comp s = s) (fix : e.comp σ = e) :
    ∃ Q : Ideal S, Q.IsPrime ∧ Q.height ≤ fibreEDim b ∧ ∀ x, σ x - x ∈ Q := by
  classical
  obtain ⟨u,hc,hu⟩ := fibre_generators b
  let v := u.image fun x ↦ σ x - x
  let L := Ideal.span (v : Set S)
  have ker : RingHom.ker e = maximalIdeal S := ker_eq_maximalIdeal e
    (fun z ↦ ⟨s z,RingHom.congr_fun he z⟩)
  have sub : L ≤ maximalIdeal S := by
    rw [← ker]; apply Ideal.span_le.mpr
    intro y hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
    change e (σ x - x) = 0
    rw [map_sub]; exact sub_eq_zero.mpr (RingHom.congr_fun fix x)
  obtain ⟨Q,hQ,_⟩ := Ideal.exists_minimalPrimes_le sub
  refine ⟨Q,hQ.isPrime,(Ideal.height_le_card_of_mem_minimalPrimes_span_finset hQ).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans hc)),fun x ↦ hQ.1.2 ?_⟩
  apply difference_span σ _ hu L _ _ x
  · rintro y (hy|⟨z,_,rfl⟩)
    · exact Ideal.subset_span (Finset.mem_image.mpr ⟨y,hy,rfl⟩ : σ y - y ∈ v)
    rw [show σ (b z) = b z from RingHom.congr_fun hbase z,sub_self]; exact L.zero_mem
  intro y
  refine ⟨y - s (e y),?_,?_⟩
  · rw [← ker,RingHom.mem_ker,map_sub]; exact sub_eq_zero.mpr (RingHom.congr_fun he _).symm
  rw [map_sub,show σ (s (e y)) = s (e y) from RingHom.congr_fun hs _]; abel

end Differences

section FixedLocus
open CategoryTheory.Limits
variable {X N : Scheme.{0}}

/-- The generalization is fixed as a field-valued point, not just as a
prime ideal. In particular the automorphism has trivial residue action. -/
theorem fixed_generalization (π : X ⟶ Sp ℂ) (r : N ⟶ X) [IsLocallyNoetherian N]
    (D : End N) (base : D ≫ r = r) (t : N.pt ℂ) (ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ))
    (fix : D.pt t = t) :
    ∃ (K : Type) (_ : Field K) (w : N.pt K), D.pt w = w ∧ w.support ⤳ t.support ∧
      Order.coheight w.support ≤ fibreEDim (r.mapOs t.support) := by
  let R := N.Os t.support
  have : IsNoetherianRing R := inferInstanceAs (IsNoetherianRing (N.presheaf.stalk t.support))
  let b : Sp R ⟶ N := (N.ptOs t.support).hom
  let e : R →+* ℂ := t.evalOs
  let s : ℂ →+* R := Sp.pre (b ≫ r ≫ π)
  let σ : R →+* R := D.mapOs' t.support t.support (congrArg Scheme.pt.support fix)
  have comm : Sp.map σ ≫ b = b ≫ D := stalk_square D _
  have eb : Sp.map e ≫ b = t.hom := congrArg Scheme.pt.hom (Scheme.pt.ptOs_map_evalOs t)
  have sb : Sp.map s = b ≫ r ≫ π := Sp.map_pre _
  have es : e.comp s = RingHom.id ℂ := by
    apply sp_inj
    rw [Sp.map_comp,sb,← Category.assoc,eb,ht,Sp.map_id]
  have ss : σ.comp s = s := by
    apply sp_inj
    rw [Sp.map_comp,sb,← Category.assoc,comm,Category.assoc,← Category.assoc D,base]
  have ef : e.comp σ = e := by
    apply sp_inj
    apply (cancel_mono b).mp
    rw [Sp.map_comp,Category.assoc,comm,← Category.assoc,eb]
    exact congrArg Scheme.pt.hom fix
  have rel : σ.comp (r.mapOs t.support) = r.mapOs t.support := by
    apply sp_inj
    apply (cancel_mono (X.ptOs (r t.support)).hom).mp
    have br : Sp.map (r.mapOs t.support) ≫ (X.ptOs (r t.support)).hom = b ≫ r :=
      (congrArg Scheme.pt.hom (Scheme.pt_ptOs r t.support)).symm
    rw [Sp.map_comp,Category.assoc,br,← Category.assoc,comm,Category.assoc,base]
  obtain ⟨Q,hQ,hc,hf⟩ := fixed_prime_of_fibre (r.mapOs t.support) σ rel s e es ss ef
  let a := algebraMap R Q.ResidueField
  have eq : a.comp σ = a := RingHom.ext fun x ↦ sub_eq_zero.mp (by
    change a (σ x) - a x = 0
    rw [← map_sub]; exact Ideal.algebraMap_residueField_eq_zero.mpr (hf x))
  let w := (N.ptOs t.support).map a
  refine ⟨_,_,w,?_,?_,?_⟩
  · apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt,show w.hom = Sp.map a ≫ b from rfl,Category.assoc,← comm,
      ← Category.assoc,← Sp.map_comp,eq]
  · change w.support ∈ {y : N | y ⤳ t.support}
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨Sp.map a (closedPoint Q.ResidueField),rfl⟩
  · rw [Scheme.Hom.coheight_ptOs_map,Ideal.ker_algebraMap_residueField]; exact hc

/-- A field-valued fixed point in any given open spreads to a complex fixed
point there. Use the actual equalizer, since a stable prime need not be fixed
on residue fields. No separatedness of the ambient scheme is needed. -/
theorem complex_fixed_in_open (ρ : N ⟶ Sp ℂ) [LocallyOfFiniteType ρ]
    (D : End N) {K : Type} [Field K] (w : N.pt K) (hw : D.pt w = w)
    (U : N.Opens) (hu : w.support ∈ U) :
    ∃ t : N.pt ℂ, t.hom ≫ ρ = 𝟙 (Sp ℂ) ∧ D.pt t = t ∧ t.support ∈ U := by
  let E := equalizer D (𝟙 N)
  let l : E ⟶ N := equalizer.ι D (𝟙 N)
  let a : Sp K ⟶ E := equalizer.lift w.hom ((congrArg Scheme.pt.hom hw).trans
    (Category.comp_id _).symm)
  have al : a ≫ l = w.hom := equalizer.lift_ι ..
  have : LocallyOfFiniteType l := inferInstanceAs (LocallyOfFiniteType (equalizer.ι D (𝟙 N)))
  have := LocallyOfFiniteType.jacobsonSpace (l ≫ ρ)
  have ne : (l ⁻¹' (U : Set N)).Nonempty := by
    refine ⟨a (closedPoint K),?_⟩
    rw [mem_preimage,← Scheme.Hom.comp_apply,al]; exact hu
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints ne (U.isOpen.preimage l.continuous).isLocallyClosed
  let t := pointOfClosedPoint (l ≫ ρ) y hc
  have ld : l ≫ D = l := (equalizer.condition D (𝟙 N)).trans (Category.comp_id _)
  refine ⟨⟨t ≫ l⟩,?_,?_,?_⟩
  · rw [Category.assoc]; exact pointOfClosedPoint_comp ..
  · apply Scheme.pt.ext
    change (t ≫ l) ≫ D = t ≫ l
    rw [Category.assoc,ld]
  · change l (t (closedPoint ℂ)) ∈ U
    rw [show t (closedPoint ℂ) = y from pointOfClosedPoint_apply ..]; exact hy

end FixedLocus

section Specialization
open CategoryTheory.Limits
variable {N A : Scheme.{0}}

/-- Properness returns a fixed lift to the *original* fibre. Only fixed lifts
in the chosen open are used; the moving point can even change its base point. -/
theorem specialize_fixed_lift (ρ : N ⟶ Sp ℂ) [LocallyOfFiniteType ρ]
    [A.IsSeparated] (u : A ⟶ N) [IsProper u] (d : End A) (D : End N)
    (t : N.pt ℂ) (ht : t.hom ≫ ρ = 𝟙 (Sp ℂ)) {K : Type} [Field K]
    (w : N.pt K) (hw : D.pt w = w) (spec : w.support ⤳ t.support)
    (U : N.Opens) (hu : w.support ∈ U)
    (lift : ∀ v : N.pt ℂ, v.hom ≫ ρ = 𝟙 (Sp ℂ) → D.pt v = v → v.support ∈ U →
      ∃ a : A.pt ℂ, u.pt a = v ∧ d.pt a = a) :
    ∃ a : A.pt ℂ, u.pt a = t ∧ d.pt a = a := by
  let j := equalizer.ι d (𝟙 A)
  let l := j ≫ u
  have cl : IsClosed (range l) := l.isClosedMap.isClosed_range
  have mem : t.support ∈ range l := by
    by_contra bad
    let V : N.Opens := ⟨(range l)ᶜ,cl.isOpen_compl⟩
    obtain ⟨v,hv,fix,hU,hV⟩ := complex_fixed_in_open ρ D w hw (U ⊓ V)
      ⟨hu,spec.mem_open V.isOpen bad⟩
    obtain ⟨a,ha,da⟩ := lift v hv fix hU
    let k := equalizer.lift a.hom ((show a.hom ≫ d = a.hom from congrArg Scheme.pt.hom da).trans
      (Category.comp_id _).symm)
    have kl : k ≫ l = v.hom := by
      rw [show l = j ≫ u from rfl,← Category.assoc,show k ≫ j = a.hom from equalizer.lift_ι ..]
      exact congrArg Scheme.pt.hom ha
    apply hV
    refine ⟨k (closedPoint ℂ),?_⟩
    rw [← Scheme.Hom.comp_apply,kl]; rfl
  let v : ρ.An (Sp.pt (RingHom.id ℂ)) := ⟨t,Scheme.pt.ext (ht.trans Sp.map_id.symm)⟩
  obtain ⟨b,hb⟩ := (l.mem_range_an (π' := l ≫ ρ) rfl v).mpr mem
  refine ⟨j.pt b.val,?_,?_⟩
  · rw [← Scheme.pt.pt_comp]; exact congrArg Subtype.val hb
  · apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt,Scheme.pt.hom_pt,Category.assoc,
      show j ≫ d = j from (equalizer.condition d (𝟙 A)).trans (Category.comp_id _)]

end Specialization

section Modification
open Topology Filter CategoryTheory.Limits KltTopology Positive.PathGeneration
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open private lift_normalization from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- A regular fixed generalization suffices for a fixed point above `t`,
including when `t` itself is singular. Neither an action on a regular chart
nor a valuation through `t` is required. -/
theorem fixed_of_regular_generalization (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (D : End (e ≫ p).normalization)
    (comm : (e ≫ p).toNormalization ≫ D = d ≫ (e ≫ p).toNormalization)
    (base : D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization)
    {n : ℕ} (hn : n.Prime) (pow : D ^ n = 1)
    (t : (e ≫ p).normalization.pt ℂ) (ht : t.hom ≫ (e ≫ p).fromNormalization ≫ π = 𝟙 (Sp ℂ))
    {K : Type} [Field K] (w : (e ≫ p).normalization.pt K) (hw : D.pt w = w)
    (spec : w.support ⤳ t.support) (reg : IsRegularLocalRing ((e ≫ p).normalization.Os w.support)) :
    ∃ a : A.pt ℂ, (e ≫ p).toNormalization.pt a = t ∧ d.pt a = a := by
  have := IsQuasiProjective.isSeparated P.π
  have : A.IsSeparated := by
    rw [Scheme.isSeparated_iff,← terminal.comp_from (e ≫ P.π)]; infer_instance
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : AlgebraicGeometry.IsIntegral A := (g ≫ π).isIntegral_of_smooth
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have : IsProper (u ≫ r) := by rw [g.toNormalization_fromNormalization]; infer_instance
  have := IsProper.of_comp u r
  have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have sm : (r ≫ π).SmoothAt w.support := Scheme.Hom.smoothAt_iff_regular.mpr reg
  apply specialize_fixed_lift (r ≫ π) u d D t ht w hw spec (r ≫ π).smoothLocus
    (Scheme.Hom.mem_smoothLocus.mpr sm.formal)
  intro v hv fix hvU
  have sv : (r ≫ π).SmoothAt v.support := ⟨(r ≫ π).fpAt _,Scheme.Hom.mem_smoothLocus.mp hvU⟩
  apply fixed_of_trait (i := i) g d D comm base v
  apply invariantTrait_of_regular π r D v hv base fix hn pow sv.isRegularLocalRing
  obtain ⟨z,hz⟩ := lift_normalization g (r.pt v) ⟨v,rfl⟩
  let a : (e ≫ P.π).An s₀ := ⟨z.val,by
    rw [← hp.over,← Category.assoc,Scheme.pt.pt_comp,z.property]
    exact Scheme.pt.ext ((Category.assoc _ _ _).trans (hv.trans Sp.map_id.symm))⟩
  have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
  obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
    ((e.isOpenMap_an (s := s₀) (π' := P.π) rfl).image_mem_nhds (univ_mem (f := 𝓝 a)))
  refine ⟨u (genericPoint A),?_,?_⟩
  · change u.pt z.val = v at hz
    rw [← hz]; exact (genericPoint_specializes z.val.support).map u.continuous
  rw [← Scheme.Hom.comp_apply,g.toNormalization_fromNormalization]
  exact (genericPoint_specializes y.val.support).mem_open
    ((IsOpenImmersion.isOpen_range i).preimage g.continuous) hy

/-- A possibly singular fixed branch lifts if the *unreduced* local fibre
has embedding dimension at most one. Normality is proved on the relative
normalization; no smoothness or quotient presentation at `t` is needed. -/
theorem fixed_of_small_fibre (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (D : End (e ≫ p).normalization)
    (comm : (e ≫ p).toNormalization ≫ D = d ≫ (e ≫ p).toNormalization)
    (base : D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization)
    {n : ℕ} (hn : n.Prime) (pow : D ^ n = 1)
    (t : (e ≫ p).normalization.pt ℂ) (ht : t.hom ≫ (e ≫ p).fromNormalization ≫ π = 𝟙 (Sp ℂ))
    (fix : D.pt t = t) (small : fibreEDim ((e ≫ p).fromNormalization.mapOs t.support) ≤ 1) :
    ∃ a : A.pt ℂ, (e ≫ p).toNormalization.pt a = t ∧ d.pt a = a := by
  let g := e ≫ p
  let r := g.fromNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have : IsLocallyNoetherian g.normalization := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  obtain ⟨K,_,w,hw,spec,cod⟩ := fixed_generalization π r D base t ht fix
  obtain ⟨_,_⟩ := normal_of_proper_smooth π g w.support
  have sm := (r ≫ π).smoothAt_codimOne w.support (cod.trans (by exact_mod_cast small))
  exact fixed_of_regular_generalization hp hd e d D comm base hn pow t ht w hw spec
    sm.isRegularLocalRing

open private same_branch ramified_fixed from SixKltGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {period : π.An s₀ → Set (Fil V)}

/-- Keep the actual free action: an abstract `PrimeObstruction` no longer
remembers the modification to which a *moving* fixed point must be lifted. -/
private theorem free_deck_of_prime (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (n : ℕ) (hn : n.Prime) (div : n ∣ Nat.card (mon h
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : Scheme.{0}) (e : A ⟶ P.Y) (_ : IsFinite e) (d : End A)
      (D : End (e ≫ p).normalization) (t : (e ≫ p).fromNormalization.An x.val),
      Etale e ∧ ConnectedSpace A ∧ D ^ n = 1 ∧
      (e ≫ p).toNormalization ≫ D = d ≫ (e ≫ p).toNormalization ∧
      D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization ∧ D.pt t.val = t.val ∧
      ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) ∧
      ∀ b : A.pt ℂ, (e ≫ p).toNormalization.pt b = t.val → d.pt b ≠ b := by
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
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de]) n
    (dord ▸ pow_orderOf_eq_one d)
  have fibre (y : ↥(e.pt ⁻¹' S)) : (u ≫ r).pt y.val.val = x.val := by
    rw [ur]; exact congrArg Subtype.val (show p.an hp.over (e.pt y.val) = x from y.property)
  have eq := same_branch x u r (fun y : ↥(e.pt ⁻¹' S) ↦ y.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) fibre path
  let t : r.An x.val := ⟨u.pt z.val.val,fibre z⟩
  refine ⟨A.X,e.hom,hf,d,D,t,he,hconn,pow,comm,base,?_,?_,?_⟩
  · change D.pt (u.pt z.val.val) = _
    rw [← Scheme.pt.pt_comp,show u ≫ D = d ≫ u from comm,Scheme.pt.pt_comp,dz]; exact eq.symm
  · have ez : e.hom.pt z.val.val = e.hom.pt w.val.val := by
      rw [← dz,← Scheme.pt.pt_comp,de]
    let b (y : A.ratPt) : (e.hom ≫ P.π).An s₀ := ⟨y.val,by rw [e.over]; exact y.property⟩
    exact ramified_fixed hp hd e.hom (b z.val) (b w.val)
      (fun hzw ↦ free z.val (dz.trans hzw.symm)) ez eq
  intro b hb
  have bg : g.pt b = x.val := by rw [← ur,Scheme.pt.pt_comp,hb]; exact t.property
  exact free ⟨b,by rw [← ge,Scheme.pt.pt_comp,bg]; exact x.property⟩

/-- Every prime actually detected forces a singular fixed centre through the
ramified branch. Its codimension is between two and the local fibre embedding
dimension. Moreover *all* field-valued fixed generalizations are singular.
No connectedness of the resolution fibre, or local chart hypothesis, is used. -/
theorem singular_fixed_centre_of_prime (hp : P.Resolves i π p) (hd : DenseRange i)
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
      (∀ (K : Type) [Field K] (v : (e ≫ p).normalization.pt K), D.pt v = v →
        v.support ⤳ t.val.support → ¬ IsRegularLocalRing ((e ≫ p).normalization.Os v.support)) ∧
      ∃ (K : Type) (_ : Field K) (w : (e ≫ p).normalization.pt K),
        D.pt w = w ∧ w.support ⤳ t.val.support ∧ 1 < Order.coheight w.support ∧
        Order.coheight w.support ≤ fibreEDim ((e ≫ p).fromNormalization.mapOs t.val.support) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,hf,d,D,t,he,hc,pow,comm,base,fix,ram,free⟩ := free_deck_of_prime hp hd h x a n hn div
  let g := e ≫ p
  let r := g.fromNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have : IsLocallyNoetherian g.normalization := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  have bad (K : Type) [Field K] (v : g.normalization.pt K) (hv : D.pt v = v)
      (hs : v.support ⤳ t.val.support) (reg : IsRegularLocalRing (g.normalization.Os v.support)) :
      False := by
    obtain ⟨b,hb,db⟩ := fixed_of_regular_generalization hp hd e d D comm base hn pow t.val ht v hv hs reg
    exact free b hb db
  refine ⟨A,e,hf,D,t,he,hc,pow,base,fix,ram,bad ℂ t.val fix (specializes_refl _),?_,bad,?_⟩
  · intro trait
    have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
    have : IsFinite (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
    obtain ⟨b,hb,db⟩ := fixed_of_trait g d D comm base t.val trait
    exact free b hb db
  obtain ⟨K,_,w,hw,spec,cod⟩ := fixed_generalization π r D base t.val ht fix
  refine ⟨K,_,w,hw,spec,lt_of_not_ge ?_,cod⟩
  intro short
  obtain ⟨_,_⟩ := normal_of_proper_smooth π g w.support
  exact bad K w hw spec ((r ≫ π).smoothAt_codimOne w.support short).isRegularLocalRing

/-- Pointwise triviality of the action on horizontal germs. It suffices
that the singular locus through each singular ramified branch have larger
codimension than the embedding dimension of the local fibre. In particular
this applies to an isolated singularity of strictly larger local dimension. -/
theorem mon_card_one_of_thin_singular_locus (hp : P.Resolves i π p) (hd : DenseRange i)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (thin : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
            ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e], Etale e → ConnectedSpace A →
              ∀ t : (e ≫ p).fromNormalization.An x.val,
              ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
              ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) →
              ∀ y : (e ≫ p).normalization, y ⤳ t.val.support →
              ¬ IsRegularLocalRing ((e ≫ p).normalization.Os y) →
              fibreEDim ((e ≫ p).fromNormalization.mapOs t.val.support) < Order.coheight y) :
    Nat.card (mon h (⟨Subtype.val,continuous_subtype_val⟩ :
      C(↥(p.an hp.over ⁻¹' {x}),P.π.An s₀)) a).range = 1 := by
  have := hp.projective
  have := IsProjective.isProper p
  by_contra bad
  obtain ⟨n,hn,div⟩ := Nat.exists_prime_and_dvd bad
  obtain ⟨A,e,_,_,t,he,hc,_,_,_,ram,sing,_,allSing,K,_,w,hw,spec,_,cod⟩ :=
    singular_fixed_centre_of_prime hp hd h x a n hn div
  exact (thin A e he hc t ram sing w.support spec (allSing K w hw spec)).not_ge cod

/-- Only singular ramified branches need the numerical test. Neither a
regularity hypothesis on those branches nor a chart for them is required. -/
theorem componentFixed_of_small_fibres (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s₀, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (h : LocalLifts M (period ∘ p.an hp.over))
    (small : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
             ∀ x ∉ locus i π s₀, ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e],
               Etale e → ConnectedSpace A → ∀ t : (e ≫ p).fromNormalization.An x.val,
               ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
               ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) →
               fibreEDim ((e ≫ p).fromNormalization.mapOs t.val.support) ≤ 1) :
    ComponentFixed (⟨p.an hp.over,p.continuous_an hp.over⟩ : C(P.π.An s₀,π.An s₀)) h.covering := by
  have := hp.projective
  have := IsProjective.isProper p
  apply (componentFixed_iff hp hd hc h).mpr
  intro x hx
  obtain ⟨a,ha⟩ := (hc x).nonempty
  refine ⟨⟨a,ha⟩,?_⟩
  by_contra bad
  obtain ⟨n,hn,div⟩ := Nat.exists_prime_and_dvd bad
  obtain ⟨A,e,_,_,t,he,con,_,_,_,ram,sing,_,_,_,_,_,_,_,high,cod⟩ :=
    singular_fixed_centre_of_prime hp hd h x ⟨a,ha⟩ n hn div
  exact high.not_ge (cod.trans (by exact_mod_cast small x hx A e he con t ram sing))

end Modification

section Base
open CategoryTheory.Limits
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X N I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i]

/-- Even without a modification or any regularity, a fixed point in a
quasi-finite cover cannot be isolated above the complement unless the local
fibre has embedding dimension at least the codimension of the point. -/
theorem coheight_le_fibreEDim_of_punctured (r : N ⟶ X) [LocallyQuasiFinite r] [LocallyOfFiniteType r]
    (D : End N) (base : D ≫ r = r) (t : N.pt ℂ) (ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ))
    (fix : D.pt t = t)
    (away : ∀ v : (r ≫ π).An s₀, (r.pt v.val).support ∈ range i → D.pt v.val ≠ v.val)
    (punct : ∀ y : X, y ⤳ r t.support → y ≠ r t.support → y ∈ range i) :
    Order.coheight t.support ≤ fibreEDim (r.mapOs t.support) := by
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  obtain ⟨K,_,w,hw,spec,cod⟩ := fixed_generalization π r D base t ht fix
  have eq : r w.support = r t.support := by
    by_contra ne
    let U : N.Opens := ⟨r ⁻¹' range i,(IsOpenImmersion.isOpen_range i).preimage r.continuous⟩
    obtain ⟨v,hv,df,hU⟩ := complex_fixed_in_open (r ≫ π) D w hw U
      (punct _ (spec.map r.continuous) ne)
    exact away ⟨v,Scheme.pt.ext (hv.trans Sp.map_id.symm)⟩ (by
      change (r.pt v).support ∈ range i; rw [Scheme.pt.support_pt]; exact hU) df
  rwa [(r.isDiscrete_preimage_singleton (r t.support)).eq_of_specializes spec eq rfl] at cod

/-- At an isolated exceptional point the base-only obstruction already forces
an embedding dimension at least equal to the entire local dimension. -/
theorem no_prime_obstruction_of_punctured (x : π.An s₀)
    (punct : ∀ y : X, y ⤳ x.val.support → y ≠ x.val.support → y ∈ range i)
    (small : ∀ (N : Scheme.{0}) (r : N ⟶ X), AlgebraicGeometry.IsIntegral N → nnNormal N →
      IsFinite r → Etale (pullback.snd r i) → ∀ t : r.An x.val,
      ¬ _root_.IsReduced (BranchRing r t.val.support) → ¬ IsRegularLocalRing (N.Os t.val.support) →
      fibreEDim (r.mapOs t.val.support) < Order.coheight t.val.support)
    (n : ℕ) (hn : n.Prime) : ¬ PrimeObstruction i π x n := by
  rintro ⟨N,r,D,t,int,norm,fin,et,base,ord,away,fix,ram,no⟩
  have overPt : r t.val.support = x.val.support := congrArg Scheme.pt.support t.property
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  have cod := coheight_le_fibreEDim_of_punctured r D base t.val ht fix away (by rwa [overPt])
  apply cod.not_gt
  apply small N r int norm fin et t ram
  intro reg
  apply no
  apply invariantTrait_of_regular π r D t.val ht base fix hn (ord ▸ pow_orderOf_eq_one D) reg
  exact ⟨_,genericPoint_specializes _,punct _
    (by rw [← overPt]; exact (genericPoint_specializes _).map r.continuous)
    (by rw [← overPt]; exact generic_differs r t.val.support ram)⟩

end Base

section Length
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

private theorem edim_lt_length (T : Type) [CommRing T] [IsLocalRing T] :
    (embeddingDim T : ℕ∞) < Module.length T T := by
  by_cases h : Module.length T T = ⊤
  · rw [h]; exact WithTop.coe_lt_top _
  obtain ⟨_,_⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)
  have eq : Module.length T (CotangentSpace T) = embeddingDim T := by
    rw [Module.length_eq_of_surjective (R := ResidueField T) residue_surjective,
      Module.length_eq_finrank]; rfl
  rw [← eq]
  exact (Module.length_le_of_surjective (maximalIdeal T).toCotangent
    (maximalIdeal T).toCotangent_surjective).trans_lt
    (Submodule.length_lt (maximalIdeal.isMaximal T).ne_top)

/-- A numerical check on the scheme fibre. The length is module length,
not the number of geometric points or the degree of the generic cover. -/
theorem fibreEDim_lt_length (b : R →+* S) [IsLocalHom b] :
    let T := S ⧸ (maximalIdeal R).map b
    (fibreEDim b : ℕ∞) < Module.length T T := by
  let J := (maximalIdeal R).map b
  have : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top (map_maximalIdeal_le b))
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  exact edim_lt_length (S ⧸ J)

theorem fibreEDim_le_one_of_length_le_two (b : R →+* S) [IsLocalHom b]
    (short : let T := S ⧸ (maximalIdeal R).map b; Module.length T T ≤ 2) :
    fibreEDim b ≤ 1 := by
  have h : (fibreEDim b : ℕ∞) < (↑(2 : ℕ) : ℕ∞) := (fibreEDim_lt_length b).trans_le short
  exact Nat.le_of_lt_succ (ENat.natCast_lt_natCast.mp h)

end Length

section Application
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open Positive.ResolutionArrows Positive.Active Positive.PathGeneration Bridge434.Cech
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}

/-- On a normal affine atlas no connectedness or fundamental group comparison
is assumed. The numerical hypothesis is only on singular ramified branches
of connected finite étale covers of this resolution. It is *not* derived
here from a discrepancy bound. -/
theorem representatives_of_small_fibres [IsAffine R.U] (h : Original J period)
    (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (hn : ∀ y : J.reduced.obj.X, IsDomain (J.reduced.obj.X.Os y) ∧
      IsIntegrallyClosed (J.reduced.obj.X.Os y))
    (small : letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
             ∀ x ∉ locus i J.reduced.obj.π s₀, ∀ (A : Scheme.{0}) (e : A ⟶ P.Y) [IsFinite e],
               Etale e → ConnectedSpace A → ∀ t : (e ≫ p).fromNormalization.An x.val,
               ¬ _root_.IsReduced (BranchRing (e ≫ p).fromNormalization t.val.support) →
               ¬ IsRegularLocalRing ((e ≫ p).normalization.Os t.val.support) →
               fibreEDim ((e ≫ p).fromNormalization.mapOs t.val.support) ≤ 1) :
    ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_,_,he,hr⟩ := SliceEvaluation.removal J.reduced hi hd hn
  have hc := resolution_connected hp hd he.embed.continuous hr
  have hfix := componentFixed_of_small_fibres hp hd hc hl small
  exact representatives h (atlasLifts_of_componentFixed hp hd hc h.reduction.finite hl hfix)
    (tests_of_removable he (analytic_resolution hp s₀ hd).2.1 hr)

end Application

#print axioms fibreEDim
#print axioms fixed_prime_of_fibre
#print axioms fixed_generalization
#print axioms complex_fixed_in_open
#print axioms specialize_fixed_lift
#print axioms fixed_of_regular_generalization
#print axioms fixed_of_small_fibre
#print axioms singular_fixed_centre_of_prime
#print axioms mon_card_one_of_thin_singular_locus
#print axioms componentFixed_of_small_fibres
#print axioms coheight_le_fibreEDim_of_punctured
#print axioms no_prime_obstruction_of_punctured
#print axioms fibreEDim_lt_length
#print axioms fibreEDim_le_one_of_length_le_two
#print axioms representatives_of_small_fibres

end Positive.TheoremSix.KltPrime
