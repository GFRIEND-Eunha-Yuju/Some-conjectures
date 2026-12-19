import SixKltFixed

/-!
# §6.1: arbitrary prime-order actions on local double quotients

This is a condition on the singularity of the *branch itself*, not on a map from
its base. No action on the regular cover is part of the hypotheses. In particular
the deck action need not be linear, nor given by an action on a chosen ambient space.
-/

noncomputable section
open Set AlgebraicGeometry CategoryTheory IsLocalRing
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Geo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 300000

namespace Positive.TheoremSix.KltLocalFixed
open KltGerm KltPrime KltFixed
open private unique_reduction from SixKltFixed

section Completion
open AdicCompletion
variable {S : Type} [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
local notation "T" => AdicCompletion (maximalIdeal S) S
local notation "ι" => algebraMap S T

private theorem faithful : Function.Injective ι := by
  exact AdicCompletion.of_injective (maximalIdeal S) S

private theorem approximates (z : T) (n : ℕ) : ∃ y : S, z - ι y ∈ maximalIdeal T ^ n := by
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (evalₐ (maximalIdeal S) n z)
  refine ⟨y,?_⟩
  rw [maximalIdeal_eq_map,← Ideal.map_pow,← Submodule.restrictScalars_mem S,
    ← Ideal.smul_top_eq_map,pow_smul_top_eq_ker_eval (maximalIdeal S).fg_of_isNoetherianRing,
    LinearMap.mem_ker,← factor_evalₐ_eq_eval _ _ (by simp),map_sub,AdicCompletion.algebraMap_apply,
    evalₐ_of,show (algebraMap S S) y = y from rfl,hy,sub_self,_root_.map_zero]

/-- Evaluate power series at generators of the extended maximal ideal. Completeness
turns surjectivity modulo the variables into surjectivity on the whole ring. -/
private theorem noetherian_completion : IsNoetherianRing T := by
  let _ : WithIdeal S := ⟨maximalIdeal S⟩
  let _ : WithIdeal T := ⟨maximalIdeal T⟩
  have ad : IsAdic (maximalIdeal T) := rfl
  obtain ⟨complete,sep⟩ := ad.isAdicComplete_iff.mp inferInstance
  obtain ⟨w,hw⟩ := (maximalIdeal S).fg_of_isNoetherianRing
  let v : w → T := fun i ↦ ι i.val
  have gen : Ideal.span (range v) = maximalIdeal T := by
    rw [maximalIdeal_eq_map,← congrArg (Ideal.map ι) hw,Ideal.map_span]
    congr 1
    ext x
    exact ⟨fun ⟨i,e⟩ ↦ ⟨_,i.property,e⟩,fun ⟨y,hy,e⟩ ↦ ⟨⟨y,hy⟩,e⟩⟩
  have hx : MvPowerSeries.HasEval v := by
    refine ⟨fun i ↦ WithIdeal.isTopologicallyNilpotent_of_mem ?_,by simp [Filter.cofinite_eq_bot]⟩
    change v i ∈ maximalIdeal T
    rw [← gen]; exact Ideal.subset_span (Set.mem_range_self i)
  have hc : Continuous ι := (WithIdeal.uniformContinuous_of_map_le (f := ι)
    (le_of_eq AdicCompletion.maximalIdeal_eq_map.symm)).continuous
  let F := MvPowerSeries.eval₂Hom hc hx
  let L : Ideal (MvPowerSeries w S) := Ideal.span (range MvPowerSeries.X)
  have eq : L.map F = maximalIdeal T := by
    have h : F ∘ MvPowerSeries.X = v := by
      unfold F; rw [MvPowerSeries.coe_eval₂Hom]; exact funext (MvPowerSeries.eval₂_X ι v)
    unfold L; rw [Ideal.map_span,← Set.range_comp,h,gen]
  have : IsHausdorff (L.map F) T := eq.symm ▸ (inferInstance : IsHausdorff (maximalIdeal T) T)
  apply isNoetherianRing_of_surjective _ _ F
  apply surjective_of_mk_map_comp_surjective (I := L)
  intro z
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y,hy⟩ := approximates z 1
  refine ⟨MvPowerSeries.C y,Eq.symm (Ideal.Quotient.eq.mpr ?_)⟩
  rw [eq]; unfold F; rw [MvPowerSeries.coe_eval₂Hom,MvPowerSeries.eval₂_C]
  rwa [pow_one] at hy

/-- Regularity survives passage to the complete local ring used to extract a unit root. -/
theorem regular_completion (S : Type) [CommRing S] [IsRegularLocalRing S] :
    IsRegularLocalRing (AdicCompletion (maximalIdeal S) S) := by
  let A := AdicCompletion (maximalIdeal S) S
  have : IsNoetherianRing A := noetherian_completion
  have : (maximalIdeal A).LiesOver (maximalIdeal S) :=
    ⟨(maximalIdeal_comap (algebraMap S A)).symm⟩
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [AdicCompletion.spanFinrank_maximalIdeal_eq,(isRegularLocalRing_iff S).mp inferInstance,
    ← maximalIdeal_height_eq_ringKrullDim,← maximalIdeal_height_eq_ringKrullDim,
    Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal S) (maximalIdeal A)]
  exact WithBot.coe_le_coe.mpr le_self_add

private theorem comparison {f g : T →+* T} (hf : ∀ x ∈ maximalIdeal T, f x ∈ maximalIdeal T)
    (hg : ∀ x ∈ maximalIdeal T, g x ∈ maximalIdeal T) (h : ∀ y : S, f (ι y) = g (ι y)) : f = g := by
  have cont (l : T →+* T) (hl : ∀ x ∈ maximalIdeal T, l x ∈ maximalIdeal T) (n : ℕ) :
      maximalIdeal T ^ n ≤ (maximalIdeal T ^ n).comap l := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    apply Ideal.pow_right_mono
    exact Ideal.map_le_iff_le_comap.mpr (fun {a} ha ↦ hl a ha)
  apply RingHom.ext
  apply congrFun (IsHausdorff.funext' (maximalIdeal T) (f := ⇑f) (g := ⇑g) ?_)
  intro n z
  obtain ⟨y,hy⟩ := approximates z n
  have a : f (z - ι y) ∈ maximalIdeal T ^ n := cont f hf n hy
  have b : g (z - ι y) ∈ maximalIdeal T ^ n := cont g hg n hy
  rw [map_sub,h] at a
  rw [map_sub] at b
  exact (Ideal.Quotient.eq.mpr a).trans (Ideal.Quotient.eq.mpr b).symm

/-- Extend a local map into the completion, using its compatible reductions. -/
private theorem extend (f : S →+* T) (hf : ∀ y ∈ maximalIdeal S, f y ∈ maximalIdeal T) :
    ∃ F : T →+* T, ∀ y, F (ι y) = f y := by
  let I := maximalIdeal S
  let J := maximalIdeal T
  have cont (n : ℕ) : I ^ n ≤ (J ^ n).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    apply Ideal.pow_right_mono
    exact Ideal.map_le_iff_le_comap.mpr (fun {a} ha ↦ hf a ha)
  let g (n : ℕ) : T →+* T ⧸ J ^ n :=
    (Ideal.Quotient.lift (I ^ n) ((Ideal.Quotient.mk (J ^ n)).comp f)
      (fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (cont n hx))).comp (evalₐ I n).toRingHom
  have compat {m n : ℕ} (h : m ≤ n) : (Ideal.Quotient.factorPow J h).comp (g n) = g m := by
    apply RingHom.ext
    intro z
    obtain ⟨z,rfl⟩ := mk_surjective I S z
    change Ideal.Quotient.mk (J ^ m) (f (z.val n)) = Ideal.Quotient.mk (J ^ m) (f (z.val m))
    rw [Ideal.Quotient.eq,← map_sub]
    apply cont m
    exact Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk I h z)
  refine ⟨IsAdicComplete.liftRingHom J g compat,?_⟩
  apply congrFun (IsHausdorff.funext' J (f := fun y ↦ IsAdicComplete.liftRingHom J g compat (ι y))
    (g := ⇑f) ?_)
  intro n y
  rw [IsAdicComplete.mk_liftRingHom]
  rfl

omit [IsNoetherianRing S] in
private theorem reduction (a : S →+* ℂ) (ha : Function.Surjective a) :
    ∃ b : T →+* ℂ, ∀ y, b (ι y) = a y := by
  have h : ∀ x ∈ maximalIdeal S, a x = 0 := fun x hx ↦
    RingHom.mem_ker.mp ((ker_eq_maximalIdeal a ha).symm ▸ hx)
  refine ⟨(Ideal.Quotient.lift _ a h).comp (evalOneₐ (maximalIdeal S)).toRingHom,fun y ↦ ?_⟩
  rfl

end Completion

section Hensel
open Polynomial
private theorem sqrt_unit {A : Type} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] (s : ℂ →+* A) (e : A →+* ℂ) (he : ∀ z, e (s z) = z)
    {u : A} (hu : IsUnit u) : ∃ a : A, a^2 = u := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (e u) (by decide : 0 < 2)
  have h : z ≠ 0 := fun h ↦ (hu.map e).ne_zero (by rw [← hz,h]; norm_num)
  have mem : (X^2 - C u).eval (s z) ∈ maximalIdeal A := by
    rw [← ker_eq_maximalIdeal e (fun z ↦ ⟨_,he z⟩),RingHom.mem_ker]
    simp [he,hz]
  have unit : IsUnit ((derivative (X^2 - C u)).eval (s z)) := by
    have num : IsUnit (2 : A) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map s
    simpa [derivative_X_pow,one_add_one_eq_two] using num.mul ((isUnit_iff_ne_zero.mpr h).map s)
  obtain ⟨a,ha,_⟩ := HenselianRing.is_henselian _ (monic_X_pow_sub_C u (by decide : 2 ≠ 0))
    (s z) mem (unit.map _)
  exact ⟨a,by simpa [Polynomial.IsRoot,sub_eq_zero] using ha⟩
end Hensel

section Double
variable {S : Type} [CommRing S] [IsDomain S] (d : S →+* S)
local notation "B" => d.eqLocus (RingHom.id S)

private def evenMul {x y : S} (hx : d x = -x) (hy : d y = -y) : B :=
  ⟨x*y,by change d (x*y) = x*y; rw [map_mul,hx,hy,neg_mul_neg]⟩

private theorem descends_dvd {a b : B} (h : a.val ∣ b.val) : a ∣ b := by
  obtain ⟨z,hz⟩ := h
  by_cases h0 : a.val = 0
  · have : b = 0 := Subtype.ext (by rw [hz,h0,zero_mul]; rfl)
    rw [this]; exact dvd_zero _
  have e : d z = z := by
    apply mul_left_cancel₀ h0
    conv_lhs => lhs; rw [← show d a.val = a.val from a.property]
    rw [← map_mul,← hz]; exact b.property
  exact ⟨⟨z,e⟩,Subtype.ext hz⟩

/-- Common factors upstairs are tested by their norm. This avoids any claim that
prime factors of invariant elements are themselves invariant. -/
private theorem norm_coprime [UniqueFactorizationMonoid S] (dd : ∀ z, d (d z) = z) (σ : B ≃+* B)
    {a b : B} (h : IsRelPrime a.val b.val) : IsRelPrime (σ a).val (σ b).val := by
  intro t ha hb
  let N : B := ⟨t*d t,by change d (t*d t) = t*d t; rw [map_mul,dd,mul_comm]⟩
  have test (u : B) (hu : t ∣ (σ u).val) : (σ.symm N).val ∣ u.val ^ 2 := by
    have v : N ∣ σ u ^ 2 := by
      apply descends_dvd d
      have hd := map_dvd d hu
      rw [show d (σ u).val = (σ u).val from (σ u).property] at hd
      change t * d t ∣ (σ u).val ^ 2
      rw [sq]; exact mul_dvd_mul hu hd
    have w := map_dvd σ.symm v
    rw [map_pow,σ.symm_apply_apply] at w
    exact map_dvd (B).subtype w
  have hh : IsUnit (σ.symm N).val := h.pow (test a ha) (test b hb)
  have unit : IsUnit (σ.symm N) := by
    exact isUnit_of_dvd_one (descends_dvd d (b := 1) hh.dvd)
  have u := (unit.map σ).map (B).subtype
  rw [σ.apply_symm_apply] at u
  exact isUnit_of_mul_isUnit_left u

private def tr (dd : ∀ z, d (d z) = z) (z : S) : B :=
  ⟨z + d z,by change d (z + d z) = z + d z; rw [map_add,dd,add_comm]⟩

omit [IsDomain S] in
private theorem oddPart (dd : ∀ z, d (d z) = z) (z : S) : d (z - d z) = -(z - d z) := by
  rw [map_sub,dd,neg_sub]

private theorem root_exists [UniqueFactorizationMonoid S] {A : Type} [CommRing A] [IsDomain A]
    (dd : ∀ z, d (d z) = z) (σ : B ≃+* B) (i : S →+* A) (hi : Function.Injective i)
    (roots : ∀ u : S, IsUnit u → ∃ r : A, r ^ 2 = i u) {x y : S} (nx : x ≠ 0)
    (hx : d x = -x) (hy : d y = -y) (cop : IsRelPrime x y) :
    ∃ r : A, r ≠ 0 ∧ r ^ 2 = i (σ (evenMul d hx hx)).val ∧
      ∀ z, r ∣ i (σ (evenMul d hx (oddPart d dd z))).val := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid S
  let u := evenMul d hx hx
  let v := evenMul d hy hy
  have mul : (σ u).val * (σ v).val = (σ (evenMul d hx hy)).val ^ 2 := by
    have h : u*v = evenMul d hx hy ^ 2 := by
      apply Subtype.ext; change x*x*(y*y) = (x*y)^2; ring
    exact congrArg Subtype.val (show σ u * σ v = _ by rw [← map_mul,h,map_pow])
  have rel := norm_coprime d dd σ (a := u) (b := v) (by
    change IsRelPrime (x*x) (y*y); rw [← sq,← sq]; exact cop.pow)
  obtain ⟨w,t,eq⟩ := exists_associated_pow_of_mul_eq_pow
    (rel (gcd_dvd_left _ _) (gcd_dvd_right _ _)) mul
  obtain ⟨a,ha⟩ := roots t t.isUnit
  have e : (i w * a) ^ 2 = i (σ u).val := by rw [mul_pow,ha,← map_pow,← map_mul,eq]
  refine ⟨i w * a,?_,e,?_⟩
  · intro h
    have zero : (σ u).val = 0 := hi (by rw [← e,h,map_zero]; norm_num)
    exact mul_ne_zero nx nx (congrArg Subtype.val (σ.injective
      (show σ u = σ 0 by rw [map_zero]; exact Subtype.ext zero)))
  intro z
  let hz := oddPart d dd z
  have q : evenMul d hx hz ^ 2 = u * evenMul d hz hz := by
    apply Subtype.ext; change (x*(z-d z))^2 = x*x*((z-d z)*(z-d z)); ring
  have dv : w ^ 2 ∣ (σ (evenMul d hx hz)).val ^ 2 := by
    have ev : (σ (evenMul d hx hz)).val ^ 2 = (σ u).val * (σ (evenMul d hz hz)).val :=
      congrArg Subtype.val (show σ (evenMul d hx hz) ^ 2 = _ by rw [← map_pow,q,map_mul])
    rw [ev,← eq,mul_assoc]; exact dvd_mul_right _ _
  have ua := isUnit_of_mul_isUnit_left (show IsUnit (a*a) by rw [← sq,ha]; exact t.isUnit.map i)
  apply dvd_trans _ (map_dvd i ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd
    (by decide : 2 ≠ 0)).mp dv))
  simpa using mul_dvd_mul (dvd_refl (i w)) (ua.dvd : a ∣ 1)

omit [IsDomain S] in
/-- Recover the image of every element from its trace and its odd part. In the
fraction field the formula is `F(z) = (φ(z + dz) + φ(x(z - dz))/r)/2`.
Divisibility in `root_exists` is what makes it an actual local-ring construction. -/
private theorem reconstruct {A : Type} [CommRing A] [IsDomain A]
    (dd : ∀ z, d (d z) = z) (φ : B →+* A) (two : IsUnit (2 : A)) {x : S}
    (hx : d x = -x) {r : A} (nr : r ≠ 0) (hr : r ^ 2 = φ (evenMul d hx hx))
    (div : ∀ z, r ∣ φ (evenMul d hx (oddPart d dd z))) :
    ∃ F : S →+* A, ∀ t : B, F t.val = φ t := by
  let t := tr d dd
  let u := fun z ↦ evenMul d hx (oddPart d dd z)
  have nz := mul_ne_zero two.ne_zero nr
  have existsF (z : S) : ∃ a, 2 * r * a = r * φ (t z) + φ (u z) := by
    obtain ⟨b,hb⟩ := div z
    obtain ⟨a,ha⟩ := (two.dvd : (2:A) ∣ φ (t z) + b)
    refine ⟨a,?_⟩
    rw [show φ (u z) = r * b from hb,← mul_add,ha]; ring
  choose f hf using existsF
  have inv (a : B) : f a.val = φ a := by
    have ht : t a.val = a + a := Subtype.ext (by
      change a.val + d a.val = a.val + a.val; rw [show d a.val = a.val from a.property])
    have hu : u a.val = 0 := Subtype.ext (by
      change x*(a.val-d a.val) = 0; rw [show d a.val = a.val from a.property,sub_self,mul_zero])
    apply mul_left_cancel₀ nz
    rw [hf,ht,hu,map_zero,map_add]; ring
  refine ⟨{toFun := f, map_one' := (inv 1).trans (map_one φ), map_zero' := (inv 0).trans (map_zero φ),
           map_add' := ?_, map_mul' := ?_},inv⟩
  swap
  · intro z w
    have ht : t (z+w) = t z + t w := by
      apply Subtype.ext; change z+w+d (z+w) = z+d z+(w+d w); rw [map_add]; ring
    have hu : u (z+w) = u z + u w := by
      apply Subtype.ext; change x*(z+w-d (z+w)) = x*(z-d z)+x*(w-d w); rw [map_add]; ring
    apply mul_left_cancel₀ nz
    rw [mul_add,hf,hf,hf,ht,hu,map_add,map_add]; ring
  intro z w
  have ht : 2 * evenMul d hx hx * t (z*w) = evenMul d hx hx * t z * t w + u z * u w := by
    apply Subtype.ext
    rw [← one_add_one_eq_two]
    change (1+1)*(x*x)*(z*w+d (z*w)) = (x*x)*(z+d z)*(w+d w) + x*(z-d z)*(x*(w-d w))
    rw [map_mul]; ring
  have hu : 2 * u (z*w) = t z * u w + u z * t w := by
    apply Subtype.ext
    rw [← one_add_one_eq_two]
    change (1+1)*(x*(z*w-d (z*w))) = (z+d z)*(x*(w-d w)) + x*(z-d z)*(w+d w)
    rw [map_mul]; ring
  have a := congrArg φ ht
  have b := congrArg φ hu
  simp only [map_add,map_mul,map_ofNat,← hr] at a b
  apply mul_left_cancel₀ (mul_ne_zero nz nz)
  rw [mul_assoc, hf, mul_mul_mul_comm (2*r) (2*r) (f z) (f w),hf,hf]
  linear_combination a + r * b

omit [IsDomain S] in
private theorem square_id {A : Type} [CommRing A] [IsDomain A] (dd : ∀ z, d (d z) = z)
    (i : S →+* A) (F : A →+* A) (h : ∀ t : B, F (i t.val) = i t.val) (z : S) :
    F (F (i z)) = i z := by
  have trace : F (i z + i (d z)) = i z + i (d z) := by
    rw [← map_add]; exact h (tr d dd z)
  have norm : F (i z * i (d z)) = i z * i (d z) := by
    rw [← map_mul]; exact h ⟨z*d z,by change d (z*d z) = z*d z; rw [map_mul,dd,mul_comm]⟩
  rw [map_add] at trace
  rw [map_mul] at norm
  have e : (F (i z) - i z) * (F (i z) - i (d z)) = 0 := by
    linear_combination F (i z) * trace - norm
  rcases mul_eq_zero.mp e with e | e
  · rw [sub_eq_zero.mp e,sub_eq_zero.mp e]
  rw [sub_eq_zero.mp e]
  rw [sub_eq_zero.mp e,add_comm] at trace
  exact add_right_cancel trace

end Double

section Action
variable {R A : Type} [CommRing R] [CommRing A]

private theorem bijective {p : ℕ} (σ : R →+* R) (hp : 0 < p) (per : ∀ x, σ^[p] x = x) :
    Function.Bijective σ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  constructor
  · intro x y eq
    exact (per x).symm.trans ((congrArg (σ^[n]) eq).trans (per y))
  intro x
  exact ⟨σ^[n] x,(Function.iterate_succ_apply' σ n x).symm.trans (per x)⟩

/-- A lift whose order divides `2p` suffices: for odd p, its `(p+1)`st power
retains the prescribed action on the quotient. -/
private theorem adjust {p : ℕ} (hp : p.Prime) (σ : R →+* R) (per : ∀ x, σ^[p] x = x)
    (j : R →+* A) (F : A →+* A) (hj : ∀ x, F (j x) = j (σ x)) (h : F ^ (p*2) = 1) :
    ∃ δ : A →+* A, (∀ x, δ (j x) = j (σ x)) ∧ ∀ y, δ^[p^2] y = y := by
  rcases hp.eq_two_or_odd with rfl | odd
  · refine ⟨F,hj,fun y ↦ ?_⟩
    rw [← RingHom.coe_pow,show 2^2 = 2*2 by rfl,h]; rfl
  obtain ⟨k,hk⟩ := Nat.odd_iff.mpr odd
  refine ⟨F ^ (p+1),?_,?_⟩
  · intro x
    have comm : Function.Semiconj j σ F := fun y ↦ (hj y).symm
    rw [RingHom.coe_pow,← comm.iterate_right (p+1) x,Function.iterate_succ_apply',per]
  intro y
  have e : (p+1)*p^2 = (p*2)*((k+1)*p) := by rw [hk]; ring
  rw [← RingHom.coe_pow,← pow_mul,e,pow_mul,h,one_pow]; rfl

end Action

section Local
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsRegularLocalRing S]
local notation "T" => AdicCompletion (maximalIdeal S) S
local notation "ι" => algebraMap S T

/-- A regular local double quotient, allowing fixed divisors and even the
trivial action. No choice of coordinates, factorization, base or lift. -/
def DoubleQuotient (R : Type) [CommRing R] : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : IsRegularLocalRing S) (d : S →+* S),
    (∀ z, d (d z) = z) ∧ Nonempty (R ≃+* d.eqLocus (RingHom.id S))

/-- If the involution is trivial on cotangent vectors, its ideal of differences
is contained in its own product with the maximal ideal. Nakayama then kills it. -/
private theorem odd_parameter (d : S →+* S) (dd : ∀ z, d (d z) = z) (t : S) (ht : t+t = 1)
    (a : S →+* ℂ) (ha : Function.Surjective a) (ad : ∀ z, a (d z) = a z)
    (moved : ∃ z, d z ≠ z) : ∃ x, d x = -x ∧ x ∈ maximalIdeal S ∧ x ∉ maximalIdeal S ^ 2 := by
  let M := maximalIdeal S
  let J := Ideal.span {z : S | d z = -z}
  have ker : RingHom.ker a = M := ker_eq_maximalIdeal a ha
  have mem (z : S) : z - d z ∈ M := by
    rw [← ker,RingHom.mem_ker,map_sub,ad,sub_self]
  have diff (z : S) : z - d z ∈ J := Ideal.subset_span (oddPart d dd z)
  have half (z : S) (hz : d z = -z) : t * (z - d z) = z := by
    rw [hz,sub_neg_eq_add,mul_add,← add_mul,ht,one_mul]
  by_contra! bad
  have prod (z : S) (hz : z ∈ M ^ 2) : z - d z ∈ M * J := by
    rw [sq] at hz
    refine Submodule.mul_induction_on hz (fun y hy w hw ↦ ?_) (fun x y hx hy ↦ ?_)
    · have md : d y ∈ M := by rwa [← ker,RingHom.mem_ker,ad,← RingHom.mem_ker,ker]
      rw [map_mul,show y*w-d y*d w = w*(y-d y)+d y*(w-d w) by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_mul hw (diff _)) (Ideal.mul_mem_mul md (diff _))
    · rw [map_add,add_sub_add_comm]; exact Ideal.add_mem _ hx hy
  have le : J ≤ M • J := by
    rw [Ideal.smul_eq_mul]; apply Ideal.span_le.mpr
    intro z hz
    have hm : z ∈ M := half z hz ▸ M.mul_mem_left t (mem z)
    exact half z hz ▸ (M*J).mul_mem_left t (prod z (bad z hz hm))
  have eq := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot M J J.fg_of_isNoetherianRing
    le (maximalIdeal_le_jacobson _)
  obtain ⟨z,hz⟩ := moved
  exact hz (sub_eq_zero.mp (show z - d z = 0 from Ideal.mem_bot.mp (eq ▸ diff z))).symm

/-- In the reflection case, reducing the invariant ring modulo `x²` gives
precisely the regular slice of the cover modulo `x`. -/
private theorem reflection [IsNoetherianRing R] (b : R →+* S) (inj : Function.Injective b)
    (d : S →+* S) (dd : ∀ z, d (d z) = z) (fix : ∀ z, d (b z) = b z)
    (inv : ∀ z, d z = z → ∃ a, b a = z) (t : R) (ht : t+t = 1)
    {x : S} (hx : d x = -x) (hm : x ∈ maximalIdeal S) (h2 : x ∉ maximalIdeal S ^ 2)
    (line : ∀ z, d z = -z → x ∣ z) : IsRegularLocalRing R := by
  have := IsRegularLocalRing.isDomain S
  have : IsDomain R := inj.isDomain b
  have nx := (IsRegularLocalRing.prime_of_parameter S x hm h2).ne_zero
  obtain ⟨u,hu⟩ := inv (x*x) (by rw [map_mul,hx,neg_mul_neg])
  have nu : u ≠ 0 := fun h ↦ mul_ne_zero nx nx (by rw [← hu,h,map_zero])
  let I := Ideal.span ({x} : Set S)
  let q := Ideal.Quotient.mk I
  let f := q.comp b
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨v,hv⟩ := inv (z+d z) (by rw [map_add,dd,add_comm])
    refine ⟨t*v,?_⟩
    change q (b (t*v)) = q z
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    rw [map_mul,hv,show z - b t * (z + d z) = b t * (z-d z) by
      have ht' : b t * z + b t * z = z := by rw [← add_mul,← map_add,ht,map_one,one_mul]
      rw [mul_add,mul_sub]; abel_nf; linear_combination -ht']
    exact I.mul_mem_left _ (Ideal.mem_span_singleton.mpr (line _ (oddPart d dd z)))
  have ker : RingHom.ker f = Ideal.span {u} := by
    apply le_antisymm
    · intro v hv
      obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
        (show q (b v) = 0 from hv))
      have odd : d z = -z := by
        have e := congrArg d hz
        rw [fix,map_mul,hx,hz,neg_mul] at e
        apply mul_left_cancel₀ nx
        rw [mul_neg,e,neg_neg]
      obtain ⟨w,hw⟩ := line _ odd
      have even : d w = w := by
        apply mul_left_cancel₀ nx
        rw [hw,map_mul,hx,neg_mul] at odd
        exact neg_injective odd
      obtain ⟨a,rfl⟩ := inv w even
      exact Ideal.mem_span_singleton.mpr ⟨a,inj (by rw [map_mul,hu,hz,hw,mul_assoc])⟩
    · apply (Ideal.span_singleton_le_iff_mem _).mpr
      change q (b u) = 0
      rw [hu]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have : IsRegularLocalRing (S ⧸ I) := IsRegularLocalRing.quotient_singleton hm h2
  have : IsRegularLocalRing (R ⧸ Ideal.span {u}) := by
    rw [← ker]; exact IsRegularLocalRing.of_ringEquiv (RingHom.quotientKerEquivOfSurjective sur).symm
  exact IsRegularLocalRing.of_quotient_singleton (mem_nonZeroDivisors_of_ne_zero nu)

/-- Regularity or a coprime pair is a theorem, not part of the quotient model.
In the singular case one of the two odd elements is a regular parameter. -/
theorem regular_or_pair (d : S →+* S) (dd : ∀ z, d (d z) = z)
    (w : R ≃+* d.eqLocus (RingHom.id S)) (s : ℂ →+* R) (e : R →+* ℂ)
    (he : ∀ z, e (s z) = z) :
    IsRegularLocalRing R ∨ ∃ x y, x ∈ maximalIdeal S ∧ x ∉ maximalIdeal S ^ 2 ∧
      d x = -x ∧ d y = -y ∧ IsRelPrime x y := by
  have := IsRegularLocalRing.isDomain S
  let b := (d.eqLocus (RingHom.id S)).subtype.comp w.toRingHom
  have inj : Function.Injective b := Subtype.val_injective.comp w.injective
  have fix (z : R) : d (b z) = b z := (w z).property
  have inv (z : S) (h : d z = z) : ∃ t, b t = z := by
    refine ⟨w.symm ⟨z,h⟩,?_⟩; exact congrArg Subtype.val (w.apply_symm_apply _)
  by_cases moved : ∃ z, d z ≠ z
  · let t := s (1/2)
    have ht : t+t = 1 := by unfold t; rw [← map_add,show (1:ℂ)/2 + 1/2 = 1 by norm_num,map_one]
    obtain ⟨fin,noeth⟩ := finite_involution b inj d dd fix inv t ht
    obtain ⟨a,ha⟩ := extend_reduction s e he b inj fin.to_isIntegral
    have sa (z : ℂ) : a ((b.comp s) z) = z := (RingHom.congr_fun ha _).trans (he z)
    have ad : a.comp d = a := unique_reduction (b.comp s) a _ sa (fun z ↦ by
      change a (d (b (s z))) = z; rw [fix]; exact sa z)
    obtain ⟨x,hx,hm,h2⟩ := odd_parameter d dd (b t) (by rw [← map_add,ht,map_one]) a
      (fun z ↦ ⟨_,sa z⟩) (RingHom.congr_fun ad) moved
    by_cases line : ∀ y, d y = -y → x ∣ y
    · exact Or.inl (reflection b inj d dd fix inv t ht hx hm h2 line)
    push Not at line
    obtain ⟨y,hy,nd⟩ := line
    exact Or.inr ⟨x,y,hm,h2,hx,hy,
      (IsRegularLocalRing.prime_of_parameter S x hm h2).irreducible.isRelPrime_iff_not_dvd.mpr nd⟩
  · push Not at moved
    exact Or.inl (IsRegularLocalRing.of_ringEquiv
      (RingEquiv.ofBijective b ⟨inj,fun z ↦ inv _ (moved z)⟩).symm)

/-- Lift *any* complex automorphism of the quotient to the completed regular
local cover. The two possible lifts may both have twice the prescribed order. -/
theorem lift_double
    (d : S →+* S) (dd : ∀ z, d (d z) = z) {x y : S} (nx : x ≠ 0)
    (hx : d x = -x) (hy : d y = -y) (cop : IsRelPrime x y)
    (w : R ≃+* d.eqLocus (RingHom.id S)) (s : ℂ →+* R) (e : R →+* ℂ) (σ : R →+* R)
    (he : ∀ z, e (s z) = z) (hs : ∀ z, σ (s z) = s z)
    {p : ℕ} (hp : p.Prime) (per : ∀ z, σ^[p] z = z) :
    ∃ (a : T →+* ℂ) (δ : T →+* T), (∀ z, a (ι (w z).val) = e z) ∧
      (∀ z, δ (ι (w z).val) = ι (w (σ z)).val) ∧ ∀ z, δ^[p ^ 2] z = z := by
  have := IsRegularLocalRing.isDomain S
  have := IsRegularLocalRing.uniqueFactorizationMonoid S
  have reg := regular_completion S
  have := IsRegularLocalRing.isDomain T
  let B := d.eqLocus (RingHom.id S)
  let b := B.subtype.comp w.toRingHom
  have inj : Function.Injective b := Subtype.val_injective.comp w.injective
  have fix (z : R) : d (b z) = b z := (w z).property
  have inv (z : S) (h : d z = z) : ∃ t, b t = z := by
    refine ⟨w.symm ⟨z,h⟩,?_⟩
    exact congrArg Subtype.val (w.apply_symm_apply _)
  have fin := (finite_involution b inj d dd fix inv (s (1/2)) (by
    rw [← map_add,show (1:ℂ)/2 + 1/2 = 1 by norm_num,map_one])).1
  obtain ⟨c,hc⟩ := extend_reduction s e he b inj fin.to_isIntegral
  have sc (z : ℂ) : c ((b.comp s) z) = z := (RingHom.congr_fun hc _).trans (he z)
  obtain ⟨a,ha⟩ := reduction c (fun z ↦ ⟨_,sc z⟩)
  let j := (ι).comp b
  let s' := j.comp s
  have sa (z : ℂ) : a (s' z) = z := (ha _).trans (sc z)
  let σ' := (w.symm.trans (RingEquiv.ofBijective σ (bijective σ hp.pos per))).trans w
  obtain ⟨r,nr,hr,div⟩ := root_exists d dd σ' ι faithful
    (fun u hu ↦ sqrt_unit s' a sa (hu.map ι)) nx hx hy cop
  have two : IsUnit (2:T) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℂ))).map s'
  obtain ⟨f,hf⟩ := reconstruct d dd ((ι).comp (B.subtype.comp σ'.toRingHom)) two hx nr hr div
  have acts (t : R) : f (b t) = j (σ t) := by
    have eq : σ' (w t) = w (σ t) := by
      change w (σ (w.symm (w t))) = _; rw [w.symm_apply_apply]
    exact (hf (w t)).trans (congrArg (fun z : B ↦ ι z.val) eq)
  have af : a.comp f = c := unique_reduction (b.comp s) c _ sc (fun z ↦ by
    change a (f (b (s z))) = z; rw [acts,hs]; exact sa z)
  have ker := ker_eq_maximalIdeal a (fun z ↦ ⟨_,sa z⟩)
  have loc (z : S) (hz : z ∈ maximalIdeal S) : f z ∈ maximalIdeal T := by
    rw [← ker,RingHom.mem_ker,← RingHom.comp_apply,af,← RingHom.mem_ker,
      ker_eq_maximalIdeal c (fun z ↦ ⟨_,sc z⟩)]
    exact hz
  obtain ⟨F,hF⟩ := extend f loc
  have act (t : R) : F (j t) = j (σ t) := (hF _).trans (acts t)
  have comm : Function.Semiconj j σ F := fun t ↦ (act t).symm
  have fixp (t : B) : (F ^ p) (ι t.val) = ι t.val := by
    obtain ⟨z,rfl⟩ := w.surjective t
    change (F ^ p) (j z) = j z
    rw [RingHom.coe_pow,← comm.iterate_right p z,per]
  have full : F ^ (p*2) = 1 := by
    have rec' : a.comp (F ^ (p*2)) = a := unique_reduction s' a _ sa (fun z ↦ by
      change a ((F ^ (p*2)) (j (s z))) = z
      rw [RingHom.coe_pow,← comm.iterate_right (p*2) (s z),
        Function.iterate_fixed (hs z)]; exact sa z)
    refine comparison ?_ (fun _ h ↦ h) (fun z ↦ ?_)
    · intro z hz
      rw [← ker,RingHom.mem_ker,← RingHom.comp_apply,rec',← RingHom.mem_ker,ker]
      exact hz
    rw [pow_mul,sq]
    exact square_id d dd ι (F ^ p) fixp z
  obtain ⟨δ,hδ,per'⟩ := adjust hp σ per j F act full
  exact ⟨a,δ,fun z ↦ (ha _).trans (RingHom.congr_fun hc z),hδ,per'⟩

/-- Equivariant slice through the closed point with prescribed principal open
on its generic point. No condition on the order relative to the double cover. -/
theorem slice_double (chart : DoubleQuotient R) (s : ℂ →+* R) (e : R →+* ℂ) (σ : R →+* R)
    (he : ∀ z, e (s z) = z) (hs : ∀ z, σ (s z) = s z)
    {p : ℕ} (hp : p.Prime) (per : ∀ z, σ^[p] z = z) {f : R} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : R →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      q f ≠ 0 ∧ a.comp q = e ∧ τ.comp q = q.comp σ ∧ a.comp τ = a ∧ ∀ z, τ^[p^2] z = z := by
  obtain ⟨U,_,reg,d,dd,⟨w⟩⟩ := chart
  rcases regular_or_pair d dd w s e he with regular | ⟨x,y,hm,h2,hx,hy,cop⟩
  · have fix : e.comp σ = e := unique_reduction s e _ he (fun z ↦ by rw [RingHom.comp_apply,hs,he])
    have pow (z : R) : σ^[p^2] z = z := by
      rw [sq,Function.iterate_mul]; exact Function.iterate_fixed (per z) p
    obtain ⟨A,_,da,va,q,a,τ,noeth,_,nf,aq,tq,at',pt⟩ :=
      slice_prime_power s e σ he hs (RingHom.congr_fun fix) pow hp hf
    exact ⟨A,_,da,va,q,a,τ,noeth,nf,aq,tq,at',pt⟩
  have nx := (IsRegularLocalRing.prime_of_parameter U x hm h2).ne_zero
  let C := AdicCompletion (maximalIdeal U) U
  have reg' := regular_completion U
  let j : R →+* C := (algebraMap U C).comp ((d.eqLocus (RingHom.id U)).subtype.comp w.toRingHom)
  have inj : Function.Injective j := faithful.comp (Subtype.val_injective.comp w.injective)
  obtain ⟨a,δ,aj,dj,pow⟩ := lift_double d dd nx hx hy cop w s e σ he hs hp per
  have ae : a.comp j = e := RingHom.ext aj
  have de : δ.comp j = j.comp σ := RingHom.ext dj
  have sc (z : ℂ) : a ((j.comp s) z) = z := (aj _).trans (he z)
  have dc (z : ℂ) : δ ((j.comp s) z) = (j.comp s) z := (dj _).trans (congrArg j (hs z))
  have fix : a.comp δ = a := unique_reduction (j.comp s) a _ sc
    (fun z ↦ by rw [RingHom.comp_apply,dc,sc])
  have jf : j f ≠ 0 := fun h ↦ hf (inj (h.trans (map_zero _).symm))
  obtain ⟨A,_,da,va,q,b,τ,noeth,_,nf,bq,tq,bt,per'⟩ :=
    slice_prime_power (j.comp s) a δ sc dc (RingHom.congr_fun fix) pow hp jf
  refine ⟨A,_,da,va,q.comp j,b,τ,noeth,nf,?_,?_,bt,per'⟩
  · rw [← RingHom.comp_assoc,bq,ae]
  · rw [← RingHom.comp_assoc,tq,RingHom.comp_assoc,de]; rfl

end Local

section Plane
open KltFixed.ScalarPlane
open private S origin d d4 s section_point from SixKltFixed

/-- The scalar-plane quotient is singular (`ScalarPlane.singular`), so the
non-reflection branch of `regular_or_pair` is actually used in this example. -/
theorem plane_double : DoubleQuotient branch := by
  have reg : IsRegularLocalRing S := IsRegularRing.isRegularLocalRing_localization origin
  exact ⟨S,_,reg,d.comp d,d4,⟨RingEquiv.refl _⟩⟩

/-- Canonical complex constants on the singular plane quotient. -/
def planeConstants : ℂ →+* branch := s

/-- The action here is arbitrary, not just the residual scalar involution. -/
theorem plane_slice (σ : branch →+* branch) (hs : ∀ z, σ (planeConstants z) = planeConstants z)
    {p : ℕ} (hp : p.Prime) (per : ∀ z, σ^[p] z = z) {f : branch} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : branch →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      q f ≠ 0 ∧ a.comp q = point ∧ τ.comp q = q.comp σ ∧ a.comp τ = a ∧ ∀ z, τ^[p^2] z = z :=
  slice_double plane_double planeConstants point σ section_point hs hp per hf

end Plane

section Formal
variable {R : Type} [CommRing R] [IsLocalRing R]
local notation "C" => AdicCompletion (maximalIdeal R) R
local notation "j" => algebraMap R C

/-- It suffices for the completed singularity to be a double quotient. In
particular the cover, the two odd coordinates and the isomorphism with the
invariant ring need not algebraize over any neighbourhood of the point. -/
theorem slice_formal_double [IsNoetherianRing R] (chart : DoubleQuotient C)
    (s : ℂ →+* R) (e : R →+* ℂ) (σ : R →+* R)
    (he : ∀ z, e (s z) = z) (hs : ∀ z, σ (s z) = s z)
    {p : ℕ} (hp : p.Prime) (per : ∀ z, σ^[p] z = z) {f : R} (hf : f ≠ 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : R →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      q f ≠ 0 ∧ a.comp q = e ∧ τ.comp q = q.comp σ ∧ a.comp τ = a ∧ ∀ z, τ^[p^2] z = z := by
  obtain ⟨b,hb⟩ := reduction e (fun z ↦ ⟨_,he z⟩)
  have bj : b.comp j = e := RingHom.ext hb
  let k := (j).comp s
  have bk (z : ℂ) : b (k z) = z := (hb _).trans (he z)
  have eq : e.comp σ = e := unique_reduction s e _ he (fun z ↦ by rw [RingHom.comp_apply,hs,he])
  have ker := ker_eq_maximalIdeal b (fun z ↦ ⟨_,bk z⟩)
  obtain ⟨F,hF⟩ := extend ((j).comp σ) (fun y hy ↦ by
    rw [← ker,RingHom.mem_ker,RingHom.comp_apply,hb,← RingHom.comp_apply,eq,← RingHom.mem_ker,
      ker_eq_maximalIdeal e (fun z ↦ ⟨_,he z⟩)]; exact hy)
  have fj : F.comp j = (j).comp σ := RingHom.ext hF
  have fk (z : ℂ) : F (k z) = k z := (hF _).trans (congrArg j (hs z))
  have pow : F ^ p = 1 := by
    have eq' : b.comp (F ^ p) = b := unique_reduction k b _ bk (fun z ↦ by
      rw [RingHom.comp_apply,RingHom.coe_pow,Function.iterate_fixed (fk z),bk])
    refine comparison ?_ (fun _ h ↦ h) (fun z ↦ ?_)
    · intro z hz
      rw [← ker,RingHom.mem_ker,← RingHom.comp_apply,eq',← RingHom.mem_ker,ker]
      exact hz
    have comm : Function.Semiconj (j) σ F := fun y ↦ (hF y).symm
    rw [RingHom.coe_pow,← comm.iterate_right p z,per]; rfl
  have jf : j f ≠ 0 := fun h ↦ hf (faithful (h.trans (map_zero _).symm))
  obtain ⟨A,_,da,va,q,a,τ,noeth,nf,aq,tq,at',per'⟩ :=
    slice_double chart k b F bk fk hp (fun z ↦ by rw [← RingHom.coe_pow,pow]; rfl) jf
  refine ⟨A,_,da,va,q.comp j,a,τ,noeth,nf,?_,?_,at',per'⟩
  · rw [← RingHom.comp_assoc,aq,bj]
  · rw [← RingHom.comp_assoc,tq,RingHom.comp_assoc,fj]; rfl

end Formal

section Geometry
open private stalk_square sp_inj basic_avoid basic_near on_stalk from SixKltPrime
variable {X N I : Scheme.{0}}

/-- The branch can have a double quotient chart either algebraically or just
formally. Only the latter alternative needs Noetherianity for injectivity. -/
def LocalDouble (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  DoubleQuotient R ∨ (IsNoetherianRing R ∧ DoubleQuotient (AdicCompletion (maximalIdeal R) R))

/-- Produce the invariant trait on the possibly singular normalization. -/
theorem invariantTrait_of_double {i : I ⟶ X} [IsOpenImmersion i] (π : X ⟶ Sp ℂ)
    (r : N ⟶ X) (D : End N) (t : N.pt ℂ) (ht : t.hom ≫ r ≫ π = 𝟙 (Sp ℂ))
    (base : D ≫ r = r) (fix : D.pt t = t) {p : ℕ} (hp : p.Prime) (period : D ^ p = 1)
    (chart : LocalDouble (N.Os t.support))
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
  have per := on_stalk D b σ comm period
  have slice : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (q : R →+* A) (a : A →+* ℂ) (τ : A →+* A), IsNoetherianRing A ∧
      q f ≠ 0 ∧ a.comp q = e ∧ τ.comp q = q.comp σ ∧ a.comp τ = a ∧ ∀ z, τ^[p^2] z = z := by
    rcases chart with h | ⟨_,h⟩
    · exact slice_double h s e σ (RingHom.congr_fun es) (RingHom.congr_fun ss) hp per hf
    · exact slice_formal_double h s e σ (RingHom.congr_fun es) (RingHom.congr_fun ss) hp per hf
  obtain ⟨A,_,da,va,q,a,τ,_,nf,aq,tq,at',_⟩ := slice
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

/-- On the actual connected finite étale cover, the original open is met
without imposing an extra condition on the direction chosen at the branch. -/
theorem trait_on_normalization (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (x : π.An s₀) (D : End (e ≫ p).normalization) (t : (e ≫ p).fromNormalization.An x.val)
    (base : D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization)
    (fix : D.pt t.val = t.val) {n : ℕ} (hn : n.Prime) (pow : D ^ n = 1)
    (chart : LocalDouble ((e ≫ p).normalization.Os t.val.support)) :
    InvariantTrait i (e ≫ p).fromNormalization D t.val := by
  have := IsQuasiProjective.isSeparated P.π
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : AlgebraicGeometry.IsIntegral A := (g ≫ π).isIntegral_of_smooth
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  apply invariantTrait_of_double π r D t.val ht base fix hn pow chart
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

/-- A fixed point of a prime-period action on the normalization lifts to a
fixed complex point of the modification. No choice of a fibre component or
of an equivariant map from a regular germ is required. -/
theorem fixed_on_modification (hp : P.Resolves i π p) (hd : DenseRange i)
    [IsProper p] {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (x : π.An s₀) (d : End A) (D : End (e ≫ p).normalization)
    (comm : (e ≫ p).toNormalization ≫ D = d ≫ (e ≫ p).toNormalization)
    (t : (e ≫ p).fromNormalization.An x.val)
    (base : D ≫ (e ≫ p).fromNormalization = (e ≫ p).fromNormalization)
    (fix : D.pt t.val = t.val) {n : ℕ} (hn : n.Prime) (pow : D ^ n = 1)
    (chart : LocalDouble ((e ≫ p).normalization.Os t.val.support)) :
    ∃ a : A.pt ℂ, (e ≫ p).toNormalization.pt a = t.val ∧ d.pt a = a := by
  have sq := (IsPullback.of_hasPullback e P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd (e ≫ p) i) := by rw [← sq.isoPullback_inv_snd]; infer_instance
  exact fixed_of_trait (e ≫ p) d D comm base t.val
    (trait_on_normalization hp hd e x D t base fix hn pow chart)

/-- Strengthening the actual monodromy obstruction: even the completed branch
cannot be a double quotient as above, independently of any chart downstairs. -/
theorem obstruction_of_prime (hp : P.Resolves i π p) (hd : DenseRange i)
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
      ¬ QuotientChart ((e ≫ p).fromNormalization.mapOs t.val.support) ∧
      ¬ LocalDouble ((e ≫ p).normalization.Os t.val.support) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,hf,D,t,he,con,pow,base,fix,ram,sing,no,nq⟩ :=
    nonquotient_normalization_of_prime hp hd h x a n hn div
  exact ⟨A,e,hf,D,t,he,con,pow,base,fix,ram,sing,no,nq,fun chart ↦
    no (trait_on_normalization hp hd e x D t base fix hn pow chart)⟩

end Resolution

section Deck
open CategoryTheory.Limits
variable {A Y : Scheme.{0}}

/-- One fixed geometric point makes a deck endomorphism the identity. We use the
open and closed diagonal, not pointwise equality of underlying topological maps. -/
theorem deck_eq_one_of_fixed (e : A ⟶ Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (a : A.pt ℂ) (fix : d.pt a = a) : d = 1 := by
  let l := pullback.lift d (𝟙 A) (de.trans (Category.id_comp e).symm)
  let δ := pullback.diagonal e
  have eq : a.hom ≫ l = a.hom ≫ δ := by
    apply pullback.hom_ext
    · simp only [l,δ,Category.assoc,pullback.lift_fst,pullback.diagonal_fst,Category.comp_id]
      exact congrArg Scheme.pt.hom fix
    · simp only [l,δ,Category.assoc,pullback.lift_snd,pullback.diagonal_snd]
  have cl : IsClopen (l ⁻¹' range δ) := ⟨δ.isClosedMap.isClosed_range.preimage l.continuous,
    (IsOpenImmersion.isOpen_range δ).preimage l.continuous⟩
  have eq' : l a.support = δ a.support := by
    rw [← Scheme.pt.support_pt,← Scheme.pt.support_pt]
    exact congrArg Scheme.pt.support (Scheme.pt.ext eq)
  have all := cl.eq_univ ⟨a.support,a.support,eq'.symm⟩
  have sub : range l ⊆ range δ := by
    rintro _ ⟨x,rfl⟩
    exact (show x ∈ l ⁻¹' range δ by rw [all]; exact mem_univ _)
  have fac := IsOpenImmersion.lift_fac δ l sub
  have fst := congrArg (fun m ↦ m ≫ pullback.fst e e) fac
  have snd := congrArg (fun m ↦ m ≫ pullback.snd e e) fac
  simp only [l,δ,Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,
    pullback.lift_fst,pullback.lift_snd] at fst snd
  exact fst.symm.trans snd

private theorem over_pow (e : A ⟶ Y) {d : End A} (de : d ≫ e = e) (k : ℕ) :
    (d ^ k) ≫ e = e := by
  induction k with
  | zero => rw [pow_zero,End.one_def,Category.id_comp]
  | succ k ih => rw [pow_succ,End.mul_def,Category.assoc,ih,de]

/-- No order or invertibility is requested of the endomorphism: repeated
points in a finite geometric fibre suffice, by rigidity at the repeated point. -/
theorem deck_order_pos (e : A ⟶ Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (a : A.pt ℂ) : 0 < orderOf d := by
  let v : ℕ → {z : A.pt ℂ // e.pt z = e.pt a} := fun k ↦ ⟨(d ^ k).pt a,by
    rw [← Scheme.pt.pt_comp,over_pow e de]⟩
  have := e.finite_pointsFiber (e.pt a)
  obtain ⟨j,k,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite v
  have pos (r s : ℕ) (lt : r < s) (h : v r = v s) : 0 < orderOf d := by
    have per : d ^ (s-r) = 1 := by
      apply deck_eq_one_of_fixed e _ (over_pow e de _) (v r).val
      change (d ^ (s-r)).pt ((d ^ r).pt a) = _
      rw [← Scheme.pt.pt_comp,← End.mul_def,← pow_add,Nat.sub_add_cancel lt.le]
      exact congrArg Subtype.val h.symm
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_iff_pow_eq_one.mpr per) (Nat.sub_pos_of_lt lt)
  exact (lt_or_gt_of_ne ne).elim (fun h ↦ pos j k h eq) (fun h ↦ pos k j h eq.symm)

end Deck

section Stabilizer
open Topology CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Analytic
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- The entire deck stabilizer of a local double quotient branch is trivial.
Only the endomorphism above the resolution is given, not a descended action,
its order, or a lift of the action to the regular local double cover. -/
theorem deck_eq_one_of_same_branch (hp : P.Resolves i π p) (hd : DenseRange i)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (x : π.An s₀) (z : (e ≫ p).An x.val) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let u := (e ≫ p).toNormalization
    LocalDouble ((e ≫ p).normalization.Os (u z.val.support)) →
      u.pt (d.pt z.val) = u.pt z.val → d = 1 := by
  have := hp.projective
  have := IsProjective.isProper p
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  intro _ chart same
  by_contra ne
  have pos := deck_order_pos e d de z.val
  obtain ⟨n,hn,dvd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp ne)
  let k := orderOf d / n
  have kp : 0 < k := Nat.div_pos (Nat.le_of_dvd pos dvd) hn.pos
  have small : k < orderOf d := Nat.div_lt_self pos hn.one_lt
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de])
    (orderOf d) (pow_orderOf_eq_one d)
  let t : r.An x.val := ⟨u.pt z.val,by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact z.property⟩
  have fix : D.pt t.val = t.val := by
    change D.pt (u.pt z.val) = _
    rw [← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]; exact same
  have action (m : ℕ) : u ≫ D ^ m = (d ^ m) ≫ u ∧ (D ^ m).pt t.val = t.val := by
    induction m with
    | zero => simp only [pow_zero,End.one_def,Category.comp_id,Category.id_comp,true_and]
              exact Scheme.pt.ext (Category.comp_id _)
    | succ m ih =>
      rw [pow_succ,pow_succ,End.mul_def,End.mul_def]
      constructor
      · rw [← Category.assoc,comm,Category.assoc,ih.1,Category.assoc]
      · rw [Scheme.pt.pt_comp,fix,ih.2]
  have cycle : (D ^ k) ^ n = 1 := by rw [← pow_mul,Nat.div_mul_cancel dvd,pow]
  have localChart : LocalDouble (g.normalization.Os t.val.support) := by
    change LocalDouble (g.normalization.Os (u.pt z.val).support)
    rw [Scheme.pt.support_pt]; exact chart
  obtain ⟨a,_,ha⟩ := fixed_on_modification hp hd e x (d ^ k) (D ^ k) (action k).1 t
    (over_pow r base k) (action k).2 hn cycle localChart
  have eq := deck_eq_one_of_fixed e _ (over_pow e de k) a ha
  exact small.not_ge (Nat.le_of_dvd kp (orderOf_dvd_iff_pow_eq_one.mpr eq))

/-- Even a single connected component of a fibre cannot be stabilized by a
nonidentity deck endomorphism at such a branch. No paths are needed. -/
theorem deck_eq_one_of_component (hp : P.Resolves i π p) (hd : DenseRange i)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (x : π.An s₀) (z w : (e ≫ p).An x.val)
    (dz : d.pt z.val = w.val) (hw : w ∈ connectedComponent z) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    LocalDouble ((e ≫ p).normalization.Os ((e ≫ p).toNormalization z.val.support)) → d = 1 := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  let g := e ≫ p
  let r := g.fromNormalization
  let u := g.toNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  intro chart
  apply deck_eq_one_of_same_branch hp hd e d de x z chart
  rw [dz]
  have fibre (y : g.An x.val) : r.pt (u.pt y.val) = x.val := by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact y.property
  have rat (y : g.An x.val) : (r ≫ π).pt (u.pt y.val) = s₀ := by
    rw [Scheme.pt.pt_comp,fibre,x.property]
  apply Scheme.pt.rational_ext (r ≫ π) (rat w) (rat z)
  let s : g.An x.val → ↥(r ⁻¹' {x.val.support}) := fun y ↦ ⟨(u.pt y.val).support,by
    change r (u.pt y.val).support = x.val.support
    rw [← Scheme.pt.support_pt,fibre]⟩
  have cs : Continuous s := (Scheme.pt.continuous_support.comp
    (u.continuous_pt.comp continuous_subtype_val)).subtype_mk _
  have := (r.isDiscrete_preimage_singleton x.val.support).to_subtype
  have eq : s w = s z := isPreconnected_connectedComponent.constant cs.continuousOn hw
    mem_connectedComponent
  exact congrArg Subtype.val eq

end Stabilizer

#print axioms regular_completion
#print axioms sqrt_unit
#print axioms norm_coprime
#print axioms reconstruct
#print axioms adjust
#print axioms odd_parameter
#print axioms reflection
#print axioms regular_or_pair
#print axioms lift_double
#print axioms slice_double
#print axioms plane_double
#print axioms plane_slice
#print axioms slice_formal_double
#print axioms invariantTrait_of_double
#print axioms trait_on_normalization
#print axioms fixed_on_modification
#print axioms obstruction_of_prime
#print axioms deck_eq_one_of_fixed
#print axioms deck_order_pos
#print axioms deck_eq_one_of_same_branch
#print axioms deck_eq_one_of_component

end Positive.TheoremSix.KltLocalFixed
