import GroupoidInvariant

/-! # Geometric fibers of the affine groupoid quotient

Use a polynomial parameter to separate every possible target of a fixed source
at once. The constant coefficient `1` removes the contribution of the zero
endomorphism used to pad a finite projective module. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence Positive.PathGeneration
open Polynomial
namespace Positive.Active.GroupoidInvariant
universe u
set_option maxHeartbeats 1600000

section Iterated
variable {B A C P R Q : Type u} [CommRing B] [CommRing A] [CommRing C] [CommRing P]
    [CommRing R] [CommRing Q] [Algebra C P] [Algebra R Q]

/-- Successive base changes again have the universal property of a fiber. -/
lemma IsFiber.trans {s : B →+* A} {r : B →+* C} {u : A →+* P} {l : C →+* R} {v : P →+* Q}
    (hu : IsFiber s r u) (hv : IsFiber (algebraMap C P) l v) :
    IsFiber s (l.comp r) (v.comp u) where
  square := by rw [RingHom.comp_assoc, hu.square, ← RingHom.comp_assoc, hv.square, RingHom.comp_assoc]
  desc := by
    intro T _ _ w hw
    let : Algebra C T := ((algebraMap R T).comp l).toAlgebra
    obtain ⟨g, hg, hg'⟩ := hu.desc w (show w.comp s = (algebraMap C T).comp r from hw)
    have eg : g.toRingHom.comp (algebraMap C P) = (algebraMap R T).comp l := RingHom.ext g.commutes
    obtain ⟨f, hf, hf'⟩ := hv.desc _ eg
    refine ⟨f, ?_, ?_⟩
    · change f.toRingHom.comp (v.comp u) = w
      rw [← RingHom.comp_assoc, hf, hg]
    · intro F hF
      apply hf'
      have e : (F.toRingHom.comp v).comp (algebraMap C P) = algebraMap C T := by
        have eF : F.toRingHom.comp (algebraMap R Q) = algebraMap R T := RingHom.ext F.commutes
        rw [RingHom.comp_assoc, hv.square, ← RingHom.comp_assoc, eF]
        rfl
      let G : P →ₐ[C] T := { (F.toRingHom.comp v) with
        commutes' := fun c => DFunLike.congr_fun e c }
      exact congrArg AlgHom.toRingHom (hg' G hF)
end Iterated

section Roots
variable {K P : Type u} [Field K] [IsAlgClosed K] [CommRing P] [Algebra K P] {n : ℕ}

omit [IsAlgClosed K] in
lemma finite_of_split {q : (Fin n → K) →ₗ[K] P} {j : P →ₗ[K] (Fin n → K)}
    (hq : q ∘ₗ j = LinearMap.id) : Module.Finite K P :=
  Module.Finite.of_surjective q (fun a => ⟨j a, DFunLike.congr_fun hq a⟩)

/-- Removing the possible spurious zero eigenvalue introduced by the complementary
summand, every remaining root is attained at an actual geometric point. -/
theorem point_of_nonzero_root {q : (Fin n → K) →ₗ[K] P} {j : P →ₗ[K] (Fin n → K)}
    (hq : q ∘ₗ j = LinearMap.id) (a : P) {z : K} (hz : z ≠ 0)
    (hr : (padded q j a).charpoly.eval z = 0) : ∃ e : P →ₐ[K] K, e a = z := by
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly (padded q j a) z).mpr hr
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  have ev : j (a * q v) = z • v := hv.apply_eq_smul
  have hn : q v ≠ 0 := by
    intro h
    rw [h, mul_zero, map_zero] at ev
    exact hv.2 ((smul_eq_zero.mp ev.symm).resolve_left hz)
  have hnu : ¬IsUnit (a - algebraMap K P z) := by
    intro h
    apply hn
    apply h.mul_right_eq_zero.mp
    rw [sub_mul, ← Algebra.smul_def, sub_eq_zero]
    have hj (x : P) : q (j x) = x := DFunLike.congr_fun hq x
    simpa only [hj, map_smul] using congrArg q ev
  let I := Ideal.span {a - algebraMap K P z}
  have hI : I ≠ ⊤ := mt Ideal.span_singleton_eq_top.mp hnu
  have : Nontrivial (P ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : Module.Finite K P := finite_of_split hq
  have : Module.Finite K (P ⧸ I) := Module.Finite.quotient K I
  have hi : (algebraMap K (P ⧸ I)).IsIntegral := (inferInstance : Algebra.IsIntegral K (P ⧸ I)).1
  obtain ⟨e, he⟩ := lift_algClosed_of_integral hi (RingHom.id K) (by
    intro x hx
    exact RingHom.mem_ker.mpr ((algebraMap K (P ⧸ I)).injective
      ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)))
  let f : (P ⧸ I) →ₐ[K] K := { e with commutes' := fun c => DFunLike.congr_fun he c }
  let g := f.comp (Ideal.Quotient.mkₐ K I)
  have eg : g (a - algebraMap K P z) = 0 := by
    change f (Ideal.Quotient.mk I _) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
  rw [map_sub, g.commutes, sub_eq_zero] at eg
  exact ⟨g, eg⟩
end Roots

namespace Chart
section Parameter
variable {S : Scheme.{u}} {D : Atlas S} {B A P : Type u} [CommRing B] [CommRing A]
    [CommRing P] [Algebra B[X] P] (d : Chart D B A) {n : ℕ} {u : A →+* P}
    {p : (Fin n → B[X]) →ₗ[B[X]] P} {i : P →ₗ[B[X]] (Fin n → B[X])}

/-- A polynomial family of target functions, using a single extra variable. -/
def family (u : A →+* P) (p : (Fin n → B[X]) →ₗ[B[X]] P) (i : P →ₗ[B[X]] (Fin n → B[X]))
    (w : B[X]) : B[X][X] :=
  (padded p i (w.eval₂ (u.comp d.t) (algebraMap B[X] P X))).charpoly

lemma specialize {R : Type u} [CommRing R] (hu : IsFiber d.s Polynomial.C u)
    (hp : p ∘ₗ i = LinearMap.id) (l : B[X] →+* R) :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : Algebra R Q) (v : A →+* Q),
      IsFiber d.s (l.comp Polynomial.C) v ∧
      ∃ (q : (Fin n → R) →ₗ[R] Q) (j : Q →ₗ[R] (Fin n → R)), q ∘ₗ j = LinearMap.id ∧
        ∀ w : B[X], (d.family u p i w).map l =
          (padded q j (w.eval₂ (v.comp d.t) (algebraMap R Q (l X)))).charpoly := by
  obtain ⟨Q, _, _, v, hv, q, j, hq, e⟩ := padded_baseChange l hp
  refine ⟨Q, inferInstance, inferInstance, v.comp u, hu.trans hv, q, j, hq, ?_⟩
  intro w
  have he : v (algebraMap B[X] P X) = algebraMap R Q (l X) := DFunLike.congr_fun hv.square X
  rw [family, e, hom_eval₂, he, RingHom.comp_assoc]

variable [GroupoidLaws D]

lemma family_invariant (hu : IsFiber d.s Polynomial.C u) (hp : p ∘ₗ i = LinearMap.id)
    (w : B[X]) : (d.family u p i w).map (mapRingHom d.s) =
      (d.family u p i w).map (mapRingHom d.t) := by
  obtain ⟨Q, _, _, v, hv, q, j, hq, eq⟩ := d.specialize hu hp (mapRingHom d.s)
  obtain ⟨R, _, _, a, ha, r, k, hr, er⟩ := d.specialize hu hp (mapRingHom d.t)
  rw [mapRingHom_comp_C] at hv ha
  obtain ⟨e, he⟩ := d.translation Polynomial.C hv ha
  have et : e.toAlgHom.toRingHom.comp (v.comp d.t) = a.comp d.t := RingHom.ext he
  have ex : e.toAlgHom.toRingHom (algebraMap A[X] Q ((mapRingHom d.s) X)) =
      algebraMap A[X] R ((mapRingHom d.t) X) := by
    change e (algebraMap A[X] Q (X.map d.s)) = algebraMap A[X] R (X.map d.t)
    rw [e.commutes, map_X, map_X]
  rw [eq, er, padded_congr hq hr e]
  have em : ∀ x, e x = e.toAlgHom.toRingHom x := fun _ => rfl
  rw [em, hom_eval₂, et, ex]

lemma family_agree {K : Type u} [Field K] (hu : IsFiber d.s Polynomial.C u)
    (hp : p ∘ₗ i = LinearMap.id) {x y : B →+* K} (h : ∀ b ∈ d.invariants, x b = y b)
    (w : B[X]) (c : K) : (d.family u p i w).map (eval₂RingHom x c) =
      (d.family u p i w).map (eval₂RingHom y c) := by
  apply Polynomial.ext
  intro m
  have H := congrArg (fun q : A[X][X] => q.coeff m) (d.family_invariant hu hp w)
  simp only [coeff_map] at H
  let f := (d.family u p i w).coeff m
  change f.map d.s = f.map d.t at H
  have hf : f.map x = f.map y := by
    apply Polynomial.ext
    intro n
    rw [coeff_map, coeff_map]
    apply h
    rw [mem_invariants, ← coeff_map, ← coeff_map, H]
  rw [coeff_map, coeff_map]
  change f.eval₂ x c = f.eval₂ y c
  rw [← Polynomial.eval_map, ← Polynomial.eval_map, hf]

variable {K : Type u} [Field K]

omit [GroupoidLaws D] in
lemma family_root (hu : IsFiber d.s Polynomial.C u) (hp : p ∘ₗ i = LinearMap.id)
    (y : B →+* K) (w : B[X]) (c : K) :
    ((d.family u p i w).map (eval₂RingHom y c)).eval (w.eval₂ y c) = 0 := by
  obtain ⟨Q, _, _, v, hv, q, j, hq, eq⟩ := d.specialize hu hp (eval₂RingHom y c)
  rw [eval₂RingHom_comp_C] at hv
  obtain ⟨e, he, -⟩ := hv.desc (T := K) (y.comp d.unit) (by
    rw [RingHom.comp_assoc, d.unit_s, RingHom.comp_id, Algebra.algebraMap_self, RingHom.id_comp])
  have h1 : e.toRingHom.comp (algebraMap K Q) = RingHom.id K := RingHom.ext e.commutes
  have h2 : e.toRingHom.comp (v.comp d.t) = y := by
    rw [← RingHom.comp_assoc, he, RingHom.comp_assoc, d.unit_t, RingHom.comp_id]
  let a := w.eval₂ (v.comp d.t) (algebraMap K Q ((eval₂RingHom y c) X))
  have h3 : e.toRingHom a = w.eval₂ y c := by
    unfold a
    rw [hom_eval₂, h2]
    change w.eval₂ y (e (algebraMap K Q (X.eval₂ y c))) = _
    rw [e.commutes, eval₂_X]
    rfl
  have h := congrArg e.toRingHom (padded_root hq a)
  rw [aeval_def, hom_eval₂, h1, eval₂_id, h3, map_zero] at h
  rw [eq]
  exact h

/-- For each test polynomial and each specialization with nonzero value there is a
matching arrow. The subsequent finite witness argument makes it independent of the test. -/
lemma match_test [IsAlgClosed K] (hu : IsFiber d.s Polynomial.C u) (hp : p ∘ₗ i = LinearMap.id)
    {x y : B →+* K} (h : ∀ b ∈ d.invariants, x b = y b)
    (w : B[X]) (c : K) (hc : w.eval₂ y c ≠ 0) :
    ∃ a : A →+* K, a.comp d.s = x ∧ w.eval₂ (a.comp d.t) c = w.eval₂ y c := by
  have hr := d.family_root hu hp y w c
  rw [← d.family_agree hu hp h] at hr
  obtain ⟨Q, _, _, v, hv, q, j, hq, eq⟩ := d.specialize hu hp (eval₂RingHom x c)
  rw [eval₂RingHom_comp_C] at hv
  rw [eq] at hr
  obtain ⟨e, he⟩ := point_of_nonzero_root hq _ hc hr
  refine ⟨e.toRingHom.comp v, ?_, ?_⟩
  · have h1 : e.toRingHom.comp (algebraMap K Q) = RingHom.id K := RingHom.ext e.commutes
    rw [RingHom.comp_assoc, hv.square, ← RingHom.comp_assoc, h1, RingHom.id_comp]
  · change e.toRingHom (w.eval₂ (v.comp d.t) (algebraMap K Q (X.eval₂ x c))) = _ at he
    rw [hom_eval₂, ← RingHom.comp_assoc, eval₂_X] at he
    have h2 : e.toRingHom (algebraMap K Q c) = c := e.commutes c
    rwa [h2] at he
end Parameter
end Chart

/-- A polynomial with constant coefficient `1` and one coefficient per candidate
makes a pointwise choice uniform. A finite union of proper zero sets cannot cover `K`. -/
theorem finite_witness {I : Type*} [Finite I] {B K : Type u} [CommRing B] [Field K] [Infinite K]
    (f : I → B →+* K) (y : B →+* K) (h : ∀ (w : B[X]) (c : K), w.eval₂ y c ≠ 0 →
        ∃ a : I, w.eval₂ (f a) c = w.eval₂ y c) : ∃ a : I, f a = y := by
  classical
  let := Fintype.ofFinite I
  by_contra! hn
  have hh (a : I) : ∃ b, f a b ≠ y b := by
    by_contra! e
    exact hn a (RingHom.ext e)
  choose b hb using hh
  let k : I → ℕ := fun a => (Fintype.equivFin I a).val
  have hi : Function.Injective k := Fin.val_injective.comp (Fintype.equivFin I).injective
  let w : B[X] := 1 + X * ∑ a : I, monomial (k a) (b a)
  have hw (a : I) : w.coeff (k a + 1) = b a := by
    simp [w, coeff_one, coeff_X_mul, finsetSum_coeff, coeff_monomial, hi.eq_iff]
  have hw0 : w.map y ≠ 0 := by
    intro e
    have h0 := congrArg (fun p : K[X] => p.coeff 0) e
    simp [w, coeff_map] at h0
  have he : w.map y * (∏ a : I, (w.map (f a) - w.map y)) = 0 := by
    apply Polynomial.funext
    intro c
    rw [eval_mul, eval_prod, eval_zero, Polynomial.eval_map]
    by_cases hc : w.eval₂ y c = 0
    · rw [hc, zero_mul]
    obtain ⟨a, ha⟩ := h w c hc
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ a)
    rw [eval_sub, Polynomial.eval_map, Polynomial.eval_map, ha, sub_self]
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hw0)
  apply hb a
  have e := congrArg (fun p : K[X] => p.coeff (k a + 1)) (sub_eq_zero.mp ha)
  simpa only [coeff_map, hw] using e

namespace Chart
variable {S : Scheme.{u}} {D : Atlas S} {B A : Type u} [CommRing B] [CommRing A]
    (d : Chart D B A) [GroupoidLaws D] {K : Type u} [Field K] [IsAlgClosed K]

/-- The argument uses a finite projective source algebra. No group of sections is needed. -/
theorem match_hom_of_split [Algebra B A] (hs : algebraMap B A = d.s) {n : ℕ}
    {p : (Fin n → B) →ₗ[B] A} {i : A →ₗ[B] (Fin n → B)} (hp : p ∘ₗ i = LinearMap.id)
    (x y : B →+* K) (h : ∀ b ∈ d.invariants, x b = y b) :
    ∃ a : A →+* K, a.comp d.s = x ∧ a.comp d.t = y := by
  obtain ⟨P, _, _, u, hu, q, j, hq, -⟩ := padded_baseChange x hp
  obtain ⟨Q, _, _, v, hv, r, k, hr, -⟩ := padded_baseChange Polynomial.C hp
  rw [hs] at hu hv
  have : Module.Finite K P := finite_of_split hq
  let f : (P →ₐ[K] K) → B →+* K := fun a => (a.toRingHom.comp u).comp d.t
  have H (w : B[X]) (c : K) (hc : w.eval₂ y c ≠ 0) :
      ∃ a : P →ₐ[K] K, w.eval₂ (f a) c = w.eval₂ y c := by
    obtain ⟨a, ha, he⟩ := d.match_test hv hr h w c hc
    obtain ⟨e, e1, -⟩ := hu.desc (T := K) a (by rw [ha, Algebra.algebraMap_self, RingHom.id_comp])
    exact ⟨e, by unfold f; rw [e1, he]⟩
  obtain ⟨a, ha⟩ := finite_witness f y H
  have h1 : a.toRingHom.comp (algebraMap K P) = RingHom.id K := RingHom.ext a.commutes
  exact ⟨a.toRingHom.comp u, by rw [RingHom.comp_assoc, hu.square, ← RingHom.comp_assoc,
    h1, RingHom.id_comp], ha⟩

variable [IsFinite D.s]

/-- Two geometric points agree on every invariant exactly when an arrow connects them. -/
theorem match_hom (x y : B →+* K) (h : ∀ b ∈ d.invariants, x b = y b) :
    ∃ a : A →+* K, a.comp d.s = x ∧ a.comp d.t = y := by
  let : Algebra B A := d.s.toAlgebra
  have : Module.Finite B A := RingHom.finite_algebraMap.mp d.source_finite
  have : Algebra.Etale B A := RingHom.etale_algebraMap.mp d.source_etale
  have := Module.FinitePresentation.of_finite_of_finitePresentation B A
  have := Algebra.Smooth.flat B A
  have : Module.Projective B A := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' B A
  obtain ⟨i, hi⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  exact d.match_hom_of_split rfl hi x y h

/-- Invariants detect the geometric-point relation of the original groupoid. -/
theorem fiber_iff_arrow (x y : Sp K ⟶ D.U) :
    x ≫ d.quotientMap = y ≫ d.quotientMap ↔
      ∃ r : Sp K ⟶ D.R, r ≫ D.s = x ∧ r ≫ D.t = y := by
  constructor
  · intro h
    let f := Sp.pre (x ≫ d.obj.inv)
    let g := Sp.pre (y ≫ d.obj.inv)
    have e : f.comp (algebraMap d.invariants B) = g.comp (algebraMap d.invariants B) := by
      apply map_inj
      rw [Sp.map_comp, Sp.map_comp, Sp.map_pre, Sp.map_pre, Category.assoc, Category.assoc]
      exact h
    obtain ⟨a, ha, hb⟩ := d.match_hom f g (fun b h => DFunLike.congr_fun e ⟨b, h⟩)
    exact ⟨d.arrow a, by rw [arrow_s, ha, Sp.map_pre, Category.assoc, Iso.inv_hom_id, Category.comp_id],
      by rw [arrow_t, hb, Sp.map_pre, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  · rintro ⟨r, rfl, rfl⟩
    rw [Category.assoc, Category.assoc, d.quotient_eq]
end Chart

section Interface
variable {S Z : Scheme.{u}} (D : Atlas S) [GroupoidLaws D] [IsFinite D.s] [IsAffine D.U]

/-- Direct interface for a chosen affine atlas, with no coordinates to provide. -/
theorem geometric_orbits (K : Type u) [Field K] [IsAlgClosed K] (x y : Sp K ⟶ D.U)
    (h : x ≫ (canonical D).quotientMap = y ≫ (canonical D).quotientMap) :
    ∃ r : Sp K ⟶ D.R, r ≫ D.s = x ∧ r ≫ D.t = y :=
  ((canonical D).fiber_iff_arrow x y).mp h

/-- Transfer to any chosen target from which the invariant quotient can be recovered. -/
theorem orbits_of_factor (ξ : D.U ⟶ Z) (g : Z ⟶ Sp (canonical D).invariants)
    (hg : ξ ≫ g = (canonical D).quotientMap) (K : Type u) [Field K] [IsAlgClosed K]
    (x y : Sp K ⟶ D.U) (h : x ≫ ξ = y ≫ ξ) :
    ∃ r : Sp K ⟶ D.R, r ≫ D.s = x ∧ r ≫ D.t = y := by
  apply geometric_orbits D K
  rw [← hg, ← Category.assoc, h, Category.assoc]

/-- The same map equalizes arrows and separates all geometric orbits, in any characteristic. -/
theorem exists_orbit_map : ∃ (Z : Scheme.{u}) (ξ : D.U ⟶ Z),
    D.s ≫ ξ = D.t ≫ ξ ∧ ∀ (K : Type u) [Field K] [IsAlgClosed K] (x y : Sp K ⟶ D.U),
      x ≫ ξ = y ≫ ξ → ∃ r : Sp K ⟶ D.R, r ≫ D.s = x ∧ r ≫ D.t = y :=
  ⟨Sp (canonical D).invariants, (canonical D).quotientMap, (canonical D).quotient_eq,
    geometric_orbits D⟩
end Interface

/-- Complex-point specialization of the same quotient for the period-map application. -/
theorem complex_orbits {S : Scheme.{0}} (D : Atlas S) [GroupoidLaws D] [IsFinite D.s]
    [IsAffine D.U] (x y : Sp ℂ ⟶ D.U)
    (h : x ≫ (canonical D).quotientMap = y ≫ (canonical D).quotientMap) :
    ∃ r : Sp ℂ ⟶ D.R, r ≫ D.s = x ∧ r ≫ D.t = y :=
  geometric_orbits D ℂ x y h

#print axioms point_of_nonzero_root
#print axioms Chart.family_invariant
#print axioms Chart.match_test
#print axioms finite_witness
#print axioms Chart.match_hom
#print axioms Chart.fiber_iff_arrow
#print axioms geometric_orbits
#print axioms orbits_of_factor
#print axioms exists_orbit_map
#print axioms complex_orbits
end Positive.Active.GroupoidInvariant
end
