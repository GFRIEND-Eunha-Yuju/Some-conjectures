import Mathlib
import Q478.CoverTransport

/-!
# Boundary inertia in the regular finite cover of §4.3

Use the same ordered products as `boundaryWord` and `Positive.monodromyWord`.
The closed lift condition is stated on actual homotopy classes in a covering space.
For `MonomialData` only the single-sheet actions of the individual meridians and
the pointwise formula on a transverse loop are supplied. The resulting fixed
points and the ramification bound use the same quotient for the entire family.
-/

namespace Q478.Cover.BoundaryInertia

universe u

variable {G Q : Type*} [Group G] [Group Q] {n : ℕ}

/-- Ordered monodromy with unrestricted natural exponents. -/
def word (T : Fin n → G) (a : Fin n → ℕ) : G :=
  (List.ofFn fun i ↦ T i ^ a i).prod

theorem word_fin (T : Fin n → G) {m : ℕ} (a : Fin n → Fin m) :
    word T (fun i ↦ (a i).val) = boundaryWord T a := rfl

private theorem word_succ (T : Fin (n + 1) → G) (a : Fin (n + 1) → ℕ) :
    word T a = T 0 ^ a 0 * word (fun i : Fin n ↦ T i.succ) (fun i ↦ a i.succ) := by
  simp only [word, List.ofFn_succ, List.prod_cons]

theorem map_word (f : G →* Q) (T : Fin n → G) (a : Fin n → ℕ) :
    f (word T a) = word (fun i ↦ f (T i)) a := by
  simp [word, map_list_prod, List.map_ofFn, Function.comp_def]

/-- Commutativity is used only to absorb the return exponent into local multiplicities. -/
theorem word_pow (T : Fin n → G) (a : Fin n → ℕ) (e : ℕ)
    (hc : ∀ i j, Commute (T i) (T j)) :
    word T a ^ e = word T (fun i ↦ a i * e) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have h : Commute (T 0 ^ a 0) (word (fun i : Fin n ↦ T i.succ) (fun i ↦ a i.succ)) := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact (hc 0 i.succ).pow_pow _ _
    rw [word_succ, word_succ T (fun i ↦ a i * e), h.mul_pow, ← pow_mul,
      ih _ _ (fun i j ↦ hc i.succ j.succ)]

/-- The return test in the regular fibre is independent of the path and the sheet. -/
theorem fixed_pow_iff (f : G →* Q) (w g : G) (e : ℕ) (x : Q) :
    f (g * w ^ e * g⁻¹) * x = x ↔ orderOf (f w) ∣ e := by
  rw [mul_eq_right, map_mul, map_mul, map_inv, conj_eq_one_iff, map_pow,
    orderOf_dvd_iff_pow_eq_one]

section Lifting

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X} {x : X}

/-- Membership in the image of the fundamental group upstairs, with the basepoint
transport written out. This uses no choice of algebraic monodromy representation. -/
def ClosedLift (cov : IsCoveringMap p) (γ : FundamentalGroup X x) (z : p ⁻¹' {x}) : Prop :=
  ∃ δ : Path.Homotopic.Quotient z.val z.val,
    δ.map ⟨p, cov.continuous⟩ = γ.toPath.cast z.property z.property

theorem closedLift_iff (cov : IsCoveringMap p) (γ : FundamentalGroup X x) (z : p ⁻¹' {x}) :
    ClosedLift cov γ z ↔ cov.monodromyPerm x γ z = z := by
  change _ ↔ cov.monodromy γ.toPath z = z
  constructor
  · rintro ⟨δ, hδ⟩
    exact cov.monodromy_eq_of_map_eq δ hδ
  · intro hz
    have lift (y : p ⁻¹' {x}) (hy : cov.monodromy γ.toPath z = y) :
        ∃ δ : Path.Homotopic.Quotient z.val y.val,
          δ.map ⟨p, cov.continuous⟩ = γ.toPath.cast z.property y.property := by
      subst y
      exact ⟨_, cov.map_liftPathQuotient γ.toPath z⟩
    exact lift z hz

private theorem frame_pow {Y : Type*} (F : Y → Q) (σ : Equiv.Perm Y) (w : Q)
    (h : ∀ z, F (σ z) = w * F z) (e : ℕ) (z : Y) : F ((σ ^ e) z) = w ^ e * F z := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih, pow_succ' w, mul_assoc]

private theorem frame_word {P Y : Type*} [Group P] (F : Y → Q) (μ : P →* Equiv.Perm Y)
    (f : G →* Q) (L : Fin n → P) (T : Fin n → G)
    (h : ∀ i z, F (μ (L i) z) = f (T i) * F z) (a : Fin n → ℕ) (z : Y) :
    F (μ (word L a) z) = f (word T a) * F z := by
  induction n generalizing z with
  | zero => simp [word]
  | succ n ih =>
    rw [word_succ, word_succ T, map_mul, map_mul, Equiv.Perm.mul_apply, map_pow, map_pow,
      frame_pow _ _ _ (h 0), ih _ _ (fun i ↦ h i.succ), mul_assoc]

/-- Only generator-wise equivariance is required. The ordered product and its powers
need no commutation hypothesis. The labelling can take values in a single orbit. -/
theorem monodromy_word_pow (cov : IsCoveringMap p) (F : (p ⁻¹' {x}) → Q)
    (f : G →* Q) (g : G) (L : Fin n → FundamentalGroup X x) (T : Fin n → G)
    (h : ∀ i z, F (cov.monodromyPerm x (L i) z) = f (g * T i * g⁻¹) * F z)
    (a : Fin n → ℕ) (e : ℕ) (z : p ⁻¹' {x}) :
    F (cov.monodromyPerm x (word L a ^ e) z) = f (g * word T a ^ e * g⁻¹) * F z := by
  let φ := f.comp (MulAut.conj g).toMonoidHom
  change _ = φ (word T a ^ e) * F z
  rw [map_pow, map_pow]
  exact frame_pow _ _ _ (frame_word F (cov.monodromyPerm x) φ L T h a) e z

/-- One closed lift gives the fixed-point equations on *all* sheets, even when
we only have an equivariant map from the original fibre to the regular fibre. -/
theorem ClosedLift.fixed_all {cov : IsCoveringMap p} {L : Fin n → FundamentalGroup X x}
    {a : Fin n → ℕ} {e : ℕ} {z : p ⁻¹' {x}} (hl : ClosedLift cov (word L a ^ e) z)
    (F : (p ⁻¹' {x}) → Q) (f : G →* Q) (g : G) (T : Fin n → G)
    (h : ∀ i y, F (cov.monodromyPerm x (L i) y) = f (g * T i * g⁻¹) * F y) :
    ∀ s : G, ∀ y : Q, f (s * word T a ^ e * s⁻¹) * y = y := by
  have he := monodromy_word_pow cov F f g L T h a e z
  rw [(closedLift_iff cov _ z).mp hl] at he
  exact fun s y ↦ (fixed_pow_iff f _ s e y).mpr ((fixed_pow_iff f _ g e (F z)).mp he.symm)

/-- With injective labels the quotient order is exactly the first return time. -/
theorem closedLift_word_pow_iff (cov : IsCoveringMap p) (F : (p ⁻¹' {x}) → Q)
    (hinj : Function.Injective F) (f : G →* Q) (g : G)
    (L : Fin n → FundamentalGroup X x) (T : Fin n → G)
    (h : ∀ i z, F (cov.monodromyPerm x (L i) z) = f (g * T i * g⁻¹) * F z)
    (a : Fin n → ℕ) (e : ℕ) (z : p ⁻¹' {x}) :
    ClosedLift cov (word L a ^ e) z ↔ orderOf (f (word T a)) ∣ e := by
  rw [closedLift_iff, ← hinj.eq_iff, monodromy_word_pow cov F f g L T h, fixed_pow_iff]

variable {H : Type*} [Group H] [MulAction H E]

/-- A choice of one sheet gives coordinates on the quotient fibre. Deck translations
act on the left, so the monodromy group in these coordinates is the opposite group. -/
noncomputable def quotientFrame (hp : IsQuotientCoveringMap p H) (z₀ : p ⁻¹' {x})
    (φ : Hᵐᵒᵖ →* Q) (z : p ⁻¹' {x}) : Q :=
  φ (MulOpposite.op (hp.fiberEquivGroup z₀ z))

/-- On a quotient cover one endpoint calculation determines the entire action. -/
theorem quotientFrame_mul (hp : IsQuotientCoveringMap p H) (z₀ : p ⁻¹' {x})
    (φ : Hᵐᵒᵖ →* Q) (γ : FundamentalGroup X x) (d : H)
    (h : (hp.isCoveringMap.monodromyPerm x γ z₀).val = d • z₀.val) (z : p ⁻¹' {x}) :
    quotientFrame hp z₀ φ (hp.isCoveringMap.monodromyPerm x γ z) =
      φ (MulOpposite.op d) * quotientFrame hp z₀ φ z := by
  obtain ⟨g, rfl⟩ := hp.exists_toPermFiber_eq z₀ z
  have hg : hp.fiberEquivGroup z₀ (hp.toPermFiber x g z₀) = g :=
    (hp.fiberEquivGroup_eq_iff _ _ _).mpr rfl
  have hcomm : hp.isCoveringMap.monodromyPerm x γ (hp.toPermFiber x g z₀) =
      hp.toPermFiber x g (hp.isCoveringMap.monodromyPerm x γ z₀) :=
    hp.monodromy_toPermFiber (γ := γ.toPath) (e := z₀) (g := g)
  have hgd : hp.fiberEquivGroup z₀ (hp.toPermFiber x g
      (hp.isCoveringMap.monodromyPerm x γ z₀)) = g * d := by
    rw [hp.fiberEquivGroup_eq_iff, hp.toPermFiber_apply_apply_coe, h, mul_smul]
  unfold quotientFrame
  rw [hcomm, hgd, hg, MulOpposite.op_mul, map_mul]

end Lifting

section Monomial

open scoped unitInterval

noncomputable section

variable {B U X E : Type*} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
  [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace E] {p : E → X}

/-- Based loops with pointwise multiplication, before taking homotopy classes. -/
def basedLoops (B : Type*) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] :
    Subgroup C(I, B) where
  carrier := {f | f 0 = 1 ∧ f 1 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro f g ⟨h, h'⟩ ⟨k, k'⟩
    exact ⟨by simp [h, k], by simp [h', k']⟩
  inv_mem' := by
    rintro f ⟨h, h'⟩
    exact ⟨by simp [h], by simp [h']⟩

def loopPath (l : basedLoops B) : Path (1 : B) 1 := ⟨l.val, l.property.1, l.property.2⟩

/-- Pointwise multiplication agrees up to based homotopy with concatenation in
the convention of `FundamentalGroup`. Move the two factors to opposite half intervals. -/
def loopClass (B : Type*) [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] :
    basedLoops B →* FundamentalGroup B 1 where
  toFun l := FundamentalGroup.fromPath (.mk (loopPath l))
  map_one' := rfl
  map_mul' l r := by
    apply congrArg (FundamentalGroup.fromPath (x := (1 : B)))
    change Path.Homotopic.Quotient.mk (loopPath (l * r)) =
      Path.Homotopic.Quotient.mk ((loopPath r).trans (loopPath l))
    apply Path.Homotopic.Quotient.eq.mpr
    have h : (((Path.refl 1).trans (loopPath l)).prod ((loopPath r).trans (Path.refl 1))).Homotopic
        ((loopPath l).prod (loopPath r)) :=
      ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.reflTrans _) (Path.Homotopy.transRefl _)⟩
    have hh := (h.map (⟨fun z : B × B ↦ z.1 * z.2, continuous_mul⟩ : C(B × B, B))).pathCast
      (one_mul (1 : B)).symm (one_mul (1 : B)).symm
    refine hh.symm.trans ?_
    have of_eq {v w : Path (1 : B) 1} (h : v = w) : v.Homotopic w := h ▸ .refl _
    apply of_eq
    ext t
    change ((Path.refl 1).trans (loopPath l)) t * ((loopPath r).trans (Path.refl 1)) t = _
    simp only [Path.trans_apply]
    split_ifs <;> simp

/-- The loop winding once in one coordinate and constant in all the others. -/
def axisLoop (γ : Path (1 : B) 1) (j : Fin n) : basedLoops (Fin n → B) :=
  ⟨⟨fun t i ↦ if i = j then γ t else 1, continuous_pi fun i ↦ by
    by_cases h : i = j <;> simp [h, γ.continuous, continuous_const]⟩,
    ⟨by ext i; simp, by ext i; simp⟩⟩

theorem axisLoop_word (γ : Path (1 : B) 1) (a : Fin n → ℕ) (e : ℕ) (t : I) :
    loopPath (word (axisLoop γ) a ^ e) t = fun i ↦ γ t ^ (a i * e) := by
  let ev (i : Fin n) : basedLoops (Fin n → B) →* B :=
    { toFun l := l.val t i, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  funext i
  change ev i (word (axisLoop γ) a ^ e) = _
  rw [map_pow, map_word, pow_mul]
  have haxis (j : Fin n) : ev i (axisLoop γ j) = if i = j then γ t else 1 := rfl
  simp [word, List.prod_ofFn, haxis, ite_pow]

/-- `f` parametrizes a family of local tori, e.g. circles in punctured discs
with nonvanishing factors and tangential coordinates parametrized by `U`. -/
def meridians (f : C(U × (Fin n → B), X)) (b : U) (γ : Path (1 : B) 1) :
    Fin n → FundamentalGroup X (f (b, 1)) :=
  fun i ↦ FundamentalGroup.map (f.comp ⟨fun v ↦ (b, v), by fun_prop⟩) 1
    (loopClass _ (axisLoop γ i))

theorem meridians_commute (f : C(U × (Fin n → B), X)) (b : U) (γ : Path (1 : B) 1)
    (i j : Fin n) : Commute (meridians f b γ i) (meridians f b γ j) := by
  unfold meridians
  exact ((Commute.all (axisLoop γ i) (axisLoop γ j)).map (loopClass _)).map _

/-- A pointwise monomial formula on a transverse loop produces a closed lift of
the ordered product. The factors coming from `U` contract by simple connectivity. -/
theorem closedLift_monomial [SimplyConnectedSpace U] (cov : IsCoveringMap p)
    (f : C(U × (Fin n → B), X)) {b : U} (η : Path b b) (γ : Path (1 : B) 1)
    (a : Fin n → ℕ) (e : ℕ) {z : E} (δ : Path z z)
    (hδ : ∀ t, p (δ t) = f (η t, fun i ↦ γ t ^ (a i * e))) :
    ∃ y, ClosedLift cov (word (meridians f b γ) a ^ e) y := by
  let w := word (axisLoop γ) a ^ e
  let ψ := (FundamentalGroup.map (f.comp ⟨fun v ↦ (b, v), by fun_prop⟩) 1).comp
    (loopClass (Fin n → B))
  have hw : ψ w = word (meridians f b γ) a ^ e := by
    unfold w
    rw [map_pow, map_word]
    rfl
  have h (t : I) : p (δ t) = f (η t, loopPath w t) := by rw [hδ, axisLoop_word]
  have hz : p z = f (b, 1) := by simpa using h 0
  rw [← hw]
  refine ⟨⟨z, hz⟩, .mk δ, ?_⟩
  have hη : (η.prod (loopPath w)).Homotopic ((Path.refl b).prod (loopPath w)) :=
    ⟨Path.Homotopic.prodHomotopy (SimplyConnectedSpace.paths_homotopic η (Path.refl b)).some
      (Path.Homotopy.refl _)⟩
  have eq : δ.map cov.continuous = ((η.prod (loopPath w)).map f.continuous).cast hz hz :=
    Path.ext (funext h)
  have hh := (hη.map f).pathCast hz hz
  rw [← eq] at hh
  exact Path.Homotopic.Quotient.eq.mpr hh

end

end Monomial

/-- The character used to check positivity need only exist on the local subgroup. -/
def localGenerator (T : Fin n → G) (i : Fin n) : Subgroup.closure (Set.range T) :=
  ⟨T i, Subgroup.subset_closure ⟨i, rfl⟩⟩

/-- A positive direction on the support rules out cancellation of every positive power,
even if the ambient transport group has torsion or has no nonzero integer characters. -/
theorem infinite_of_character (T : Fin n → G) (a : Fin n → ℕ)
    (χ : Subgroup.closure (Set.range T) →* Multiplicative ℤ)
    (hs : ∀ i, 0 ≤ (χ (localGenerator T i)).toAdd)
    (hp : ∃ i, 0 < a i ∧ 0 < (χ (localGenerator T i)).toAdd) :
    ¬ IsOfFinOrder (word T a) := by
  let H := Subgroup.closure (Set.range T)
  have he : H.subtype (word (localGenerator T) a) = word T a :=
    map_word H.subtype (localGenerator T) a
  have hpos : 0 < (χ (word (localGenerator T) a)).toAdd := by
    have eq : (χ (word (localGenerator T) a)).toAdd =
        ∑ i, a i • (χ (localGenerator T i)).toAdd := by
      rw [map_word]
      simp [word, List.prod_ofFn, toAdd_prod]
    rw [eq]
    obtain ⟨i, hi, ht⟩ := hp
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [nsmul_eq_mul]
      exact mul_nonneg (by positivity) (hs j)
    · rw [nsmul_eq_mul]
      exact mul_pos (by exact_mod_cast hi) ht
  rw [← he, (show Function.Injective H.subtype from Subtype.val_injective).isOfFinOrder_iff]
  intro hf
  obtain ⟨d, hd, hd'⟩ := hf.exists_pow_eq_one
  have hdχ := congrArg χ hd'
  rw [map_pow, map_one] at hdχ
  have hzero := (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, hdχ⟩).eq_one'
  rw [hzero] at hpos
  exact lt_irrefl (0 : ℤ) hpos

variable {C : Type*} {k : C → ℕ} {T : (c : C) → Fin (k c) → G} {q : FiniteImage G}

/-- The per-divisor conclusion of `Positive.FixedBoundary`, before attaching scheme data. -/
def FixedWord (T : (c : C) → Fin (k c) → G) (q : FiniteImage G) (b : ℕ) : Prop :=
  ∃ (c : C) (a : Fin (k c) → ℕ) (g : G) (x : q.carrier),
    word (T c) a ≠ 1 ∧ (∑ i, a i) ≤ b ∧ q.map (g * word (T c) a * g⁻¹) * x = x

section Family

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
  {cov : IsCoveringMap p}

/-- For a family of divisors the geometric inputs are the meridian actions, a closed
lift of a power, and the numerical comparison with the pullback multiplicity. Only
the images in the quotient need commute, and only for powers larger than one. -/
theorem fixedWord_family {D : Type*} (c : D → C) (b e : D → ℕ)
    (a : ∀ i, Fin (k (c i)) → ℕ) (he : ∀ i, 0 < e i)
    (hb : ∀ i, (∑ j, a i j) * e i ≤ b i)
    (hc : ∀ i, e i ≠ 1 → ∀ j l, Commute (q.map (T (c i) j)) (q.map (T (c i) l)))
    (χ : ∀ i, Subgroup.closure (Set.range (T (c i))) →* Multiplicative ℤ)
    (hs : ∀ i j, 0 ≤ (χ i (localGenerator (T (c i)) j)).toAdd)
    (hp : ∀ i, ∃ j, 0 < a i j ∧ 0 < (χ i (localGenerator (T (c i)) j)).toAdd)
    (u : D → X) (L : ∀ i, Fin (k (c i)) → FundamentalGroup X (u i))
    (F : ∀ i, (p ⁻¹' {u i}) → q.carrier) (g : D → G)
    (hF : ∀ i j z, F i (cov.monodromyPerm (u i) (L i j) z) =
      q.map (g i * T (c i) j * (g i)⁻¹) * F i z)
    (hl : ∀ i, ∃ z, ClosedLift cov (word (L i) (a i) ^ e i) z) :
    ∀ i, FixedWord T q (b i) := by
  intro i
  obtain ⟨z, hz⟩ := hl i
  have hfix := hz.fixed_all (F i) q.map (g i) (T (c i)) (hF i)
  obtain ⟨j, hj, hj'⟩ := hp i
  have hn := infinite_of_character (T (c i)) (fun j ↦ a i j * e i) (χ i) (hs i)
    ⟨j, mul_pos hj (he i), hj'⟩
  refine ⟨c i, fun j ↦ a i j * e i, 1, 1, ?_, ?_, ?_⟩
  · exact fun h ↦ hn (h.symm ▸ IsOfFinOrder.one)
  · rw [← Finset.sum_mul]
    exact hb i
  · have heq : q.map (word (T (c i)) (a i) ^ e i) =
        q.map (word (T (c i)) (fun j ↦ a i j * e i)) := by
      by_cases h1 : e i = 1
      · simp [h1]
      rw [map_pow, map_word, map_word, word_pow _ _ _ (hc i h1)]
    simpa only [one_mul, inv_one, mul_one, ← heq] using hfix 1 1

end Family

section Orders

variable {m : ℕ} {w : G}

/-- Exact order on the torsion part, and a prescribed lower bound on the first
return of an infinite-order element. This does not require a torsion-free group. -/
def InertiaBound (q : FiniteImage G) (m : ℕ) (w : G) : Prop :=
  (IsOfFinOrder w → orderOf (q.map w) = orderOf w) ∧
  (¬ IsOfFinOrder w → m < orderOf (q.map w))

theorem InertiaBound.of_avoid {M : ℕ} (hm : m < M) (hw : orderOf w < M)
    (avoid : ∀ e < M, w ^ e ≠ 1 → q.map (w ^ e) ≠ 1) : InertiaBound q m w := by
  have reflect (hlt : orderOf (q.map w) < M) : w ^ orderOf (q.map w) = 1 := by
    by_contra hn
    exact avoid _ hlt hn (by rw [map_pow, pow_orderOf_eq_one])
  constructor
  · intro hf
    have hle := Nat.le_of_dvd hf.orderOf_pos (orderOf_map_dvd q.map w)
    exact le_antisymm hle (orderOf_le_of_pow_eq_one (orderOf_pos _) (reflect (hle.trans_lt hw)))
  · intro hn
    by_contra! hle
    exact hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, orderOf_pos _, reflect (hle.trans_lt hm)⟩)

/-- A short return is genuine, as is *every* return of a torsion element. -/
theorem InertiaBound.fixed_iff (h : InertiaBound q m w) {e : ℕ}
    (he : e ≤ m ∨ IsOfFinOrder w) (g : G) (y : q.carrier) :
    q.map (g * w ^ e * g⁻¹) * y = y ↔ w ^ e = 1 := by
  rw [fixed_pow_iff]
  by_cases hf : IsOfFinOrder w
  · rw [h.1 hf, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro hd
    by_cases h0 : e = 0
    · rw [h0, pow_zero]
    exact ((not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd))
      ((he.resolve_right hf).trans_lt (h.2 hf))).elim
  · exact fun hw ↦ (orderOf_map_dvd q.map w).trans (orderOf_dvd_iff_pow_eq_one.mpr hw)

/-- One quotient, uniform over the exponent boxes of all charts. -/
def PreservesInertia (T : (c : C) → Fin (k c) → G) (m : ℕ) (q : FiniteImage G) : Prop :=
  ∀ c (a : Fin (k c) → ℕ), (∀ i, a i < m) → InertiaBound q m (word (T c) a)

/-- In particular this gives the short-word separation used in §4.3. -/
theorem PreservesInertia.separates (h : PreservesInertia T m q) (c : C)
    (a : Fin (k c) → Fin m) (hn : boundaryWord (T c) a ≠ 1) (g : G) (y : q.carrier) :
    q.map (g * boundaryWord (T c) a * g⁻¹) * y ≠ y := by
  have hb := h c (fun i ↦ (a i).val) (fun i ↦ (a i).isLt)
  have hm : 1 ≤ m := by
    by_contra! h0
    have ha (i : Fin (k c)) : (a i).val = 0 := by have := (a i).isLt; omega
    exact hn (by simp [boundaryWord, ha])
  have eq := hb.fixed_iff (e := 1) (Or.inl hm) g y
  rw [word_fin, pow_one] at eq
  exact mt eq.mp hn

theorem FixedWord.depth {b : ℕ} (hf : FixedWord T q b) (h : PreservesInertia T m q) :
    m ≤ b := by
  obtain ⟨c, a, g, y, hn, hb, hy⟩ := hf
  by_contra! hlt
  have ha (i : Fin (k c)) : a i < m :=
    (Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_lt
      (hb.trans_lt hlt)
  exact h.separates c (fun i ↦ ⟨a i, ha i⟩) hn g y hy

/-- No commutativity is needed to bound a multiplicity from a *power* of an ordered
word. Either some coordinate is already large, or the return exponent is large. -/
theorem PreservesInertia.depth_of_return (h : PreservesInertia T m q) (c : C)
    (a : Fin (k c) → ℕ) (e : ℕ) (hn : word (T c) a ^ e ≠ 1) (g : G) (y : q.carrier)
    (hy : q.map (g * word (T c) a ^ e * g⁻¹) * y = y) : m ≤ (∑ j, a j) * e := by
  have he : 0 < e := Nat.pos_of_ne_zero (fun h0 ↦ hn (by rw [h0, pow_zero]))
  have hle (i : Fin (k c)) : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have ha : 0 < ∑ j, a j := by
    by_contra! hz
    have h0 (i : Fin (k c)) : a i = 0 := Nat.eq_zero_of_le_zero ((hle i).trans hz)
    exact hn (by simp [word, h0])
  by_contra! hsmall
  have hbox (i : Fin (k c)) : a i < m :=
    (hle i).trans_lt ((le_mul_of_one_le_right (Nat.zero_le _) he).trans_lt hsmall)
  have hshort : e ≤ m := (le_mul_of_one_le_left (Nat.zero_le _) ha).trans hsmall.le
  exact hn (((h c a hbox).fixed_iff (Or.inl hshort) g y).mp hy)

end Orders

/-- Treat each bounded product as a single generator. A single application of the
matrix reduction theorem then controls its powers, without rearranging factors.
The quotient is chosen before the components upstairs or their multiplicities. -/
theorem transport_inertia {I A P : Type*} {J : I → Type*} {K N : Type u}
    [Field K] [Group P] [Fintype N] [DecidableEq N] [Fintype C]
    [Finite I] [∀ i, Finite (J i)] [Finite A]
    (gen : ∀ i : I, J i → (Matrix N N K)ˣ) (arrow : A → (Matrix N N K)ˣ)
    (T : (c : C) → Fin (k c) → transportSubgroup gen arrow) (m : ℕ)
    (ρ : P →* transportSubgroup gen arrow) :
    ∃ q : FiniteImage (transportSubgroup gen arrow), PreservesInertia T m q ∧
      ∀ x : q.carrier, {p : P | q.map (ρ p) * x = x} = ↑(q.map.comp ρ).ker := by
  classical
  let W := fun d : Σ c : C, Fin (k c) → Fin m ↦ boundaryWord (T d.1) d.2
  let R := Finset.univ.sup fun d ↦ orderOf (W d)
  let M := max m R + 1
  obtain ⟨q, avoid, stab⟩ := transport_boundary_cover gen arrow
    (fun _ : Σ c : C, Fin (k c) → Fin m ↦ 1) M (fun d _ ↦ W d) ρ
  have bound (d : Σ c : C, Fin (k c) → Fin m) : InertiaBound q m (W d) := by
    have hR : orderOf (W d) ≤ R :=
      Finset.le_sup (f := fun d ↦ orderOf (W d)) (Finset.mem_univ d)
    apply InertiaBound.of_avoid (M := M) (Nat.lt_succ_of_le (le_max_left _ _))
      (Nat.lt_succ_of_le (hR.trans (le_max_right _ _)))
    intro e he hn heq
    refine avoid d (fun _ ↦ ⟨e, he⟩) ?_ 1 1 ?_
    · simpa [boundaryWord, List.ofFn_succ] using hn
    · simpa [boundaryWord, List.ofFn_succ] using heq
  exact ⟨q, fun c a ha ↦ bound ⟨c, fun i ↦ ⟨a i, ha i⟩⟩, stab⟩

section Ramification

open AlgebraicGeometry CategoryTheory

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
  {cov : IsCoveringMap p} {m : ℕ}

/-- With injective labels, returns of bounded powers are detected already in the
original transport group. For torsion words there is no restriction on the power. -/
theorem PreservesInertia.closedLift_iff_pow_eq_one (h : PreservesInertia T m q)
    (cov : IsCoveringMap p) {x : X} (F : (p ⁻¹' {x}) → q.carrier) (hinj : Function.Injective F)
    (g : G) (c : C) (L : Fin (k c) → FundamentalGroup X x)
    (hF : ∀ j z, F (cov.monodromyPerm x (L j) z) = q.map (g * T c j * g⁻¹) * F z)
    (a : Fin (k c) → ℕ) (ha : ∀ j, a j < m) (e : ℕ)
    (he : e ≤ m ∨ IsOfFinOrder (word (T c) a)) (z : p ⁻¹' {x}) :
    ClosedLift cov (word L a ^ e) z ↔ word (T c) a ^ e = 1 := by
  rw [closedLift_iff, ← hinj.eq_iff, monodromy_word_pow cov F q.map g L (T c) hF,
    (h c a ha).fixed_iff he]

/-- Geometric data at one component. In particular no quotient fixed point,
kernel membership or lower bound on the multiplicity is a field. -/
structure MeridianLift (T : (c : C) → Fin (k c) → G) (q : FiniteImage G)
    (cov : IsCoveringMap p) (b : ℕ) where
  c : C
  a : Fin (k c) → ℕ
  e : ℕ
  le : (∑ j, a j) * e ≤ b
  x : X
  L : Fin (k c) → FundamentalGroup X x
  F : (p ⁻¹' {x}) → q.carrier
  g : G
  equivariant : ∀ j z, F (cov.monodromyPerm x (L j) z) = q.map (g * T c j * g⁻¹) * F z
  closed : ∃ z, ClosedLift cov (word L a ^ e) z

/-- In a regular cover it suffices to identify the individual meridian displacements
at one reference point. The closed lift may start on a different sheet. -/
noncomputable def MeridianLift.of_quotient {H : Type*} [Group H] [MulAction H E]
    (hp : IsQuotientCoveringMap p H) {b : ℕ} (c : C) (a : Fin (k c) → ℕ) (e : ℕ)
    (hb : (∑ j, a j) * e ≤ b) {x : X} (z₀ : p ⁻¹' {x}) (L : Fin (k c) → FundamentalGroup X x)
    (g : G) (φ : Hᵐᵒᵖ →* q.carrier) (δ : Fin (k c) → H)
    (hδ : ∀ j, (hp.isCoveringMap.monodromyPerm x (L j) z₀).val = δ j • z₀.val)
    (hφ : ∀ j, φ (MulOpposite.op (δ j)) = q.map (g * T c j * g⁻¹))
    (hl : ∃ z, ClosedLift hp.isCoveringMap (word L a ^ e) z) :
    MeridianLift T q hp.isCoveringMap b where
  c := c
  a := a
  e := e
  le := hb
  x := x
  L := L
  F := quotientFrame hp z₀ φ
  g := g
  equivariant j z := by rw [quotientFrame_mul hp z₀ φ _ _ (hδ j), hφ]
  closed := hl

/-- The only support condition required here is nontriviality of this particular
power *before* reduction. In particular the local generators need not commute. -/
theorem MeridianLift.depth {b : ℕ} (d : MeridianLift T q cov b) (h : PreservesInertia T m q)
    (hn : word (T d.c) d.a ^ d.e ≠ 1) : m ≤ b := by
  obtain ⟨z, hz⟩ := d.closed
  have hf := hz.fixed_all d.F q.map d.g (T d.c) d.equivariant
  exact (h.depth_of_return d.c d.a d.e hn 1 1 (hf 1 1)).trans d.le

/-- Ramification along the specified components of a factored pullback ideal.
No uniform depth claim is made for components with trivial local monodromy. -/
theorem PreservesInertia.comap_le_pow {Z Y : Scheme.{u}} {D : Type*} [Fintype D]
    (h : PreservesInertia T m q) (μ : Z ⟶ Y) (I : Y.IdealSheafData)
    (J : D → Z.IdealSheafData) (b : D → ℕ)
    (factor : I.comap μ ≤ ∏ i, J i ^ b i) (d : ∀ i, MeridianLift T q cov (b i))
    (hn : ∀ i, word (T (d i).c) (d i).a ^ (d i).e ≠ 1) :
    I.comap μ ≤ (∏ i, J i) ^ m := by
  have split : (∏ i, J i ^ b i) = (∏ i, J i) ^ m * ∏ i, J i ^ (b i - m) := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    rw [← pow_add, Nat.add_sub_of_le ((d i).depth h (hn i))]
  rw [split] at factor
  exact factor.trans (mul_le_of_le_one_right bot_le le_top)

open Scheme.IdealSheafData in
/-- For a full factorization the support calculation is automatic. In particular,
no identification of the reduced inverse image ideal with a product is needed. -/
theorem PreservesInertia.ramification {Z Y : Scheme.{u}} {D : Type*} [Fintype D]
    (h : PreservesInertia T m q) (μ : Z ⟶ Y) (S : TopologicalSpace.Closeds Y)
    (J : D → Z.IdealSheafData) (b : D → ℕ)
    (factor : (vanishingIdeal S).comap μ = ∏ i, J i ^ b i)
    (d : ∀ i, MeridianLift T q cov (b i))
    (hn : ∀ i, word (T (d i).c) (d i).a ^ (d i).e ≠ 1) :
    (vanishingIdeal S).comap μ ≤ vanishingIdeal (S.preimage μ.continuous) ^ m := by
  classical
  have supp (s : Finset D) :
      (∏ i ∈ s, J i ^ b i).support ≤ (∏ i ∈ s, J i).support := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, support_mul, support_mul]
      refine sup_le_sup ?_ ih
      cases b i <;> simp
  have hJ : (∏ i, J i) ≤ vanishingIdeal (S.preimage μ.continuous) := by
    apply le_support_iff_le_vanishingIdeal.mp
    have H := supp Finset.univ
    rw [← factor, support_comap] at H
    exact H
  exact (h.comap_le_pow μ _ J b factor.le d hn).trans (pow_le_pow_left₀ bot_le hJ m)

end Ramification

section LocalFamily

open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

variable {X E H : Type*} [TopologicalSpace X] [TopologicalSpace E] [Group H] [MulAction H E]
  {p : E → X} {hp : IsQuotientCoveringMap p H} {m b : ℕ}

/-- A transverse loop in the cover, with a monomial expression for its projection.
`B` may be the circle group. The contractible directions and units are parameterized
by `U`. The last field compares the deck displacements at just one reference sheet. -/
structure MonomialData (T : (c : C) → Fin (k c) → G) (q : FiniteImage G)
    (hp : IsQuotientCoveringMap p H) (b : ℕ) where
  B : Type*
  [groupB : CommGroup B]
  [topB : TopologicalSpace B]
  [contB : IsTopologicalGroup B]
  U : Type*
  [topU : TopologicalSpace U]
  [scU : SimplyConnectedSpace U]
  c : C
  a : Fin (k c) → ℕ
  e : ℕ
  pos : 0 < e
  le : (∑ i, a i) * e ≤ b
  f : C(U × (Fin (k c) → B), X)
  u : U
  η : Path u u
  γ : Path (1 : B) 1
  z : E
  δ : Path z z
  formula : ∀ t, p (δ t) = f (η t, fun i ↦ γ t ^ (a i * e))
  z₀ : p ⁻¹' {f (u, 1)}
  g : G
  φ : Hᵐᵒᵖ →* q.carrier
  action : ∀ i, φ (hp.fundamentalGroupToMulOpposite z₀ (meridians f u γ i)) =
    q.map (g * T c i * g⁻¹)

attribute [local instance] MonomialData.groupB MonomialData.topB MonomialData.contB
  MonomialData.topU MonomialData.scU

/-- Recover the abstract lifting data without a fixed-point or a kernel hypothesis. -/
noncomputable def MonomialData.toMeridianLift (d : MonomialData T q hp b) :
    MeridianLift T q hp.isCoveringMap b :=
  MeridianLift.of_quotient hp d.c d.a d.e d.le d.z₀ (meridians d.f d.u d.γ) d.g d.φ
    (fun i ↦ (hp.fundamentalGroupToMulOpposite d.z₀ (meridians d.f d.u d.γ i)).unop)
    (fun _ ↦ hp.unop_fundamentalGroupToMulOpposite_smul.symm) d.action
    (closedLift_monomial hp.isCoveringMap d.f d.η d.γ d.a d.e d.δ d.formula)

/-- The full multiplicity vector fixes every sheet after every base path change.
Commutativity follows on the local torus, even if it fails in the transport group. -/
theorem MonomialData.fixed_all (d : MonomialData T q hp b) (g : G) (y : q.carrier) :
    q.map (g * word (T d.c) (fun i ↦ d.a i * d.e) * g⁻¹) * y = y := by
  let L := meridians d.f d.u d.γ
  obtain ⟨z, hz⟩ := closedLift_monomial hp.isCoveringMap d.f d.η d.γ d.a d.e d.δ d.formula
  change ClosedLift hp.isCoveringMap (word L d.a ^ d.e) z at hz
  rw [word_pow L _ _ (meridians_commute d.f d.u d.γ)] at hz
  have hl : ClosedLift hp.isCoveringMap (word L (fun i ↦ d.a i * d.e) ^ 1) z := by
    rwa [pow_one]
  simpa only [pow_one] using hl.fixed_all d.toMeridianLift.F q.map d.g (T d.c)
    d.toMeridianLift.equivariant g y

/-- A direction in the dual of the local subgroup which is nonnegative on all
generators and strictly positive on at least one active component. -/
def MonomialData.Positive (d : MonomialData T q hp b) : Prop :=
  ∃ χ : Subgroup.closure (Set.range (T d.c)) →* Multiplicative ℤ,
    (∀ i, 0 ≤ (χ (localGenerator (T d.c) i)).toAdd) ∧
    ∃ i, 0 < d.a i ∧ 0 < (χ (localGenerator (T d.c) i)).toAdd

theorem MonomialData.Positive.pow_ne_one {d : MonomialData T q hp b} (h : d.Positive) :
    word (T d.c) d.a ^ d.e ≠ 1 := by
  obtain ⟨χ, hs, ht⟩ := h
  exact fun he ↦ infinite_of_character _ _ χ hs ht
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, d.pos, he⟩)

/-- The output is definitionally the family of witnesses in `Positive.FixedBoundary`.
The index can also range over components of all admissible factorizations at once. -/
theorem fixedWord_family_of_monomial {D : Type*} {b : D → ℕ}
    (d : ∀ i, MonomialData T q hp (b i)) (h : ∀ i, (d i).Positive) :
    ∀ i, FixedWord T q (b i) := by
  intro i
  obtain ⟨χ, hs, j, hj, ht⟩ := h i
  refine ⟨(d i).c, fun l ↦ (d i).a l * (d i).e, 1, 1, ?_, ?_, (d i).fixed_all 1 1⟩
  · have hn := infinite_of_character (T (d i).c) (fun l ↦ (d i).a l * (d i).e) χ hs
      ⟨j, mul_pos hj (d i).pos, ht⟩
    exact fun hw ↦ hn (hw.symm ▸ IsOfFinOrder.one)
  · rw [← Finset.sum_mul]
    exact (d i).le

/-- From the pointwise monomial formulas and local positivity to the power of the
reduced inverse-image ideal, for a single given factorization of the pullback. -/
theorem PreservesInertia.ramification_of_monomial {Z Y : Scheme.{u}} {D : Type*} [Fintype D]
    (h : PreservesInertia T m q) (μ : Z ⟶ Y) (S : TopologicalSpace.Closeds Y)
    (J : D → Z.IdealSheafData) (b : D → ℕ)
    (factor : (vanishingIdeal S).comap μ = ∏ i, J i ^ b i)
    (d : ∀ i, MonomialData T q hp (b i)) (pos : ∀ i, (d i).Positive) :
    (vanishingIdeal S).comap μ ≤ vanishingIdeal (S.preimage μ.continuous) ^ m :=
  h.ramification μ S J b factor (fun i ↦ (d i).toMeridianLift) (fun i ↦ (pos i).pow_ne_one)

end LocalFamily

#print axioms closedLift_word_pow_iff
#print axioms closedLift_monomial
#print axioms fixedWord_family
#print axioms fixedWord_family_of_monomial
#print axioms transport_inertia
#print axioms MeridianLift.of_quotient
#print axioms PreservesInertia.closedLift_iff_pow_eq_one
#print axioms PreservesInertia.comap_le_pow
#print axioms PreservesInertia.ramification
#print axioms PreservesInertia.ramification_of_monomial

end Q478.Cover.BoundaryInertia
