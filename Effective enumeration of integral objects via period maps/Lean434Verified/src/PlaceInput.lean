import GaloisPairOpen
import ChartEnumeration

/-! # From generators of the finite places to the base of §5

The arithmetic data are lists of lists of algebraic integers. Each inner list
presents one prime ideal. Neither an ordering of the places nor a test for
membership in a prime ideal is needed by the product algorithm.
-/

open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
open scoped Pointwise

namespace Positive.PlaceInput
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

section Products
variable {R : Type*} [CommRing R]

/-- Multiply generators, taking one entry from each row. The empty family
represents the unit ideal, including when there are no excluded places. -/
def products (rows : List (List R)) : List R :=
  rows.foldr (fun xs ys => xs.flatMap (fun x => ys.map (fun y => x * y))) [1]

noncomputable def rowIdeal (xs : List R) : Ideal R := Ideal.span {x | x ∈ xs}

theorem rowIdeal_products (rows : List (List R)) :
    rowIdeal (products rows) = (rows.map rowIdeal).prod := by
  induction rows with
  | nil =>
    have h : {x : R | x ∈ products ([] : List (List R))} = {1} := by
      ext x
      simp [products]
    rw [rowIdeal, h, Ideal.span_singleton_one, List.map_nil, List.prod_nil, Ideal.one_eq_top]
  | cons xs rows ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    unfold rowIdeal
    rw [Ideal.span_mul_span]
    congr 1
    ext z
    simp only [products, List.foldr_cons, Set.mem_ofPred_eq, List.mem_flatMap,
      List.mem_map, Set.mem_mul]

end Products

noncomputable section
variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- Each place is listed exactly once, with arbitrary row order. Only `rows`
are consumed as effective input. The assignment of rows to primes is logical. -/
def Presents (S : Finset (FinPlace K)) (rows : List (List (𝓞 K))) : Prop :=
  ∃ g : FinPlace K → List (𝓞 K), (∀ v ∈ S, rowIdeal (g v) = v.asIdeal) ∧
    rows.Perm (S.toList.map g)

/-- The input format covers every finite set. This existence argument is
separate from the algorithm, whose inputs already include the generators. -/
theorem exists_presentation (S : Finset (FinPlace K)) :
    ∃ rows, Presents S rows := by
  have h (v : FinPlace K) : ∃ xs : List (𝓞 K), rowIdeal xs = v.asIdeal := by
    obtain ⟨t, ht⟩ := Ideal.fg_of_isNoetherianRing v.asIdeal
    refine ⟨t.toList, ?_⟩
    have he : {x | x ∈ t.toList} = (t : Set (𝓞 K)) := by ext; simp
    rw [rowIdeal, he]
    exact ht
  choose g hg using h
  exact ⟨S.toList.map g, g, fun v _ => hg v, List.Perm.refl _⟩

variable {S : Finset (FinPlace K)} {rows : List (List (𝓞 K))}

omit [NumberField K] in
theorem Presents.product (h : Presents S rows) :
    rowIdeal (products rows) = ∏ v ∈ S, v.asIdeal := by
  obtain ⟨g, hg, hp⟩ := h
  rw [rowIdeal_products, (hp.map rowIdeal).prod_eq, List.map_map, Finset.prod_map_toList]
  exact Finset.prod_congr rfl hg

theorem Presents.intersection (h : Presents S rows) :
    rowIdeal (products rows) = ⨅ v ∈ S, v.asIdeal := by
  rw [h.product]
  apply Ideal.prod_eq_iInf_of_pairwise_isCoprime
  intro v _ w _ hne
  exact Ideal.isCoprime_of_isMaximal (fun e => hne (IsDedekindDomain.HeightOneSpectrum.ext e))

/-- The closed point of the *whole* spectrum belonging to a finite place. -/
def point (v : FinPlace K) : PrimeSpectrum (𝓞 K) := ⟨v.asIdeal, inferInstance⟩

theorem Presents.excluded_iff (h : Presents S rows) (x : PrimeSpectrum (𝓞 K)) :
    x ∉ placeOpen K (products rows) ↔ ∃ v ∈ S, point v = x := by
  change ¬ x ∉ PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ products rows} ↔ _
  rw [not_not, PrimeSpectrum.mem_zeroLocus, ← Ideal.span_le]
  change rowIdeal (products rows) ≤ x.asIdeal ↔ _
  rw [h.product, x.isPrime.prod_le]
  constructor
  · rintro ⟨v, hv, he⟩
    exact ⟨v, hv, PrimeSpectrum.ext (v.isMaximal.eq_of_le x.isPrime.ne_top he)⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, le_rfl⟩

theorem Presents.complement (h : Presents S rows) :
    (Set.range (placeOpen K (products rows)).ι)ᶜ = point '' (S : Set (FinPlace K)) := by
  rw [Scheme.Opens.range_ι]
  ext x
  exact h.excluded_iff x

omit [NumberField K] in
theorem Presents.nonzero (h : Presents S rows) : ∃ a ∈ products rows, a ≠ 0 := by
  by_contra! hz
  have he : rowIdeal (products rows) ≤ (⊥ : Ideal (𝓞 K)) :=
    Ideal.span_le.mpr fun a ha => Ideal.mem_bot.mpr (hz a ha)
  have hp : (⊥ : Ideal (𝓞 K)).IsPrime := inferInstance
  rw [h.product, hp.prod_le] at he
  obtain ⟨v, _, hv⟩ := he
  exact v.ne_bot (le_bot_iff.mp hv)

/-- Computing the list itself requires no proofs about its rows. -/
theorem can_products :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), getE (products rows)) := by
  eff_intro K _ hK rows
  unfold products
  eff

/-- The finite-place version of `complement`, in the form used in integrality tests. -/
theorem Presents.at_place (h : Presents S rows) (v : FinPlace K) :
    (∀ a ∈ products rows, a ∈ v.asIdeal) ↔ v ∈ S := by
  have he : point v ∉ Set.range (placeOpen K (products rows)).ι ↔ v ∈ S := by
    change point v ∈ (Set.range (placeOpen K (products rows)).ι)ᶜ ↔ _
    rw [h.complement]
    constructor
    · rintro ⟨w, hw, e⟩
      have hwv : w = v := IsDedekindDomain.HeightOneSpectrum.ext
        (congrArg PrimeSpectrum.asIdeal e)
      exact hwv ▸ hw
    · exact fun hv => ⟨v, hv, rfl⟩
  exact (not_not.symm.trans (not_congr (placeOpen_iff K (products rows) v))).trans he

/-- The open depends on the set of places alone. -/
theorem Presents.open_eq (h : Presents S rows) {rows' : List (List (𝓞 K))}
    (h' : Presents S rows') : placeOpen K (products rows) = placeOpen K (products rows') := by
  ext x
  exact not_iff_not.mp ((h.excluded_iff x).trans (h'.excluded_iff x).symm)

/-- Factor the generic point without requiring it as additional input. -/
def Presents.generic (h : Presents S rows) :
    Spec (CommRingCat.of K) ⟶ (placeOpen K (products rows)).toScheme :=
  (placeOpen_generic K _ h.nonzero).choose

theorem Presents.generic_over (h : Presents S rows) :
    h.generic ≫ (placeOpen K (products rows)).ι = affineMap (𝓞 K) K :=
  (placeOpen_generic K _ h.nonzero).choose_spec.1

theorem Presents.generic_unique (h : Presents S rows)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K (products rows)).toScheme)
    (hb : b ≫ (placeOpen K (products rows)).ι = affineMap (𝓞 K) K) : b = h.generic :=
  (cancel_mono (placeOpen K (products rows)).ι).mp (hb.trans h.generic_over.symm)

theorem Presents.generic_properties (h : Presents S rows) :
    IntegralLLP h.generic ∧ QuasiCompact h.generic ∧ QuasiSeparated h.generic :=
  (placeOpen_generic K _ h.nonzero).choose_spec.2

/-- Uniform preprocessing. The input channel carries the number field and
its rows, while the places and their presentation certify correctness. -/
theorem can_place_input :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), ALL (S : Finset (FinPlace K)) (_ : Presents S rows),
      SOME (s : List (𝓞 K)) (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme),
        ensureE (rowIdeal s = ⨅ v ∈ S, v.asIdeal ∧
          (Set.range (placeOpen K s).ι)ᶜ = point '' (S : Set (FinPlace K)) ∧
          (∃ a ∈ s, a ≠ 0) ∧ b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K ∧
          IntegralLLP b ∧ QuasiCompact b ∧ QuasiSeparated b) (getE s)) := by
  eff_intro K _ hK rows S h
  eff_use products rows
  eff_use h.generic
  eff_split
  · eff_apply can_products K rows <;> eff
  exact ⟨h.intersection, h.complement, h.nonzero, h.generic_over, h.generic_properties⟩

open ZeroJoin Q478.External Positive.Output Descent
universe u v
set_option maxHeartbeats 15500000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 700000

/-- The chart enumerator of §5 with a separate generator list for each
excluded place. `S` and its presentation proof are logical parameters.
The single list defining the base open and its generic map have both been
eliminated from the caller's data. The geometric disjunction is unchanged. -/
theorem can_enumerate_places :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), ALL (S : Finset (FinPlace K)) (h : Presents S rows),
      INPUT d w k : ℕ,
      ALL (D : Atlas (placeOpen K (products rows)).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (T : Chart D U A B d w k)
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K (products rows)).ι),
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code, INPUT q : Fin k → ZeroJoin.Code,
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      INPUT r : ℕ, ALL (Q : Algebra.Presentation (𝓞 K) U (Fin k) (Fin r)) (_ : Q.val = T.l),
      getE Q.relation ⟶ₑ
      ALL (_ : Modification.CoversCurves T ∨ Active.ChartStep D),
      SOME (a : ℕ) (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (m : ℕ) (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D),
        ensureE (Complete (D := D) h.generic z ∧ (∀ i, Batch.Correct h.generic (z (g i).val) (L i)) ∧
            YonedaTable.{u,v} h.generic L ∧ CategoricalRows h.generic L ∧
            AllCoverRows h.generic L ∧ AllFamilyRows h.generic L ∧
            Finite (Skeleton (Descent D)) ∧
            Finite (Skeleton (restrictionFunctor (D := D) h.generic).EssImageSubcategory) ∧
            Nat.card (Skeleton (Descent D)) = ∑ i, (L i).t ∧
            Nat.card (Skeleton (restrictionFunctor (D := D) h.generic).EssImageSubcategory) =
              ∑ i, (L i).t)
          ((ALL V : CoverFamilies.Family (placeOpen K (products rows)).toScheme,
              getE (Nat.card (Skeleton (CoverData D (CoverFamilies.total V))))) ∧ₑ
            getE (Nat.card (Skeleton (Descent D))) ∧ₑ
            getE (Nat.card (Skeleton (restrictionFunctor (D := D) h.generic).EssImageSubcategory)) ∧ₑ
            getE a ∧ₑ getE (fun i => coordinates T (z i)) ∧ₑ getE m ∧ₑ
            getE (fun i => (g i).val) ∧ₑ (INPUT i, Batch.Data T (L i)))) := by
  have run := can_enumerate_charts.{u,v}
  eff_intro K _ hK rows S h d w k D _ U A B _ _ _ _ _ T hi v p q hv hp hq r Q he hQ progress
  eff_have gs : getE (products rows)
  · eff_apply can_products K rows <;> eff
  eff_apply run K (products rows) d w k D U A B T h.generic hi h.generic_over
    v p q hv hp hq r Q he progress
  all_goals eff

/-- An arbitrary generating list for the intersection defines precisely the
same open as the product construction. In particular the list need not
contain every product of the original generators. -/
theorem open_of_intersection {s : List (𝓞 K)}
    (hs : rowIdeal s = ⨅ v ∈ S, v.asIdeal) (h : Presents S rows) :
    placeOpen K s = placeOpen K (products rows) := by
  ext x
  change (x : PrimeSpectrum (𝓞 K)) ∉ PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ s} ↔
    (x : PrimeSpectrum (𝓞 K)) ∉ PrimeSpectrum.zeroLocus {a : 𝓞 K | a ∈ products rows}
  rw [← PrimeSpectrum.zeroLocus_span, ← PrimeSpectrum.zeroLocus_span {a : 𝓞 K | a ∈ products rows}]
  have he := hs.trans h.intersection.symm
  unfold rowIdeal at he
  rw [he]

/-- An integer in the intersection exists even for the empty family. Only
this proof uses residue characteristics. The algorithm searches for `d`. -/
theorem exists_modulus (S : Finset (FinPlace K)) :
    ∃ d : ℕ, 0 < d ∧ (d : 𝓞 K) ∈ ⨅ v ∈ S, v.asIdeal := by
  refine ⟨∏ v ∈ S, v.resPrime.val, Finset.prod_pos (fun v _ => v.resPrime.property.pos), ?_⟩
  simp only [Ideal.mem_iInf]
  intro v hv
  exact (v.natCast_mem _).mpr (Finset.dvd_prod_of_mem (fun w : FinPlace K => w.resPrime.val) hv)

/-- Alternative input: a finite family of prime membership procedures.
Repetitions are harmless, and a positive common modulus is not an input.
The output is one generating list for the intersection, with certified
complement and generic lift. -/
theorem can_place_of_membership :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT n : ℕ, ALL (p : Fin n → FinPlace K) (S : Finset (FinPlace K))
        (_ : ∀ v, v ∈ S ↔ ∃ i, p i = v),
      getE (fun (i : Fin n) (x : 𝓞 K) => x ∈ (p i).asIdeal) ⟶ₑ
      SOME (s : List (𝓞 K)) (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme),
        ensureE (rowIdeal s = ⨅ v ∈ S, v.asIdeal ∧
          (Set.range (placeOpen K s).ι)ᶜ = point '' (S : Set (FinPlace K)) ∧
          (∃ a ∈ s, a ≠ 0) ∧ b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K ∧
          IntegralLLP b ∧ QuasiCompact b ∧ QuasiSeparated b) (getE s)) := by
  eff_intro K _ hK n p S hp mem
  let I : Ideal (𝓞 K) := ⨅ v ∈ S, v.asIdeal
  have hI (x : 𝓞 K) : x ∈ I ↔ ∀ i, x ∈ (p i).asIdeal := by
    simp only [I, Ideal.mem_iInf]
    constructor
    · exact fun h i => h _ ((hp (p i)).mpr ⟨i, rfl⟩)
    · intro h v hv
      obtain ⟨i, rfl⟩ := (hp v).mp hv
      exact h i
  eff_have hm : getE (fun x => x ∈ I)
  · eff_intro x
    rw [hI]
    eff
  eff_obtain d hd : FIND d : ℕ, 0 < d ∧ (d : 𝓞 K) ∈ I
  · eff_search
    · exact exists_modulus S
    · eff
    · eff
  eff_obtain s hs := can_int_generators K d hd.1 I hd.2
  · eff
  · eff
  · eff
  obtain ⟨rows, h⟩ := exists_presentation S
  have eq := open_of_intersection (s := s) hs h
  have hz : ∃ a ∈ s, a ≠ 0 := by
    by_contra! hzero
    have he : rowIdeal s ≤ (⊥ : Ideal (𝓞 K)) :=
      Ideal.span_le.mpr fun a ha => Ideal.mem_bot.mpr (hzero a ha)
    have hdI : (d : 𝓞 K) ∈ rowIdeal s := by rw [show rowIdeal s = I from hs]; exact hd.2
    exact (Nat.cast_ne_zero.mpr hd.1.ne') (Ideal.mem_bot.mp (he hdI))
  obtain ⟨b, hb, hb'⟩ := placeOpen_generic K s hz
  eff_use s
  eff_use b
  eff_split
  · eff
  exact ⟨hs, by rw [eq]; exact h.complement, hz, hb, hb'⟩

/-- An element of the number field is integral outside `S` exactly when no
prime dividing a clearing denominator is both outside `S` and a pole. The
finite-place condition uses the actual prime ideals, even above split primes. -/
theorem Presents.integral_iff (h : Presents S rows) (x : K) (d : ℕ)
    (hd : IsIntegral ℤ ((d : K) * x)) :
    (∀ v : FinPlace K, v ∉ S → v.abv x ≤ 1) ↔
      ¬ ∃ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal ∧
        ((¬ ∀ a ∈ products rows, a ∈ v.asIdeal) ∧ ¬ v.abv x ≤ 1) := by
  constructor
  · rintro hall ⟨v, _, hv, hn⟩
    exact hn (hall v ((h.at_place v).not.mp hv))
  · intro hnone v hv
    by_cases hmem : (d : 𝓞 K) ∈ v.asIdeal
    · exact Classical.byContradiction fun hn =>
        hnone ⟨v, hmem, (h.at_place v).not.mpr hv, hn⟩
    · have hone := (v.abv_eq_one_iff (d : 𝓞 K)).mpr hmem
      rw [RingOfIntegers.coe_eq_algebraMap, map_natCast] at hone
      have ht := (FinPlace.isIntegral_iff _).mp hd v
      rwa [map_mul, hone, one_mul] at ht

/-- Effective membership in the ring of S-integers, directly from the rows.
Neither a common denominator nor a local membership procedure is an input. -/
theorem can_integral_outside :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), ALL (S : Finset (FinPlace K)) (_ : Presents S rows),
      INPUT x : K, getE (∀ v : FinPlace K, v ∉ S → v.abv x ≤ 1)) := by
  eff_intro K _ hK rows S h x
  eff_have gs : getE (products rows)
  · eff_apply can_products K rows <;> eff
  eff_obtain d hd := can_int_clear_list K [x]
  · eff
  rw [h.integral_iff x d (hd.2 x (List.mem_singleton_self x))]
  eff_have bad : getE (∃ v : FinPlace K, (d : 𝓞 K) ∈ v.asIdeal ∧
      ((¬ ∀ a ∈ products rows, a ∈ v.asIdeal) ∧ ¬ v.abv x ≤ 1))
  · eff_apply can_int_exists_place K d hd.1 (fun v =>
      (¬ ∀ a ∈ products rows, a ∈ v.asIdeal) ∧ ¬ v.abv x ≤ 1)
    · eff
    · eff
    · eff_intro v hv hm
      eff_have hi : getE (v.abv x ≤ 1)
      · eff_apply can_integral_at_place K d hd.1 v hv x <;> eff
      eff
  eff

/-- Every finite set can also be presented by prime ideals in a single
finite quotient. This assertion does not require effective access to `S`. -/
theorem exists_place_codes (S : Finset (FinPlace K)) :
    ∃ (d : ℕ) (hd : 0 < d) (n : ℕ) (c : Fin n → IntPlaceCode K d),
      ∀ v, v ∈ S ↔ ∃ i, intDecodePlace K d hd (c i) = v := by
  obtain ⟨d, hd, hmem⟩ := exists_modulus S
  simp only [Ideal.mem_iInf] at hmem
  have hex (i : Fin S.toList.length) : ∃ P : IntPlaceCode K d,
      intDecodePlace K d hd P = S.toList.get i := by
    apply (int_exists_place_iff K d hd (fun v => v = S.toList.get i)).mp
    exact ⟨_, hmem _ (Finset.mem_toList.mp (List.get_mem S.toList i)), rfl⟩
  choose c hc using hex
  refine ⟨d, hd, S.toList.length, c, fun v => ?_⟩
  simp only [hc, ← List.mem_iff_get, Finset.mem_toList]

/-- With finite quotient codes as input, the membership procedures in
`can_place_of_membership` are supplied by the code itself. -/
theorem can_place_of_codes :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT d : ℕ, ALL hd : 0 < d, INPUT n : ℕ, INPUT c : Fin n → IntPlaceCode K d,
      ALL (S : Finset (FinPlace K)) (_ : ∀ v, v ∈ S ↔ ∃ i, intDecodePlace K d hd (c i) = v),
      SOME (s : List (𝓞 K)) (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme),
        ensureE (rowIdeal s = ⨅ v ∈ S, v.asIdeal ∧
          (Set.range (placeOpen K s).ι)ᶜ = point '' (S : Set (FinPlace K)) ∧
          (∃ a ∈ s, a ≠ 0) ∧ b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K ∧
          IntegralLLP b ∧ QuasiCompact b ∧ QuasiSeparated b) (getE s)) := by
  eff_intro K _ hK d hd n c S hc
  eff_apply can_place_of_membership K n (fun i => intDecodePlace K d hd (c i)) S hc
  · eff
  · eff
  · eff_intro i x
    rw [← (intDecodePlace_spec K d hd (c i)).2 x]
    eff

end
end Positive.PlaceInput
