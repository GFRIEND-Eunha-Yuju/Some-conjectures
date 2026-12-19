import PlaceClasses

/-!
# Finite, self-contained output representatives for Definition 1.1

An output word contains an exact primitive element, the atlas coordinates, and
one pair (image of the primitive element, arrow coordinates) per automorphism.
All scalar entries use the rational polynomial and isolating-interval format
of `ComplexCode`.  Neither an index into a batch nor a stack object is needed
to interpret a word.
-/
open AlgebraicGeometry CategoryTheory NumberField Bridge434.Cech ZeroJoin
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith Q478.External
namespace Positive.Output.PlaceCodes
open Descent AtlasComparison AtlasYoneda StackTransport PlaceInput PlacePresentation PlaceClasses
noncomputable section
set_option maxHeartbeats 12500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
universe u v

abbrev Packet (α : Type) := α × List α × List (α × List α)
abbrev Word := Packet ComplexCode

def read (c : Word) : Packet qbar :=
  (decodeComplex c.1, c.2.1.map decodeComplex,
   c.2.2.map fun a => (decodeComplex a.1, a.2.map decodeComplex))

private theorem can_packList :
    Can (ALL (α β : Type) [ERep α] [ERep β] (f : β → α),
      (INPUT x : α, FIND y : β, f y = x) ⟶ₑ
      INPUT l : List α, FIND ys : List β, ys.map f = l) := by
  eff_intro α β _ _ f alg l
  eff_obtain ys hs := can_list_choose α β (fun x y => f y = x) l
  · eff
  · eff_intro x _
    eff_apply alg x
    eff
  eff_use ys
  · eff
  clear * - hs
  induction hs with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ List.cons h ih

private theorem can_scalar : Can (INPUT x : qbar, FIND y : ComplexCode, decodeComplex y = x) := by
  eff_intro (x,hx)
  eff_obtain y hy := hx
  eff_use y
  · eff
  exact Subtype.ext hy

/-- Extract the actual scalar names, preserving all list positions. -/
theorem can_pack : Can (INPUT x : Packet qbar, FIND y : Word, read y = x) := by
  eff_intro x
  eff_obtain a ha := can_scalar x.1
  · eff
  eff_obtain p hp := can_packList qbar ComplexCode decodeComplex x.2.1
  · eff_apply can_scalar
  · eff
  eff_obtain t ht := can_packList (qbar × List qbar) (ComplexCode × List ComplexCode)
    (fun y => (decodeComplex y.1, y.2.map decodeComplex)) x.2.2
  · eff_intro z
    eff_obtain b hb := can_scalar z.1
    · eff
    eff_obtain q hq := can_packList qbar ComplexCode decodeComplex z.2
    · eff_apply can_scalar
    · eff
    eff_use (b,q)
    · eff
    exact Prod.ext hb hq
  · eff
  eff_use (a,p,t)
  · eff
  exact Prod.ext ha (Prod.ext hp ht)

section Description
open IntermediateField
variable {K E : IntermediateField ℚ ℂ} [NumberField E] [Algebra K E]
  {S : Scheme.{0}} {D : Atlas S} {U A B : Type}
  [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
  (T : Chart D U A B d w k)

/-- An automorphism is determined by the image of this single labelled generator. -/
theorem galoisKey_injective {α : E} (hα : ℚ⟮α⟯ = ⊤) :
    Function.Injective (fun σ : E ≃ₐ[K] E => inclQbar E (σ α)) := by
  intro σ τ he
  have h := (inclQbar E).injective he
  apply AlgEquiv.ext
  intro x
  have hx : x ∈ ℚ⟮α⟯ := by rw [hα]; trivial
  induction hx using adjoin_induction with
  | mem y hy => obtain rfl := Set.mem_singleton_iff.mp hy; exact h
  | algebraMap y => simp
  | add _ _ _ _ ih jh => rw [map_add, map_add, ih, jh]
  | mul _ _ _ _ ih jh => rw [map_mul, map_mul, ih, jh]
  | inv _ _ ih => rw [map_inv₀, map_inv₀, ih]

def arrowVector (a : Spec (CommRingCat.of E) ⟶ D.R) : List qbar :=
  List.ofFn fun i => inclQbar E (coord T.r a (T.P.val i))

def payload (x : Spec (CommRingCat.of E) ⟶ D.U)
    (a : (E ≃ₐ[K] E) → (Spec (CommRingCat.of E) ⟶ D.R))
    (α : E) {n : ℕ} (e : Fin n ≃ (E ≃ₐ[K] E)) : Packet qbar :=
  (inclQbar E α, List.ofFn (fun i => coord T.u (jointBase E ≫ x) (T.l i)),
    List.ofFn fun i => (inclQbar E (e i α), arrowVector T (a (e i))))

/-- The comparison is with the actual arrows, independently of their ordering. -/
def Records (c : Word) (x : Spec (CommRingCat.of E) ⟶ D.U)
    (a : (E ≃ₐ[K] E) → (Spec (CommRingCat.of E) ⟶ D.R)) : Prop :=
  ∃ (α : E) (_ : ℚ⟮α⟯ = ⊤) (n : ℕ) (e : Fin n ≃ (E ≃ₐ[K] E)),
    read c = payload T x a α e

variable {T} {c : Word} {x y : Spec (CommRingCat.of E) ⟶ D.U}
    {a b : (E ≃ₐ[K] E) → (Spec (CommRingCat.of E) ⟶ D.R)}

theorem Records.field (h : Records T c x a) : E = genField [(read c).1] := by
  obtain ⟨α,hα,n,e,he⟩ := h
  rw [he]
  change E = genField [inclQbar E α]
  rw [genField, show (Subtype.val : qbar → ℂ) '' {y | y ∈ [inclQbar E α]} =
    E.val '' {α} by simp, ← adjoin_map, hα]
  ext y
  exact ⟨fun hy => ⟨⟨y,hy⟩, trivial, rfl⟩, by rintro ⟨z,-,rfl⟩; exact z.2⟩

theorem Records.keys (h : Records T c x a) : ((read c).2.2.map Prod.fst).Nodup := by
  obtain ⟨α,hα,n,e,he⟩ := h
  rw [he]
  simp only [payload, List.map_ofFn, Function.comp_def, List.nodup_ofFn]
  exact (galoisKey_injective (K := K) hα).comp e.injective

theorem Records.unique (h : Records T c x a) (g : Records T c y b)
    (ha : ∀ σ, a σ ≫ D.t = x) (hb : ∀ σ, b σ ≫ D.t = y) : x = y ∧ a = b := by
  obtain ⟨α,hα,n,e,he⟩ := h
  obtain ⟨β,_,m,f,hf⟩ := g
  have eq := he.symm.trans hf
  have hab : α = β := (inclQbar E).injective (congrArg Prod.fst eq)
  subst β
  have hxy : x = y := by
    apply (cancel_epi (jointBase E)).mp
    apply coord_inj T.u
    apply T.source_ext
    exact fun i => congrFun (List.ofFn_injective (congrArg (fun z => z.2.1) eq)) i
  refine ⟨hxy, funext fun σ => ?_⟩
  have hmem : (inclQbar E (σ α), arrowVector T (a σ)) ∈ (payload T y b α f).2.2 := by
    rw [← eq]
    exact List.mem_ofFn.mpr ⟨e.symm σ, by simp⟩
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
  have hσ : f i = σ := galoisKey_injective hα (congrArg Prod.fst hi)
  have hv : arrowVector T (b (f i)) = arrowVector T (a σ) := congrArg Prod.snd hi
  rw [hσ] at hv
  apply T.arrow_ext (by rw [ha, hb, hxy])
  exact fun j => (inclQbar E).injective (congrFun (List.ofFn_injective hv.symm) j)
end Description

section Encoding
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    (T : Chart D U A B d w k)

/-- A specification used only to connect the producer to the independent reader. -/
def Encodes (L : Batch D) (j : Fin L.t) (c : Word) : Prop :=
  letI := L.nf
  letI : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
  Records T c L.x (L.f j).arrow

/-- Compute one row from exactly the information returned by the batch search.
The point is read at the geometric index and the arrows at the twist indices. -/
theorem can_word :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
        (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A],
      INPUT d k : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k) (L : Batch D)
        (z : Spec (CommRingCat.of qbar) ⟶ D.U)
        (_ : letI := L.nf; jointBase L.M ≫ L.x = z),
      getE (coordinates T z) ⟶ₑ Batch.Data T L ⟶ₑ
      INPUT j : Fin L.t, FIND c : Word, Encodes T L j c) := by
  let := enum_algebraic
  eff_intro K _ s D _ U A B _ _ _ _ d k w T L z hz coords data j
  let := L.nf
  let : Algebra K L.M := (IntermediateField.inclusion L.h).toRingHom.toAlgebra
  unfold Batch.Data at data
  eff_obtain α hα := can_nf_primitive L.M
  · eff
  eff_have hv : getE (fun i => arrowVector T ((L.f j).arrow (L.e i)))
  · eff_intro i
    rw [← encodeTwist_val L.e L.r (L.f j) i]
    unfold arrowVector
    eff_change getE (List.ofFn fun u => inclQbar L.M
      (T.rows L.r (encodeTwist L.e L.r (L.f j) i) u))
    eff
  eff_obtain c hc := can_pack (payload T L.x (L.f j).arrow α L.e)
  · unfold payload
    rw [hz]
    eff_change getE (inclQbar L.M α, List.ofFn (coordinates T z),
      List.ofFn fun i => (inclQbar L.M (L.e i α), arrowVector T ((L.f j).arrow (L.e i))))
    eff
  eff_use c
  · eff
  exact ⟨α,hα,L.n,L.e,hc⟩

/-- The dependent row type is finite effectively, even with empty batches. -/
theorem can_row_order :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
        (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (d w k : ℕ) (T : Chart D U A B d w k),
      INPUT m : ℕ, ALL L : Fin m → Batch D,
      (INPUT i, Batch.Data T (L i)) ⟶ₑ
      SOME (n : ℕ) (e : Fin n ≃ Row L), getE n ∧ₑ getE e) := by
  eff_intro K _ s D _ U A B _ _ _ _ d w k T m L data
  eff_have sizes : getE (fun i => (L i).t)
  · eff_intro i
    eff_have batch := data i
    · eff
    unfold Batch.Data at batch
    eff
  eff_apply can_equiv_fin (Row L)
  unfold Row
  eff

/-- Compile the complete output to a flat finite sequence. -/
theorem can_words :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
        (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A],
      INPUT d k : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme),
      INPUT m : ℕ, ALL (L : Fin m → Batch D)
        (x : Fin m → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (_ : ∀ i, Batch.Correct b (x i) (L i)),
      getE (fun i => coordinates T (x i)) ⟶ₑ (INPUT i, Batch.Data T (L i)) ⟶ₑ
      SOME (n : ℕ) (e : Fin n ≃ Row L) (f : Fin n → Word),
        ensureE (∀ i, Encodes T (L (e i).1) (e i).2 (f i)) (getE n ∧ₑ getE f)) := by
  eff_intro K _ s D _ U A B _ _ _ _ d k w T b m L x hL coords data
  eff_obtain n e := can_row_order K s D U A B d w k T m L
  all_goals try eff
  eff_obtain f hf := can_choose_find (Fin n) (fun _ => Word)
    (fun i => Encodes T (L (e i).1) (e i).2)
  · eff
  · eff_intro i
    eff_apply can_word K s D U A B d k w T (L (e i).1) (x (e i).1) (hL _).1 (e i).2
    all_goals eff
  eff_use n
  eff_use e
  eff_use f
  eff_split
  · eff_split <;> eff
  exact hf
end Encoding

section Semantics
variable {K : IntermediateField ℚ ℂ} [NumberField K] {s : List (𝓞 K)}
    {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D] {U A B : Type}
    [CommRing U] [CommRing A] [CommRing B] [Algebra U A] {d w k : ℕ}
    (T : Chart D U A B d w k)
    {F : Target.{v,u} (placeOpen K s).toScheme}
    [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
    (M : Presentation F D) (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)

/-- Interpretation independent of any producer: exactly this anchor and these
Galois transitions of a frame over a finite Galois extension of the base. -/
def Framed (c : Word) (X : Descent D) : Prop :=
  ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E) (h : K ≤ E),
    letI : Algebra K E := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K E ∧ ∃ G : X.datum.Frame (affineMap K E ≫ b),
      Records T c G.anchor G.galoisArrow

/-- Read the word on the original atlas and test incidence up to an actual
isomorphism on the generic fibre. There is no reference to any row or batch. -/
def Denotes (c : Word) (Y : Value F (Over.mk b)) : Prop :=
  ∃ X : Descent D, Framed T b c X ∧
    Nonempty ((restrictionFunctor (D := D) b).obj X ≅ (overFibre M b).obj Y)

variable {T b} {c : Word} {P : Batch D} {j : Fin P.t} {X : Descent D}

omit [NumberField K] in
theorem Encodes.inBatch (h : Encodes T P j c) (g : Framed T b c X) : InBatch b P X j := by
  let := P.nf
  let : Algebra K P.M := (IntermediateField.inclusion P.h).toRingHom.toAlgebra
  obtain ⟨E,hE,le,_,G,hG⟩ := g
  let : Algebra K E := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have eq : E = P.M := hG.field.trans (Records.field h).symm
  subst E
  obtain ⟨hx,ha⟩ := hG.unique h G.galoisArrow_t (P.f j).target
  exact ⟨G,hx,P.f j,congrFun ha,Twist.gauge_refl _⟩

theorem Encodes.realized {z : Spec (CommRingCat.of qbar) ⟶ D.U}
    (h : Encodes T P j c) (hP : Batch.Correct b z P) : ∃ X, Framed T b c X := by
  let := P.nf
  let := P.gal
  let : Algebra K P.M := (IntermediateField.inclusion P.h).toRingHom.toAlgebra
  obtain ⟨V,p,he,hs,δ,G,hx,ha⟩ := hP.exists_frame j
  refine ⟨⟨V,p,δ⟩,P.M,P.nf,P.h,IsGalois.tower_top_of_isGalois ℚ K P.M,G,?_⟩
  change Records T c G.anchor G.galoisArrow
  rw [hx, funext ha]
  exact h

variable {m : ℕ} {L : Fin m → Batch D} {x : Fin m → (Spec (CommRingCat.of qbar) ⟶ D.U)}
    (hL : ∀ i, Batch.Correct b (x i) (L i)) (cat : CategoricalRows b L)

include hL cat in
omit [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)] in
theorem denotes_iff {r : Row L} (h : Encodes T (L r.1) r.2 c) (Y : Value F (Over.mk b)) :
    Denotes T M b c Y ↔ Occurs b L ((overFibre M b).obj Y) r := by
  constructor
  · rintro ⟨X,hX,i⟩
    exact ⟨X,i,h.inBatch hX⟩
  · intro hy
    obtain ⟨X,hX⟩ := h.realized (hL r.1)
    have hx : Occurs b L ((restrictionFunctor (D := D) b).obj X) r :=
      ⟨X,⟨Iso.refl _⟩,h.inBatch hX⟩
    exact ⟨X,hX,(cat.2.2.1 _ _ _ _ hx hy).mpr rfl⟩

include hL cat in
theorem denotes_model_iff {r : Row L} (h : Encodes T (L r.1) r.2 c)
    (Y : Value F (Over.mk b)) :
    Denotes T M b c Y ↔ Nonempty ((restrictStack F b).obj (model M cat r) ≅ Y) :=
  (denotes_iff M hL cat (r := r) h Y).trans (model_generic_iff M cat Y r)

/-- Correctness for a plain list of words. The indices are positions in the list,
so repeated entries would count twice. No hidden table occurs in this assertion. -/
structure ExactList (T : Chart D U A B d w k) (M : Presentation F D)
    (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme) (l : List Word) : Prop where
  distinct : l.Nodup
  sound : ∀ c ∈ l, ∃ Y, Denotes T M b c Y
  complete : ∀ Y, (restrictStack F b).essImage Y ↔ ∃! i, Denotes T M b (l.get i) Y
  separates : ∀ i j Y Z, Denotes T M b (l.get i) Y → Denotes T M b (l.get j) Z →
    (i = j ↔ Nonempty (Y ≅ Z))
  classes : ∃ e : Skeleton (restrictStack F b).EssImageSubcategory ≃ Fin l.length,
    ∀ Y i, e (toSkeleton Y) = i ↔ Denotes T M b (l.get i) Y.obj
  count : l.length = Nat.card (Skeleton (restrictStack F b).EssImageSubcategory)

include hL cat in
theorem exactList_of_equiv {l : List Word} (e : Fin l.length ≃ Row L)
    (h : ∀ i, Encodes T (L (e i).1) (e i).2 (l.get i)) : ExactList T M b l := by
  have hh (i : Fin l.length) (Y : Value F (Over.mk b)) :=
    denotes_iff M hL cat (r := e i) (h i) Y
  have sound (i : Fin l.length) : ∃ Y, Denotes T M b (l.get i) Y :=
    ⟨_,(denotes_model_iff M hL cat (r := e i) (h i) _).mpr ⟨Iso.refl _⟩⟩
  have separates (i j : Fin l.length) (Y Z : Value F (Over.mk b))
      (hy : Denotes T M b (l.get i) Y) (hz : Denotes T M b (l.get j) Z) :
      i = j ↔ Nonempty (Y ≅ Z) :=
    e.injective.eq_iff.symm.trans (same_row_iff M cat ((hh i Y).mp hy) ((hh j Z).mp hz))
  obtain ⟨g,hg⟩ := row_bijection M cat
  refine ⟨List.nodup_iff_injective_get.mpr ?_,?_,?_,separates,⟨g.trans e.symm,?_⟩,
    (Nat.card_eq_of_equiv_fin (g.trans e.symm)).symm⟩
  · intro i j he
    obtain ⟨Y,hY⟩ := sound i
    exact (separates i j Y Y hY (he ▸ hY)).mpr ⟨Iso.refl _⟩
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact sound i
  · intro Y
    rw [occurs_iff_unique M cat Y]
    constructor
    · rintro ⟨r,hr,_⟩
      refine ⟨e.symm r,(hh _ Y).mpr (by rw [e.apply_symm_apply]; exact hr),?_⟩
      intro i hi
      apply e.injective
      rw [e.apply_symm_apply]
      exact (same_row_iff M cat ((hh i Y).mp hi) hr).mpr ⟨Iso.refl _⟩
    · rintro ⟨i,hi,_⟩
      exact ⟨e i,(hh i Y).mp hi,fun r hr =>
        (same_row_iff M cat hr ((hh i Y).mp hi)).mpr ⟨Iso.refl _⟩⟩
  · intro Y i
    rw [hh, ← hg, Equiv.trans_apply, Equiv.symm_apply_eq]

include hL cat in
theorem exactList_of_words {n : ℕ} (e : Fin n ≃ Row L) (f : Fin n → Word)
    (h : ∀ i, Encodes T (L (e i).1) (e i).2 (f i)) : ExactList T M b (List.ofFn f) := by
  let a : Fin (List.ofFn f).length ≃ Fin n := finCongr List.length_ofFn
  apply exactList_of_equiv M hL cat (a.trans e)
  intro i
  have eq : (List.ofFn f).get i = f (a i) := by
    simp [a, List.get_eq_getElem]
    exact congrArg f (Fin.ext rfl)
  rw [eq]
  exact h _
end Semantics

/-- Postprocess the effective data already returned by `can_enumerate_classes`.
No proof of termination or equations are required again at this stage. -/
theorem can_of_classes :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
        (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (F : Target.{v,u} (placeOpen K s).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
        (M : Presentation F D) (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A],
      INPUT d k : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k),
      INPUT a m : ℕ, ALL (z : Fin a → (Spec (CommRingCat.of qbar) ⟶ D.U))
        (g : Fin m ≃ Subtype (OrbitChart.First (D := D) z)) (L : Fin m → Batch D)
        (_ : ∀ i, Batch.Correct b (z (g i).val) (L i)) (_ : CategoricalRows b L),
      getE (fun i => coordinates T (z i)) ⟶ₑ getE (fun i => (g i).val) ⟶ₑ
      (INPUT i, Batch.Data T (L i)) ⟶ₑ FIND l : List Word, ExactList T M b l) := by
  eff_intro K _ s D _ F _ M b U A B _ _ _ _ d k w T a m z g L hL cat coords idx data
  eff_obtain n e f hf (out) := can_words K s D U A B d k w T b m L
    (fun i => z (g i).val) hL
  all_goals try eff
  eff_use List.ofFn f
  · eff
  exact exactList_of_words M hL cat e f hf

/-- Fixed-place search with only a flat list of finite words as effective output. -/
theorem can_enumerate_codes :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT rows : List (List (𝓞 K)), INPUT d w k r : ℕ,
      INPUT v : Fin w → ZeroJoin.Code, INPUT p : Fin d → ZeroJoin.Code,
      INPUT q : Fin k → ZeroJoin.Code, INPUT E : Fin r → MvPolynomial (Fin k) (𝓞 K),
      INPUT unitCode : Fin d → MvPolynomial (Fin k) (𝓞 K), INPUT invCode : Fin d → ZeroJoin.Code,
      ALL (S : Finset (FinPlace K)) (h : Presents S rows)
        (D : Atlas (placeOpen K (products rows)).toScheme)
        (F : Target.{v,u} (placeOpen K (products rows)).toScheme)
        [F.IsStack (Scheme.etaleTopology.over (placeOpen K (products rows)).toScheme)]
        [∀ X : Over (placeOpen K (products rows)).toScheme, IsGroupoid (Value F X)]
        (t : Tests F D) (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
        (T : Chart D U A B d w k),
      letI := coefficients T
      ALL (_ : (fun j => readPoly T.l d (v j)) = T.P.relation)
        (H : OperationEquations T (fun j => MvPolynomial.aeval T.l (unitCode j))
          (fun j => MvPolynomial.aeval T.P.val (readPoly T.l d (invCode j)))
          (fun j => readJoin T.l d (p j))),
      letI : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
      ALL (_ : T.SourceRep (fun j => readPoly T.l d (q j)))
        (_ : Ideal.span (Set.range E) = RingHom.ker (MvPolynomial.aeval (R := 𝓞 K) T.l))
        (_ : PlaceFiber.NormalStepAt D (affineMap K ℂ ≫ h.generic)),
      FIND l : List Word, ExactList T t.present h.generic l) := by
  have run := PlaceClasses.can_enumerate_classes.{u,v}
  eff_intro K _ hK rows d w k r v p q E unitCode invCode S h D F stk grp t U A B _ _ _ _ T
  let := coefficients T
  eff_intro hv H
  let : GroupoidLaws D := t.laws_of_ranges H.ranges.1 H.ranges.2
  eff_intro hq hE progress
  eff_obtain a z m g L result (out) := run K rows d w k r v p q E unitCode invCode
    S h D F t U A B T hv H hq hE progress
  all_goals try eff
  obtain ⟨_,_,_,_,hb,cat,_⟩ := result
  eff_apply can_of_classes K (products rows) D F t.present h.generic U A B d k w T
    a m z g L hb cat
  all_goals eff

/-- The output format can be serialized using the standard natural-number coding. -/
theorem eff_serialize : Eff (@Encodable.encode (List Word) _) :=
  StandardCode.eff_encode

theorem eff_deserialize : Eff (@Encodable.decode (List Word) _) :=
  StandardCode.eff_decode

/-- Decode all coordinates and labels and recover a name of the actual field
from the word alone.  The proof of `Records` is not an effective input. -/
theorem eff_read : Eff read := by
  unfold read
  eff

theorem can_read : Can (INPUT c : Word, getE (read c) ∧ₑ nfData (genField [(read c).1])) := by
  eff_intro c
  eff_have h := eff_read c
  · eff
  eff_split
  · eff
  · eff_use [(read c).1]
    · eff
    · rfl

theorem can_read_records :
    Can (INPUT c : Word, ALL (K E : IntermediateField ℚ ℂ) [NumberField E] [Algebra K E]
      (S : Scheme.{0}) (D : Atlas S) (U A B : Type) [CommRing U] [CommRing A]
      [CommRing B] [Algebra U A] (d w k : ℕ) (T : Chart D U A B d w k)
      (x : Spec (CommRingCat.of E) ⟶ D.U)
      (a : (E ≃ₐ[K] E) → (Spec (CommRingCat.of E) ⟶ D.R)) (_ : Records T c x a),
      getE (read c) ∧ₑ nfData E) := by
  eff_intro c K E _ _ S D U A B _ _ _ _ d w k T x a h
  rw [h.field]
  eff_apply can_read c
  eff

#print axioms eff_serialize
#print axioms eff_deserialize
#print axioms eff_read
#print axioms can_read_records
#print axioms can_pack
#print axioms Records.field
#print axioms Records.keys
#print axioms Records.unique
#print axioms can_word
#print axioms can_words
#print axioms denotes_model_iff
#print axioms exactList_of_words
#print axioms can_of_classes
#print axioms can_enumerate_codes
end
end Positive.Output.PlaceCodes
