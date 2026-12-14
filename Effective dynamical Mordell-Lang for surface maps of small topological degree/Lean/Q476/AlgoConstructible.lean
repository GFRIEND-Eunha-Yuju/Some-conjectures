import Q476.AlgoEquations

/-! Finite Boolean combinations of polynomial conditions over a field.
All decisions use just a decision procedure for simultaneous zeros over that field. -/

namespace Q476.Algo

variable {σ τ : Type} {K : Type*}

namespace PolyExpr

def reindex (e : σ → τ) : PolyExpr σ K → PolyExpr τ K
  | .const a => .const a
  | .var i => .var (e i)
  | .add p q => .add (reindex e p) (reindex e q)
  | .mul p q => .mul (reindex e p) (reindex e q)
  | .pow p n => .pow (reindex e p) n

theorem value_reindex [CommSemiring K] (e : σ → τ) (p : PolyExpr σ K) (x : τ → K) :
    (reindex e p).value x = p.value (fun i => x (e i)) := by
  induction p <;> simp [reindex, value, *]

end PolyExpr

structure Clause (σ : Type) (K : Type*) where
  zeros : List (PolyExpr σ K)
  nonzeros : List (PolyExpr σ K)

abbrev DNF (σ : Type) (K : Type*) := List (Clause σ K)

variable [Field K]

namespace Clause

def Holds (c : Clause σ K) (x : σ → K) : Prop :=
  (∀ p ∈ c.zeros, p.value x = 0) ∧ ∀ p ∈ c.nonzeros, p.value x ≠ 0

def rename (e : σ → τ) (c : Clause σ K) : Clause τ K :=
  ⟨c.zeros.map (PolyExpr.reindex e), c.nonzeros.map (PolyExpr.reindex e)⟩

theorem holds_rename (e : σ → τ) (c : Clause σ K) (x : τ → K) :
    Holds (rename e c) x ↔ Holds c (fun i => x (e i)) := by
  simp [Holds, rename, PolyExpr.value_reindex]

def combine (c b : Clause σ K) : Clause σ K :=
  ⟨c.zeros ++ b.zeros, c.nonzeros ++ b.nonzeros⟩

theorem holds_combine (c b : Clause σ K) (x : σ → K) :
    Holds (combine c b) x ↔ Holds c x ∧ Holds b x := by
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨⟨fun p hp => hz p (List.mem_append.mpr (.inl hp)),
      fun p hp => hn p (List.mem_append.mpr (.inl hp))⟩,
      ⟨fun p hp => hz p (List.mem_append.mpr (.inr hp)),
      fun p hp => hn p (List.mem_append.mpr (.inr hp))⟩⟩
  · rintro ⟨⟨cz, cn⟩, ⟨bz, bn⟩⟩
    exact ⟨fun p hp => (List.mem_append.mp hp).elim (cz p) (bz p),
      fun p hp => (List.mem_append.mp hp).elim (cn p) (bn p)⟩

private def product : List (PolyExpr σ K) → PolyExpr σ K
  | [] => .const 1
  | p :: ps => .mul p (product ps)

private theorem product_ne_zero (ps : List (PolyExpr σ K)) (x : σ → K) :
    (product ps).value x ≠ 0 ↔ ∀ p ∈ ps, p.value x ≠ 0 := by
  induction ps with
  | nil => simp [product, PolyExpr.value]
  | cons p ps ih =>
    rw [product, PolyExpr.value, mul_ne_zero_iff, ih]
    simp

/-- The extra coordinate at none inverts the product of the inequations.
An empty product is one, so this also covers systems with no inequations. -/
def rabinowitsch (c : Clause σ K) : List (PolyExpr (Option σ) K) :=
  (.add (.mul (.var none) (PolyExpr.reindex some (product c.nonzeros))) (.const (-1))) ::
    c.zeros.map (PolyExpr.reindex some)

private theorem rabinowitsch_value (c : Clause σ K) (y : Option σ → K) :
    (∀ p ∈ rabinowitsch c, p.value y = 0) ↔
      y none * (product c.nonzeros).value (fun i => y (some i)) = 1 ∧
      ∀ p ∈ c.zeros, p.value (fun i => y (some i)) = 0 := by
  simp [rabinowitsch, PolyExpr.value, PolyExpr.value_reindex, ← sub_eq_add_neg, sub_eq_zero]

theorem rabinowitsch_iff (c : Clause σ K) :
    (∃ y : Option σ → K, ∀ p ∈ rabinowitsch c, p.value y = 0) ↔
      ∃ x : σ → K, Holds c x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hinv, hz⟩ := (rabinowitsch_value c y).mp hy
    refine ⟨fun i => y (some i), hz, (product_ne_zero c.nonzeros _).mp ?_⟩
    intro h
    rw [h, mul_zero] at hinv
    exact zero_ne_one hinv
  · rintro ⟨x, hz, hn⟩
    refine ⟨fun i => match i with
      | none => ((product c.nonzeros).value x)⁻¹
      | some j => x j, ?_⟩
    apply (rabinowitsch_value c _).mpr
    exact ⟨inv_mul_cancel₀ ((product_ne_zero c.nonzeros x).mpr hn), hz⟩

end Clause

namespace DNF

def Holds (F : DNF σ K) (x : σ → K) : Prop :=
  ∃ c ∈ F, Clause.Holds c x

def rename (e : σ → τ) (F : DNF σ K) : DNF τ K :=
  F.map (Clause.rename e)

theorem holds_rename (e : σ → τ) (F : DNF σ K) (x : τ → K) :
    Holds (rename e F) x ↔ Holds F (fun i => x (e i)) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    exact ⟨b, hb, (Clause.holds_rename e b x).mp h⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨Clause.rename e c, List.mem_map.mpr ⟨c, hc, rfl⟩, (Clause.holds_rename e c x).mpr h⟩

theorem holds_append (F G : DNF σ K) (x : σ → K) :
    Holds (F ++ G) x ↔ Holds F x ∨ Holds G x := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact (List.mem_append.mp hc).imp (fun hm => ⟨c, hm, h⟩) (fun hm => ⟨c, hm, h⟩)
  · rintro (⟨c, hc, h⟩ | ⟨c, hc, h⟩)
    · exact ⟨c, List.mem_append.mpr (.inl hc), h⟩
    · exact ⟨c, List.mem_append.mpr (.inr hc), h⟩

def inter (F G : DNF σ K) : DNF σ K :=
  F.flatMap fun c => G.map (Clause.combine c)

theorem holds_inter (F G : DNF σ K) (x : σ → K) :
    Holds (inter F G) x ↔ Holds F x ∧ Holds G x := by
  constructor
  · rintro ⟨a, ha, h⟩
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hm
    obtain ⟨h₁, h₂⟩ := (Clause.holds_combine c b x).mp h
    exact ⟨⟨c, hc, h₁⟩, ⟨b, hb, h₂⟩⟩
  · rintro ⟨⟨c, hc, h₁⟩, ⟨b, hb, h₂⟩⟩
    exact ⟨Clause.combine c b,
      List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨b, hb, rfl⟩⟩,
      (Clause.holds_combine c b x).mpr ⟨h₁, h₂⟩⟩

def negateClause (c : Clause σ K) : DNF σ K :=
  c.zeros.map (fun p => ⟨[], [p]⟩) ++ c.nonzeros.map (fun p => ⟨[p], []⟩)

private theorem holds_map (ps : List (PolyExpr σ K)) (f : PolyExpr σ K → Clause σ K)
    (x : σ → K) :
    Holds (ps.map f) x ↔ ∃ p ∈ ps, Clause.Holds (f p) x := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact ⟨p, hp, h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨f p, List.mem_map.mpr ⟨p, hp, rfl⟩, h⟩

theorem holds_negateClause (c : Clause σ K) (x : σ → K) :
    Holds (negateClause c) x ↔ ¬ Clause.Holds c x := by
  rw [negateClause, holds_append, holds_map, holds_map]
  unfold Clause.Holds
  rw [not_and_or]
  simp [not_forall]

def compl : DNF σ K → DNF σ K
  | [] => [⟨[], []⟩]
  | c :: F => inter (negateClause c) (compl F)

theorem holds_compl (F : DNF σ K) (x : σ → K) :
    Holds (compl F) x ↔ ¬ Holds F x := by
  induction F with
  | nil => simp [compl, Holds, Clause.Holds]
  | cons c F ih =>
    rw [compl, holds_inter, holds_negateClause, ih]
    have hcons : Holds (c :: F) x ↔ Clause.Holds c x ∨ Holds F x := by
      simp [Holds]
    rw [hcons, not_or]

end DNF

variable (zeroSystem : ∀ {ι : Type} [Fintype ι] [DecidableEq ι],
  List (PolyExpr ι K) → Bool)
variable [Fintype σ] [DecidableEq σ]

def Clause.sat (c : Clause σ K) : Bool :=
  zeroSystem (Clause.rabinowitsch c)

def DNF.sat (F : DNF σ K) : Bool :=
  F.any (Clause.sat (@zeroSystem))

def DNF.subset (F G : DNF σ K) : Bool :=
  !(DNF.sat (@zeroSystem) (DNF.inter F (DNF.compl G)))

variable (correct : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ps : List (PolyExpr ι K)),
  zeroSystem ps = true ↔ ∃ x : ι → K, ∀ p ∈ ps, p.value x = 0)

include correct

theorem Clause.sat_iff (c : Clause σ K) :
    Clause.sat (@zeroSystem) c = true ↔ ∃ x : σ → K, Clause.Holds c x :=
  (correct (Clause.rabinowitsch c)).trans (Clause.rabinowitsch_iff c)

theorem DNF.sat_iff (F : DNF σ K) :
    DNF.sat (@zeroSystem) F = true ↔ ∃ x : σ → K, DNF.Holds F x := by
  rw [DNF.sat, List.any_eq_true]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨x, hx⟩ := (Clause.sat_iff (@zeroSystem) (@correct) c).mp h
    exact ⟨x, c, hc, hx⟩
  · rintro ⟨x, c, hc, hx⟩
    exact ⟨c, hc, (Clause.sat_iff (@zeroSystem) (@correct) c).mpr ⟨x, hx⟩⟩

theorem DNF.subset_iff (F G : DNF σ K) :
    DNF.subset (@zeroSystem) F G = true ↔ ∀ x : σ → K, DNF.Holds F x → DNF.Holds G x := by
  have hnot (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  rw [DNF.subset, hnot, DNF.sat_iff (@zeroSystem) (@correct)]
  constructor
  · intro he x hf
    by_contra hg
    exact he ⟨x, (DNF.holds_inter F (DNF.compl G) x).mpr ⟨hf, (DNF.holds_compl G x).mpr hg⟩⟩
  · rintro h ⟨x, hx⟩
    obtain ⟨hf, hn⟩ := (DNF.holds_inter F (DNF.compl G) x).mp hx
    exact (DNF.holds_compl G x).mp hn (h x hf)

end Q476.Algo
