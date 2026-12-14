import Q472.Plans
import Q472.Lattice.Powers
import Q472.Residual.Compile

/-! Section 3. Compile *all* matchings into one finite search.
The input is a family of actual bases and coefficients.
Zero ratios reject the entire permutation. -/
namespace Q472.Exponential

open Lattice Decision.Solver

variable {K I J V : Type*} [Field K] [_root_.NumberField K] [DecidableEq K]
    [AddCommGroup V]

def liftRatio (x : K) : Kˣ :=
  if h : x = 0 then 1 else Units.mk0 x h

def permitted (indices : List I) (c : I → J → K) (e : I ≃ J) : Bool :=
  indices.all fun i => decide (c i (e i) ≠ 0)

theorem permitted_iff (indices : List I) (c : I → J → K) (e : I ≃ J)
    (hall : ∀ i, i ∈ indices) :
    permitted indices c e = true ↔ ∀ i, c i (e i) ≠ 0 := by
  simp only [permitted, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h i => h i (hall i), fun h i _ => h i⟩

variable (roots : ℕ → Kˣ → List Kˣ)
    (covers : ∀ n : ℕ, 2 ≤ n → ∀ x y : Kˣ, y ^ n = x → y ∈ roots n x)
    (indices : List I) (perms : List (I ≃ J))
    (a : I → Kˣ) (b : J → Kˣ) (c : I → J → K)

def systems (e : I ≃ J) : List (List Constraint) :=
  Powers.systems roots covers indices a (fun i => b (e i)) (fun i => liftRatio (c i (e i)))

def branches : List ((I ≃ J) × List Constraint) :=
  (perms.filter (permitted indices c)).flatMap fun e =>
    (systems roots covers indices a b c e).map fun ws => (e,ws)

theorem mem_branches (e : I ≃ J) (cs : List Constraint) (hall : ∀ i, i ∈ indices) :
    (e,cs) ∈ branches roots covers indices perms a b c ↔
      e ∈ perms ∧ (∀ i, c i (e i) ≠ 0) ∧ cs ∈ systems roots covers indices a b c e := by
  unfold branches
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e', he', hh⟩
    obtain ⟨cs', hcs, heq⟩ := List.mem_map.mp hh
    have he : e' = e := congrArg Prod.fst heq
    have hs : cs' = cs := congrArg Prod.snd heq
    subst e'
    subst cs'
    obtain ⟨hm,hp⟩ := List.mem_filter.mp he'
    exact ⟨hm,(permitted_iff indices c e hall).mp hp,hcs⟩
  · rintro ⟨he,hp,hcs⟩
    exact ⟨e,List.mem_filter.mpr ⟨he,(permitted_iff indices c e hall).mpr hp⟩,
      List.mem_map.mpr ⟨cs,hcs,rfl⟩⟩

theorem powers_iff (e : I ≃ J) (hall : ∀ i, i ∈ indices)
    (hinf : ∃ i, ∀ n : ℕ, 0 < n → a i ^ n ≠ 1)
    (hc : ∀ i, c i (e i) ≠ 0) (n m : ℕ) :
    (∃ ws ∈ systems roots covers indices a b c e, ∀ w ∈ ws, w.Holds n m) ↔
      ∀ i, (a i : K) ^ n = (b (e i) : K) ^ m * c i (e i) := by
  unfold systems
  rw [Powers.systems_iff roots covers indices a _ _ hall hinf]
  refine forall_congr' fun i => ?_
  rw [zpow_natCast, zpow_natCast, ← Units.val_inj]
  simp [liftRatio, hc i, mul_comm]

variable (p : I → J → List V) (q : J → List V)
    (fs : I → List (V →+ ℚ))

def residual (e : I ≃ J) (s : Lattice.Line) : List (List ℤ) :=
  Residual.Compile.equations indices (fun i => p i (e i)) (fun i => q (e i))
    fs s.a s.b s.c s.d

def vectorTest (e : I ≃ J) (n m : ℤ) : Prop :=
  ∀ i, Residual.Vector.eval (p i (e i)) n = Residual.Vector.eval (q (e i)) m

def makePlan (bound : ℕ) : Plan :=
  Plans.plan bound 0 0 (branches roots covers indices perms a b c)
    Prod.snd (fun z => residual indices p q fs z.1)

def matched (n m : ℕ) : Prop :=
  ∃ e : I ≃ J, (∀ i, (a i : K) ^ n = (b (e i) : K) ^ m * c i (e i)) ∧
    vectorTest p q e n m

theorem lines_iff (bound : ℕ) (hall : ∀ i, i ∈ indices) (hperm : ∀ e, e ∈ perms)
    (hinf : ∃ i, ∀ n : ℕ, 0 < n → a i ^ n ≠ 1)
    (hfs : ∀ e : I ≃ J, Residual.Compile.Separates
      (fun i => p i (e i)) (fun i => q (e i)) fs) (n m : ℕ) :
    (∃ l ∈ (makePlan roots covers indices perms a b c p q fs bound).lines,
      ∃ t : ℤ, l.a + l.b*t = n ∧ l.c + l.d*t = m ∧
        ∀ r ∈ l.equations, horner r t = 0) ↔ matched a b c p q n m := by
  have each (e : I ≃ J) (ws : List Constraint)
      (hs : ws ∈ systems roots covers indices a b c e) :=
    Lattice.Decision.compile_iff ws (residual indices p q fs e) (vectorTest p q e)
      (Powers.systems_nontrivial roots covers indices a (fun i => b (e i))
        (fun i => liftRatio (c i (e i))) hall hinf ws hs)
      (fun s _ t => Residual.Compile.equations_iff indices _ _ _ s.a s.b s.c s.d t hall (hfs e))
      n m
  constructor
  · rintro ⟨l,hl,t,hn,hm,hp⟩
    unfold makePlan Plans.plan at hl
    obtain ⟨⟨e,ws⟩,hb,hl'⟩ := List.mem_flatMap.mp hl
    obtain ⟨_,hc,hs⟩ := (mem_branches roots covers indices perms a b c e ws hall).mp hb
    obtain ⟨hw,hv⟩ := (each e ws hs).mp ⟨l,hl',t,hn,hm,hp⟩
    exact ⟨e,(powers_iff roots covers indices a b c e hall hinf hc n m).mp ⟨ws,hs,hw⟩,hv⟩
  · rintro ⟨e,he,hv⟩
    have hc (i : I) : c i (e i) ≠ 0 := by
      intro hz
      have hne := pow_ne_zero n (a i).ne_zero
      exact hne ((he i).trans (by rw [hz,mul_zero]))
    obtain ⟨ws,hs,hw⟩ := (powers_iff roots covers indices a b c e hall hinf hc n m).mpr he
    obtain ⟨l,hl,t,hn,hm,hp⟩ := (each e ws hs).mpr ⟨hw,hv⟩
    have hb := (mem_branches roots covers indices perms a b c e ws hall).mpr ⟨hperm e,hc,hs⟩
    refine ⟨l,?_,t,hn,hm,hp⟩
    unfold makePlan Plans.plan
    exact List.mem_flatMap.mpr ⟨(e,ws),hb,hl⟩

theorem makePlan_valid (bound : ℕ) (hall : ∀ i, i ∈ indices) (hperm : ∀ e, e ∈ perms)
    (hinf : ∃ i, ∀ n : ℕ, 0 < n → a i ^ n ≠ 1)
    (hfs : ∀ e : I ≃ J, Residual.Compile.Separates
      (fun i => p i (e i)) (fun i => q (e i)) fs)
    (test : ℕ → ℕ → Bool)
    (back : ∀ n m, matched a b c p q n m → test n m = true)
    (tail : ∀ n m, bound < max n m → test n m = true → matched a b c p q n m) :
    Valid test (makePlan roots covers indices perms a b c p q fs bound) := by
  have eq := lines_iff roots covers indices perms a b c p q fs bound hall hperm hinf hfs
  constructor
  · intro n h
    simp [makePlan, Plans.plan] at h
  · intro m h
    simp [makePlan, Plans.plan] at h
  · intro s hs t ht
    apply back
    exact (eq _ _).mp ⟨s,hs,t,(Int.toNat_of_nonneg ht.1).symm,
      (Int.toNat_of_nonneg ht.2.1).symm,ht.2.2⟩
  · intro n m h hmax _ _
    apply (eq n m).mpr
    apply tail n m _ h
    simpa [makePlan, Plans.plan, Plans.square, Nat.succ_le_iff] using hmax

end Q472.Exponential

