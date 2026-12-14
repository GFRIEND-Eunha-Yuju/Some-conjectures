import Q475.Ultra
noncomputable section
open Filter
namespace Q475

abbrev Point (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)
def graph {n : ℕ} (x : Fin n → ℂ) : Point n := (x, fun i => Complex.exp (x i))
def character {n : ℕ} (u : Fin n → ℤ) (y : Fin n → ℂ) : ℂ := ∏ i, y i ^ u i

variable {n : ℕ} (V : Set (Point n))

/-- The coordinate algebra on V, using Laurent monomials on the torus. -/
def coord : Subalgebra ℂ (V → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun i : Fin n => fun p : V => p.val.1 i) ∪
    Set.range (fun i : Fin n => fun p : V => p.val.2 i) ∪
    Set.range (fun u : Fin n → ℤ => fun p : V => character u p.val.2))

def Toric : Prop := ∀ p : V, ∀ i, p.val.2 i ≠ 0

def MultFree : Prop :=
  ∀ u : Fin n → ℤ, u ≠ 0 → ∀ c : ℂ, ∃ p : V, character u p.val.2 ≠ c

/-- Irreducibility as the absence of zero divisors in the coordinate algebra. -/
def Irred : Prop := V.Nonempty ∧ ∀ f g : V → ℂ,
  f ∈ coord V → g ∈ coord V → f ≠ 0 → g ≠ 0 → f * g ≠ 0

/-- Transcendence dimension bound on regular functions. -/
def DimLE (d : ℕ) : Prop :=
  ∀ f : Option (Fin d) → V → ℂ, (∀ i, f i ∈ coord V) →
    ¬ AlgebraicIndependent ℂ f

def DenseGraph (Λ : AddSubgroup (Fin n → ℂ)) : Prop :=
  ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
    ∃ x : Fin n → ℂ, ∃ hx : x ∈ Λ, ∃ hv : graph x ∈ V, f ⟨graph x,hv⟩ ≠ 0

abbrev Hits (Λ : AddSubgroup (Fin n → ℂ)) :=
  {x : Fin n → ℂ // x ∈ Λ ∧ graph x ∈ V}

def hit (Λ : AddSubgroup (Fin n → ℂ)) (a : Hits V Λ) : V := ⟨graph a.val, a.property.2⟩

theorem generic_filter (Λ : AddSubgroup (Fin n → ℂ)) (hir : Irred V)
    (hd : DenseGraph V Λ) :
    ∃ U : Ultrafilter (Hits V Λ), ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0 := by
  classical
  have h1 : (1 : V → ℂ) ≠ 0 := by
    obtain ⟨x,hx⟩ := hir.1
    exact fun e => one_ne_zero (congrFun e (⟨x,hx⟩ : V) : (1:ℂ) = 0)
  let l : Filter (Hits V Λ) :=
    { sets := {s | ∃ f : V → ℂ, f ∈ coord V ∧ f ≠ 0 ∧
          ∀ a : Hits V Λ, f (hit V Λ a) ≠ 0 → a ∈ s}
      univ_sets := ⟨1, one_mem _, h1, fun _ _ => Set.mem_univ _⟩
      sets_of_superset := by
        rintro s t ⟨f,hf,hz,hs⟩ h
        exact ⟨f,hf,hz,fun a ha => h (hs a ha)⟩
      inter_sets := by
        rintro s t ⟨f,hf,hz,hs⟩ ⟨g,hg,hw,ht⟩
        refine ⟨f*g, mul_mem hf hg, hir.2 f g hf hg hz hw, ?_⟩
        intro a ha
        exact ⟨hs a (left_ne_zero_of_mul ha), ht a (right_ne_zero_of_mul ha)⟩ }
  haveI : l.NeBot := by
    refine ⟨fun eq => ?_⟩
    have hem : (∅ : Set (Hits V Λ)) ∈ l := by rw [eq]; exact Filter.mem_bot
    obtain ⟨f,hf,hz,he⟩ := hem
    obtain ⟨x,hx,hv,hn⟩ := hd f hf hz
    exact he ⟨x,hx,hv⟩ hn
  exact ⟨Ultrafilter.of l, fun f hf hz =>
    Ultrafilter.of_le l (show {a | f (hit V Λ a) ≠ 0} ∈ l from
      ⟨f,hf,hz,fun _ h => h⟩)⟩

end Q475

