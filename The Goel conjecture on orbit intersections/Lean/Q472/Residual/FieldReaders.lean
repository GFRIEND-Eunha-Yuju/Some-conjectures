import Q472.FieldModel.Spectrum
import Q472.FullMatch

/-!
The joint field model stores each element as rational power-basis
coordinates. Reading these coordinates is executable. Its additivity
follows from the uniqueness of the normal form in the quotient field.
All matchings and all pairs use the same list of projections.
-/

namespace Q472.Residual.FieldReaders

open Q472.FieldModel

section CarrierCoordinates

variable {p : List ℚ} {n : ℕ} {hd : (Lists.poly p).natDegree = n}
    [Fact (Irreducible (Lists.poly p))]

theorem data_add (x y : Carrier p n hd) :
    (x + y).data = x.data + y.data := by
  apply (Normal.bijective p n hd).injective
  calc
    _ = Normal.value p x.data + Normal.value p y.data := Carrier.value_add p n hd x y
    _ = Normal.value p (x.data + y.data) := by
      simp only [Normal.value_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem data_zero : (0 : Carrier p n hd).data = 0 := by
  apply (Normal.bijective p n hd).injective
  calc
    _ = 0 := Carrier.value_zero p n hd
    _ = Normal.value p (0 : Fin n → ℚ) := by simp [Normal.value_eq_sum]

end CarrierCoordinates

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

/-- A row coordinate followed by a power-basis coordinate. -/
def coordinate (l : Fin d) (k : Fin (Model.dimension A B)) :
    (Fin d → Spectrum.Scalars A B) →+ ℚ where
  toFun v := (v l).data k
  map_zero' := by
    change (0 : Spectrum.Scalars A B).data k = 0
    exact congrFun (data_zero (hd := Model.degree A B)) k
  map_add' x y := by
    change (x l + y l).data k = (x l).data k + (y l).data k
    exact congrFun (data_add (x l) (y l)) k

def readers : List ((Fin d → Spectrum.Scalars A B) →+ ℚ) :=
  (List.ofFn (fun l : Fin d => l)).flatMap fun l =>
    List.ofFn (fun k : Fin (Model.dimension A B) => coordinate A B l k)

theorem mem_readers (l : Fin d) (k : Fin (Model.dimension A B)) :
    coordinate A B l k ∈ readers A B := by
  unfold readers
  exact List.mem_flatMap.mpr
    ⟨l, List.mem_ofFn.mpr ⟨l, rfl⟩, List.mem_ofFn.mpr ⟨k, rfl⟩⟩

theorem eq_iff (x y : Fin d → Spectrum.Scalars A B) :
    (∀ f ∈ readers A B, f x = f y) ↔ x = y := by
  constructor
  · intro h
    funext l
    apply (Carrier.coordinates _ _ (Model.degree A B)).injective
    funext k
    exact h _ (mem_readers A B l k)
  · intro h f _
    exact congrArg f h

variable {I J : Type*}

def fs (_ : I) : List ((Fin d → Spectrum.Scalars A B) →+ ℚ) := readers A B

theorem separates (u v : I → List (Fin d → Spectrum.Scalars A B)) :
    Compile.Separates u v (fs A B) := by
  intro i n m
  exact eq_iff A B (Vector.eval (u i) n) (Vector.eval (v i) m)

/-- The reader condition in FullMatch.valid for arbitrary scalar ratios
and vector coefficient lists, simultaneously for every bijection. -/
theorem hfs (c : I → J → Spectrum.Scalars A B)
    (u : I → List (Fin d → Spectrum.Scalars A B))
    (v : J → List (Fin d → Spectrum.Scalars A B)) :
    ∀ e : I ≃ J, Compile.Separates
      (fun i => FullMatch.scaled c u i (e i)) (fun i => v (e i)) (fs A B) :=
  fun e => separates A B _ _

end Q472.Residual.FieldReaders
