import Q472.FieldModel.Spectrum

namespace Q472.Enumeration

variable {I J : Type*} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [Encodable I] [Encodable J]

def items (I : Type*) [Fintype I] [Encodable I] : List I :=
  letI := LinearOrder.lift' (Encodable.encode : I → ℕ) Encodable.encode_injective
  Finset.univ.sort (· ≤ ·)

omit [DecidableEq I] in
theorem mem_items (i : I) : i ∈ items I := by
  letI := LinearOrder.lift' (Encodable.encode : I → ℕ) Encodable.encode_injective
  exact (Finset.mem_sort _).mpr (Finset.mem_univ _)

def key (f : I ≃ J) : ℕ := Encodable.encode ((items I).map f)

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem key_injective : Function.Injective (key (I := I) (J := J)) := by
  intro f g h
  have he : (items I).map f = (items I).map g := Encodable.encode_injective h
  exact Equiv.ext (fun i => List.map_inj_left.mp he i (mem_items i))

def permutations (I J : Type*) [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    [Encodable I] [Encodable J] : List (I ≃ J) :=
  letI := LinearOrder.lift' (key (I := I) (J := J)) key_injective
  Finset.univ.sort (· ≤ ·)

theorem mem_permutations (e : I ≃ J) : e ∈ permutations I J := by
  letI := LinearOrder.lift' (key (I := I) (J := J)) key_injective
  exact (Finset.mem_sort _).mpr (Finset.mem_univ _)

end Q472.Enumeration
