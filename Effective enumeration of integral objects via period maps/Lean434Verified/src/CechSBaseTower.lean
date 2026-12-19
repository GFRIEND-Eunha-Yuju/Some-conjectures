import IntSBase

open NumberField Q478.External
namespace Bridge434.Cech
noncomputable section
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 350000
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [NumberField K] (s : List (𝓞 K))

def sbaseInclusion : 𝓞 K →+* intSBase s :=
  (algebraMap (𝓞 K) K).codRestrict (intSBase s).toSubring (by
    intro x v _
    exact ⟨1, v.isPrime.one_notMem, x, by simp⟩)

abbrev sbaseAlgebra : Algebra (𝓞 K) (intSBase s) :=
  (sbaseInclusion s).toAlgebra

theorem sbaseTower (L : Type) [Field L] [Algebra K L] :
    letI := sbaseAlgebra s
    IsScalarTower (𝓞 K) (intSBase s) L := by
  letI := sbaseAlgebra s
  constructor
  intro x y z
  change (algebraMap (𝓞 K) K x * (y : K)) • z = x • ((y : K) • z)
  rw [mul_smul, algebraMap_smul]

#print axioms sbaseTower
end
end Bridge434.Cech
