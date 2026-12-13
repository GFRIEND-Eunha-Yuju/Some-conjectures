import Mathlib
namespace Smith
open Filter
namespace J
def A (k : ℕ) := 101^(2*k)
def N (k : ℕ) := 10^(10000*k)
def R (k : ℕ) := 10^(9900*k)
def B (k : ℕ) := 10^(6000*k)
def G (k : ℕ) := 10^k
def L (k : ℕ) := 10^(1000*k)
def K (s : ℕ) := 10^s
def W (s k : ℕ) := 10^(3900*k-s)
def V (s k : ℕ) := B k * W s k
def q (s k : ℕ) := 100*k + Nat.log 10 (A k) + 2*s
def Q (s k : ℕ) := 10^(q s k)
def U (s k : ℕ) := Q s k * W s k
def P (h k : ℕ) := 2*A k*h
def C (b s k : ℕ) := 2*A k*b*K s
def D (h b s k : ℕ) := C b s k*h
end J
end Smith
