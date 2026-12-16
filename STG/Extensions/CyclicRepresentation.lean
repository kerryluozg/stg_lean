import STG.PeriodicShiftClosure
import Mathlib.Tactic

namespace STG.Extensions

open Matrix

/-!
# Finite Cyclic Group $C_N$ Regular Representation & Centralizer Properties

This extension module builds on top of `STG.PeriodicShiftClosure` to formalize:
1. Properties of powers of the regular representation generator $C$ ($C_N$ cyclic group action).
2. Commutativity and centralizer properties of powers of $C$.
-/

/-- The matrix power $C^k$ satisfies the exponent addition law $C^{a} * C^{b} = C^{a + b}$. -/
theorem cyclicShift_pow_add {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (a b : ℕ) :
    cyclicShift hn K ^ a * cyclicShift hn K ^ b = cyclicShift hn K ^ (a + b) := by
  rw [pow_add]

/-- The generator $C$ commutes with any of its powers $C^k$: $C^k * C = C * C^k$. -/
theorem cyclicShift_comm_pow {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (k : ℕ) :
    cyclicShift hn K ^ k * cyclicShift hn K = cyclicShift hn K * cyclicShift hn K ^ k := by
  exact pow_succ' (cyclicShift hn K) k

/-- Any two powers of $C$ commute with each other: $C^a * C^b = C^b * C^a$. -/
theorem cyclicShift_pow_comm {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (a b : ℕ) :
    cyclicShift hn K ^ a * cyclicShift hn K ^ b = cyclicShift hn K ^ b * cyclicShift hn K ^ a := by
  rw [← pow_add, add_comm, pow_add]

/-- Periodicity / order of $C$ acting via powers modulo $n$: $C^{a + n} = C^a$. -/
theorem cyclicShift_pow_add_n {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (a : ℕ) :
    cyclicShift hn K ^ (a + n) = cyclicShift hn K ^ a := by
  rw [pow_add, cyclicShift_pow_n_eq_one hn K, mul_one]

end STG.Extensions
