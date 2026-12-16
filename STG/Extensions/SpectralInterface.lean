import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace STG.Extensions

open Matrix

/-- Bilateral diagonalization certificate for a finite-dimensional operator $A$
over an arbitrary commutative ring $K$, without requiring analytic inner products. -/
structure BilateralDiagonalizable {n : ℕ} {K : Type*} [CommRing K]
    (A P P_inv : Matrix (Fin n) (Fin n) K) (ev : Fin n → K) : Prop where
  left_inv : P_inv * P = 1
  right_inv : P * P_inv = 1
  diag_eq : P_inv * A * P = diagonal ev

/-- Operator reconstruction from its bilateral eigenbasis: $P \operatorname{diag}(\lambda) P^{-1} = A$. -/
theorem BilateralDiagonalizable.reconstruct_op {n : ℕ} {K : Type*} [CommRing K]
    {A P P_inv : Matrix (Fin n) (Fin n) K} {ev : Fin n → K}
    (h : BilateralDiagonalizable A P P_inv ev) :
    P * diagonal ev * P_inv = A := by
  calc
    P * diagonal ev * P_inv
        = P * (P_inv * A * P) * P_inv := by rw [← h.diag_eq]
    _ = (P * P_inv) * A * (P * P_inv) := by simp only [Matrix.mul_assoc]
    _ = 1 * A * 1 := by rw [h.right_inv]
    _ = A := by simp

/-- Power diagonalization: $P^{-1} A^k P = \operatorname{diag}(\lambda)^k$ for all $k \in \mathbb{N}$. -/
theorem BilateralDiagonalizable.pow_diag {n : ℕ} {K : Type*} [CommRing K]
    {A P P_inv : Matrix (Fin n) (Fin n) K} {ev : Fin n → K}
    (h : BilateralDiagonalizable A P P_inv ev) (k : ℕ) :
    P_inv * A ^ k * P = diagonal ev ^ k := by
  induction k with
  | zero =>
    simp [pow_zero, h.left_inv]
  | succ k ih =>
    calc
      P_inv * A ^ (k + 1) * P
          = P_inv * (A ^ k * A) * P := by rw [pow_succ]
      _ = (P_inv * A ^ k * 1) * (A * P) := by simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = (P_inv * A ^ k * (P * P_inv)) * (A * P) := by rw [h.right_inv]
      _ = (P_inv * A ^ k * P) * (P_inv * A * P) := by simp only [Matrix.mul_assoc]
      _ = diagonal ev ^ k * diagonal ev := by rw [ih, h.diag_eq]
      _ = diagonal ev ^ (k + 1) := by rw [← pow_succ]

/-- Commutativity of any two operators sharing the same bilateral eigenbasis: $AB = BA$. -/
theorem BilateralDiagonalizable.comm_of_same_basis {n : ℕ} {K : Type*} [CommRing K]
    {A B P P_inv : Matrix (Fin n) (Fin n) K} {evA evB : Fin n → K}
    (hA : BilateralDiagonalizable A P P_inv evA)
    (hB : BilateralDiagonalizable B P P_inv evB) :
    A * B = B * A := by
  have hdiag : diagonal evA * diagonal evB = diagonal evB * diagonal evA := by
    ext i j
    simp [Matrix.mul_apply, diagonal_apply, mul_comm]
  calc
    A * B = (P * diagonal evA * P_inv) * (P * diagonal evB * P_inv) := by
              rw [hA.reconstruct_op, hB.reconstruct_op]
    _ = P * (diagonal evA * (P_inv * P) * diagonal evB) * P_inv := by
              simp only [Matrix.mul_assoc]
    _ = P * (diagonal evA * 1 * diagonal evB) * P_inv := by
              rw [hA.left_inv]
    _ = P * (diagonal evA * diagonal evB) * P_inv := by
              simp only [Matrix.mul_one]
    _ = P * (diagonal evB * diagonal evA) * P_inv := by
              rw [hdiag]
    _ = P * (diagonal evB * 1 * diagonal evA) * P_inv := by
              simp only [Matrix.mul_one]
    _ = P * (diagonal evB * (P_inv * P) * diagonal evA) * P_inv := by
              rw [hA.left_inv]
    _ = (P * diagonal evB * P_inv) * (P * diagonal evA * P_inv) := by
              simp only [Matrix.mul_assoc]
    _ = B * A := by
              rw [← hA.reconstruct_op, ← hB.reconstruct_op]

/-- Unitary diagonalization specialization where $P_{\mathrm{inv}} = P^*$. -/
structure UnitaryDiagonalizable {n : ℕ} {K : Type*} [CommRing K] [Star K]
    (A P : Matrix (Fin n) (Fin n) K) (ev : Fin n → K) : Prop where
  left_unitary : star P * P = 1
  right_unitary : P * star P = 1
  diag_eq : star P * A * P = diagonal ev

theorem UnitaryDiagonalizable.toBilateral {n : ℕ} {K : Type*} [CommRing K] [Star K]
    {A P : Matrix (Fin n) (Fin n) K} {ev : Fin n → K}
    (h : UnitaryDiagonalizable A P ev) :
    BilateralDiagonalizable A P (star P) ev where
  left_inv := h.left_unitary
  right_inv := h.right_unitary
  diag_eq := h.diag_eq

end STG.Extensions
