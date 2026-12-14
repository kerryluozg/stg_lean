import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Involution Inverse (Tier A — Module 5)

在任意域 `K` 上形式化证明 `M = E - P`（`P² = I`、`E * P = E`、`P * E = E`）的显式逆定理：
`[(E - P)⁻¹]ᵢⱼ = (n - 1)⁻¹ - Pᵢⱼ`，并导出任意对合置换矩阵的直接推论。
-/

/-- `n × n` 全 1 矩阵 `E`。 -/
def allOnes (n : ℕ) (K : Type*) [One K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun _ _ => 1

/-- 核心引理：`E * E = n • E`。 -/
lemma allOnes_mul_allOnes (n : ℕ) (K : Type*) [CommSemiring K] :
    allOnes n K * allOnes n K = (n : K) • allOnes n K := by
  ext i j
  simp [allOnes, Matrix.mul_apply]

/-- 右逆验证：`(E - P) * ((n - 1)⁻¹ • E - P) = 1`。 -/
theorem involution_sub_mul_right {n : ℕ} {K : Type*} [Field K]
    (P : Matrix (Fin n) (Fin n) K)
    (hP2 : P * P = 1)
    (hEP : allOnes n K * P = allOnes n K)
    (hPE : P * allOnes n K = allOnes n K)
    (hn : (n : K) - 1 ≠ 0) :
    (allOnes n K - P) * (((n : K) - 1)⁻¹ • allOnes n K - P) = 1 := by
  have hcoeff : ((n : K) - 1)⁻¹ * (n : K) - 1 - ((n : K) - 1)⁻¹ = 0 := by
    field_simp [hn]
    ring
  calc
    (allOnes n K - P) * (((n : K) - 1)⁻¹ • allOnes n K - P)
        = ((n : K) - 1)⁻¹ • (allOnes n K * allOnes n K)
            - allOnes n K * P
            - ((n : K) - 1)⁻¹ • (P * allOnes n K)
            + P * P := by
          simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul]
          abel
    _ = ((n : K) - 1)⁻¹ • ((n : K) • allOnes n K)
            - allOnes n K
            - ((n : K) - 1)⁻¹ • allOnes n K
            + 1 := by
          rw [allOnes_mul_allOnes, hEP, hPE, hP2]
    _ = (((n : K) - 1)⁻¹ * (n : K) - 1 - ((n : K) - 1)⁻¹) • allOnes n K + 1 := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = 0 • allOnes n K + 1 := by rw [hcoeff]
    _ = 1 := by simp

/-- 左逆验证：`((n - 1)⁻¹ • E - P) * (E - P) = 1`。 -/
theorem involution_sub_mul_left {n : ℕ} {K : Type*} [Field K]
    (P : Matrix (Fin n) (Fin n) K)
    (hP2 : P * P = 1)
    (hEP : allOnes n K * P = allOnes n K)
    (hPE : P * allOnes n K = allOnes n K)
    (hn : (n : K) - 1 ≠ 0) :
    (((n : K) - 1)⁻¹ • allOnes n K - P) * (allOnes n K - P) = 1 := by
  have hcoeff : ((n : K) - 1)⁻¹ * (n : K) - ((n : K) - 1)⁻¹ - 1 = 0 := by
    field_simp [hn]
    ring
  calc
    (((n : K) - 1)⁻¹ • allOnes n K - P) * (allOnes n K - P)
        = ((n : K) - 1)⁻¹ • (allOnes n K * allOnes n K)
            - ((n : K) - 1)⁻¹ • (allOnes n K * P)
            - P * allOnes n K
            + P * P := by
          simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul]
          abel
    _ = ((n : K) - 1)⁻¹ • ((n : K) • allOnes n K)
            - ((n : K) - 1)⁻¹ • allOnes n K
            - allOnes n K
            + 1 := by
          rw [allOnes_mul_allOnes, hEP, hPE, hP2]
    _ = (((n : K) - 1)⁻¹ * (n : K) - ((n : K) - 1)⁻¹ - 1) • allOnes n K + 1 := by
          ext i j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = 0 • allOnes n K + 1 := by rw [hcoeff]
    _ = 1 := by simp

/-- 主定理（矩阵形式）：`(E - P)⁻¹ = (n - 1)⁻¹ • E - P`。 -/
theorem involution_sub_inv {n : ℕ} {K : Type*} [Field K]
    (P : Matrix (Fin n) (Fin n) K)
    (hP2 : P * P = 1)
    (hEP : allOnes n K * P = allOnes n K)
    (hPE : P * allOnes n K = allOnes n K)
    (hn : (n : K) - 1 ≠ 0) :
    (allOnes n K - P)⁻¹ = ((n : K) - 1)⁻¹ • allOnes n K - P :=
  Matrix.inv_eq_right_inv (involution_sub_mul_right P hP2 hEP hPE hn)

/-- 主定理（逐元形式）：`[(E - P)⁻¹]ᵢⱼ = (n - 1)⁻¹ - Pᵢⱼ`。 -/
theorem involution_sub_inv_apply {n : ℕ} {K : Type*} [Field K]
    (P : Matrix (Fin n) (Fin n) K)
    (hP2 : P * P = 1)
    (hEP : allOnes n K * P = allOnes n K)
    (hPE : P * allOnes n K = allOnes n K)
    (hn : (n : K) - 1 ≠ 0) (i j : Fin n) :
    (allOnes n K - P)⁻¹ i j = ((n : K) - 1)⁻¹ - P i j := by
  rw [involution_sub_inv P hP2 hEP hPE hn]
  simp [allOnes]

/-- 推论：对任意对合置换 `σ : Equiv.Perm (Fin n)`（`σ (σ i) = i`），显式逆无条件成立。 -/
theorem perm_involution_sub_inv_apply {n : ℕ} {K : Type*} [Field K]
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, σ (σ i) = i)
    (hn : (n : K) - 1 ≠ 0) (i j : Fin n) :
    let P : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if σ a = b then 1 else 0
    (allOnes n K - P)⁻¹ i j = ((n : K) - 1)⁻¹ - P i j := by
  intro P
  have hP2 : P * P = 1 := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ a)]
    · simp [hσ a]
    · intro k _ hka
      simp [Ne.symm hka]
    · intro h
      exact absurd (Finset.mem_univ (σ a)) h
  have hEP : allOnes n K * P = allOnes n K := by
    ext a b
    simp only [allOnes, P, Matrix.mul_apply, Matrix.of_apply, one_mul]
    rw [Finset.sum_eq_single (σ b)]
    · simp [hσ b]
    · intro k _ hkb
      have hne : σ k ≠ b := by
        intro h
        apply hkb
        rw [← h, hσ k]
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ (σ b)) h
  have hPE : P * allOnes n K = allOnes n K := by
    ext a b
    simp only [allOnes, P, Matrix.mul_apply, Matrix.of_apply, mul_one]
    rw [Finset.sum_eq_single (σ a)]
    · simp
    · intro k _ hka
      simp [Ne.symm hka]
    · intro h
      exact absurd (Finset.mem_univ (σ a)) h
  exact involution_sub_inv_apply P hP2 hEP hPE hn i j

end STG

#print axioms STG.involution_sub_inv
#print axioms STG.involution_sub_inv_apply
#print axioms STG.perm_involution_sub_inv_apply
