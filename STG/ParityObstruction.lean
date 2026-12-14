import STG.AlgebraClosure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Parity Obstruction (Tier A — Module 6)

在任意奇数维实矩阵空间 `M_n(ℝ)` 上形式化证明：
1. 不存在全局复结构 `J * J = -1`；
2. 任意奇数维反对称实矩阵行列式必为零；
3. 任意奇数维实矩阵 `SpectralPackage` 必然具有非平凡暗通道 `P_dark ≠ 0`；
4. 对偶地，无暗通道（`P_dark = 0`）强制维数 `n` 为偶数。
-/

/-- 奇数维实矩阵空间上不存在全局复结构 `J * J = -1`。 -/
theorem odd_dim_no_complex_structure {n : ℕ} (hn : Odd n)
    (J : Matrix (Fin n) (Fin n) ℝ) :
    J * J ≠ -1 := by
  intro h
  have hdet : Matrix.det (J * J) = Matrix.det (-1 : Matrix (Fin n) (Fin n) ℝ) :=
    congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin,
    hn.neg_one_pow, mul_one] at hdet
  have hsq : 0 ≤ Matrix.det J * Matrix.det J := mul_self_nonneg (Matrix.det J)
  linarith

/-- 奇数维实反对称矩阵行列式必为零。 -/
theorem odd_dim_skew_det_zero {n : ℕ} (hn : Odd n)
    (J : Matrix (Fin n) (Fin n) ℝ) (hJT : Jᵀ = -J) :
    Matrix.det J = 0 := by
  have hdet : Matrix.det Jᵀ = Matrix.det (-J) := congrArg Matrix.det hJT
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow] at hdet
  linarith

/-- STG 核心结构定理：对任意奇数 `n` 与任意实矩阵 `SpectralPackage`，暗通道投影 `P_dark` 必然非零。 -/
theorem odd_dim_forced_dark_sector {n q : ℕ} (hn : Odd n)
    (S : SpectralPackage ℝ (Matrix (Fin n) (Fin n) ℝ) q) :
    S.P_dark ≠ 0 := by
  intro hdark
  have hsum : (∑ m : Fin q, S.P m) = 1 := by
    have h0 : (1 : Matrix (Fin n) (Fin n) ℝ) - ∑ m : Fin q, S.P m = 0 := hdark
    exact (sub_eq_zero.mp h0).symm
  have hJ2 : S.J * S.J = -1 := by
    calc
      S.J * S.J = S.J * S.J * 1 := by rw [mul_one]
      _ = S.J * S.J * ∑ m : Fin q, S.P m := by rw [← hsum]
      _ = ∑ m : Fin q, (S.J * S.J * S.P m) := by rw [Finset.mul_sum]
      _ = ∑ m : Fin q, (-S.P m) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            exact S.J_sq_P m
      _ = -(∑ m : Fin q, S.P m) := by rw [Finset.sum_neg_distrib]
      _ = -1 := by rw [hsum]
  exact odd_dim_no_complex_structure hn S.J hJ2

/-- 对偶形式：若实矩阵 `SpectralPackage` 无暗通道（`P_dark = 0`），则空间维数 `n` 必为偶数。 -/
theorem zero_dark_sector_forces_even_dim {n q : ℕ}
    (S : SpectralPackage ℝ (Matrix (Fin n) (Fin n) ℝ) q)
    (hdark : S.P_dark = 0) :
    Even n := by
  rcases Nat.even_or_odd n with heven | hodd
  · exact heven
  · exact absurd hdark (odd_dim_forced_dark_sector hodd S)

/-- 推论：奇数维实矩阵 `SpectralPackage` 中，全局 `J^2 = -1` 恒不成立。 -/
theorem odd_dim_spectral_J_sq_ne_neg_one {n q : ℕ} (hn : Odd n)
    (S : SpectralPackage ℝ (Matrix (Fin n) (Fin n) ℝ) q) :
    S.J * S.J ≠ -1 :=
  odd_dim_no_complex_structure hn S.J

end STG

#print axioms STG.odd_dim_no_complex_structure
#print axioms STG.odd_dim_skew_det_zero
#print axioms STG.odd_dim_forced_dark_sector
#print axioms STG.zero_dark_sector_forces_even_dim
#print axioms STG.odd_dim_spectral_J_sq_ne_neg_one
