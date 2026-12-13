import STG.TierACore
import STG.AlgebraClosure

namespace STG
open Matrix

/-!
# STG Spectral Realization (Tier A — Module 4)

在 5 维实矩阵空间 `M₅(ℝ)`（`ℝ² ⊕ ℝ² ⊕ ℝ¹_dark`）上构造 `q = 2` 的具体 `SpectralPackage` 实例，
机械证明抽象公理集非空、暗通道非平凡（`P_dark ≠ 0` 且 `J₅² ≠ -1`）、单重频条件 `E_tilde m m = P5 m`
以及具体实矩阵上的跨频复结构瞬移推论。
-/

/-- 亮频投影：`m = 0` 投影到 `{0, 1}`，`m = 1` 投影到 `{2, 3}`；索引 `4` 为 1 维暗通道。 -/
def P5 (m : Fin 2) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal fun i =>
    match m, i with
    | 0, 0 | 0, 1 => 1
    | 1, 2 | 1, 3 => 1
    | _, _        => 0

/-- 5 维退化复结构：两个 2 维亮频上为标准旋转，暗通道 `4` 上为 `0`。 -/
def J5 : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
  match i, j with
  | 0, 1 => -1
  | 1, 0 => 1
  | 2, 3 => -1
  | 3, 2 => 1
  | _, _ => 0

/-- 亮频谱权：`w5 u 0 = u 0 ^ 2 + u 1 ^ 2`，`w5 u 1 = u 2 ^ 2 + u 3 ^ 2`。 -/
def w5 (u : Fin 5 → ℝ) (m : Fin 2) : ℝ :=
  match m with
  | 0 => u 0 ^ 2 + u 1 ^ 2
  | 1 => u 2 ^ 2 + u 3 ^ 2

lemma P5_mul (m l : Fin 2) : P5 m * P5 l = if m = l then P5 m else 0 := by
  fin_cases m <;> fin_cases l <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [P5, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_five]

lemma J5_comm_P5 (m : Fin 2) : J5 * P5 m = P5 m * J5 := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [J5, P5, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_five]

lemma J5_sq_P5 (m : Fin 2) : J5 * J5 * P5 m = -P5 m := by
  fin_cases m <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [J5, P5, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_five]

lemma F5_P5_F5 (u : Fin 5 → ℝ) (m : Fin 2) :
    Matrix.vecMulVec u u * P5 m * Matrix.vecMulVec u u =
      w5 u m • Matrix.vecMulVec u u := by
  fin_cases m <;> ext i j <;>
    simp [P5, w5, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_five] <;> ring

lemma F5_J5P5_F5 (u : Fin 5 → ℝ) (m : Fin 2) :
    Matrix.vecMulVec u u * (J5 * P5 m) * Matrix.vecMulVec u u = 0 := by
  fin_cases m <;> ext i j <;>
    simp [J5, P5, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.diagonal_apply,
      Fin.sum_univ_five] <;> ring

/-- 将任意满足两亮频非零模长的 5 维向量 `u` 实例化为 `q = 2` 的实矩阵 `SpectralPackage`。 -/
def realMatrixPackage_q2 (u : Fin 5 → ℝ)
    (hw0 : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (hw1 : u 2 ^ 2 + u 3 ^ 2 ≠ 0) :
    SpectralPackage ℝ (Matrix (Fin 5) (Fin 5) ℝ) 2 where
  P := P5
  J := J5
  F := Matrix.vecMulVec u u
  w := w5 u
  P_mul := P5_mul
  J_comm_P := J5_comm_P5
  J_sq_P := J5_sq_P5
  F_P_F := F5_P5_F5 u
  F_JP_F := F5_J5P5_F5 u
  w_ne_zero := by intro m; fin_cases m <;> assumption

/-- 非平凡性见证：暗通道投影 `P_dark ≠ 0` 且全局 `J5 * J5 ≠ -1`。 -/
theorem realMatrixPackage_q2_dark_nontrivial (u : Fin 5 → ℝ)
    (hw0 : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (hw1 : u 2 ^ 2 + u 3 ^ 2 ≠ 0) :
    (realMatrixPackage_q2 u hw0 hw1).P_dark ≠ 0 ∧ J5 * J5 ≠ -1 := by
  constructor
  · intro h
    have h44 := congr_arg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 4 4) h
    simp [SpectralPackage.P_dark, SpectralPackage.P_bright, realMatrixPackage_q2,
      P5, Fin.sum_univ_two, Matrix.diagonal_apply] at h44
  · intro h
    have h44 := congr_arg (fun M : Matrix (Fin 5) (Fin 5) ℝ => M 4 4) h
    simp [J5, Matrix.mul_apply, Fin.sum_univ_five] at h44

private lemma P5_mul_mul_P5 (m : Fin 2) (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (P5 m * A * P5 m) i j = P5 m i i * A i j * P5 m j j := by
  simp only [Matrix.mul_apply, P5, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli; simp [hli.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma J5_F_J5_apply (u : Fin 5 → ℝ) (i j : Fin 5) :
    (J5 * Matrix.vecMulVec u u * J5) i j =
      (∑ k : Fin 5, u k * J5 k j) * (∑ l : Fin 5, J5 i l * u l) := by
  rw [Finset.sum_mul]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

/-- 单重频验证：对角矩阵单位 `E_tilde m m` 精确等于谱投影 `P5 m`。 -/
theorem realMatrixPackage_q2_simple_mode (u : Fin 5 → ℝ)
    (hw0 : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (hw1 : u 2 ^ 2 + u 3 ^ 2 ≠ 0) (m : Fin 2) :
    (realMatrixPackage_q2 u hw0 hw1).E_tilde m m = P5 m := by
  ext i j
  simp only [SpectralPackage.E_tilde, SpectralPackage.G, realMatrixPackage_q2,
    Matrix.smul_apply, smul_eq_mul, P5_mul_mul_P5, Matrix.sub_apply,
    Matrix.vecMulVec_apply, J5_F_J5_apply]
  fin_cases m <;> fin_cases i <;> fin_cases j <;>
    simp [P5, J5, w5, Matrix.diagonal_apply, Fin.sum_univ_five] <;>
    field_simp [hw0, hw1] <;> ring

/-- 5 维实矩阵上的跨频复结构瞬移与反全纯定向翻转推论。 -/
theorem realMatrixPackage_q2_teleportation (u : Fin 5 → ℝ)
    (hw0 : u 0 ^ 2 + u 1 ^ 2 ≠ 0) (hw1 : u 2 ^ 2 + u 3 ^ 2 ≠ 0) (m l : Fin 2) :
    let S := realMatrixPackage_q2 u hw0 hw1
    S.E_tilde m l * S.J_mode l * S.E_tilde l m = S.J_mode m ∧
    S.E_minus m l * S.J_mode l * S.E_minus l m = -S.J_mode m :=
  (realMatrixPackage_q2 u hw0 hw1).complex_structure_teleportation_simple m l
    (realMatrixPackage_q2_simple_mode u hw0 hw1 m)

end STG

#print axioms STG.realMatrixPackage_q2_dark_nontrivial
#print axioms STG.realMatrixPackage_q2_simple_mode
#print axioms STG.realMatrixPackage_q2_teleportation
