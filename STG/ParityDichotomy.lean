import STG.ParityObstruction
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Parity Dichotomy (Tier A — Module 8)

补齐 `STG.ParityObstruction` 的偶数维构造性闭环：
在任意偶数维 `2 * k` 上显式构造块对角标准反对称辛矩阵 `stdSymplecticJ k`，
证明 `J² = -1` 且 `Jᵀ = -J`，从而建立实矩阵全局复结构存在性的精确充要刻画：
`(∃ J : Matrix (Fin n) (Fin n) ℝ, J * J = -1) ↔ Even n`。
-/

/-- 偶数维 `2 * k` 中每个索引 `i` 在其 `2 × 2` 辛块内的配对索引。 -/
def pairIdx {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  if h : i.val % 2 = 0 then
    ⟨i.val + 1, by omega⟩
  else
    ⟨i.val - 1, by omega⟩

/-- `2k × 2k` 标准块对角反对称复结构矩阵 `J_{2k}`（每块为 `[[0, -1], [1, 0]]`）。 -/
def stdSymplecticJ (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j =>
    if i.val / 2 = j.val / 2 then
      if i.val % 2 = 0 ∧ j.val % 2 = 1 then -1
      else if i.val % 2 = 1 ∧ j.val % 2 = 0 then 1
      else 0
    else 0

/-- 标准辛矩阵平方等于负单位阵：`J_{2k} * J_{2k} = -1`。 -/
theorem stdSymplecticJ_sq (k : ℕ) :
    stdSymplecticJ k * stdSymplecticJ k = -1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pairIdx i)]
  · simp only [stdSymplecticJ, pairIdx, Matrix.of_apply]
    by_cases hi : i.val % 2 = 0
    · by_cases hij : i = j
      · subst hij
        simp only [hi, dite_true, ↓reduceIte]
        have h1 : i.val / 2 = (i.val + 1) / 2 := by omega
        have h2 : (i.val + 1) % 2 = 1 := by omega
        simp [h1, h2, hi]
      · simp only [hi, dite_true, if_neg hij, neg_zero]
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        split_ifs <;> first | norm_num | omega
    · by_cases hij : i = j
      · subst hij
        have hi1 : i.val % 2 = 1 := by omega
        simp only [hi, dite_false, ↓reduceIte]
        have h1 : i.val / 2 = (i.val - 1) / 2 := by omega
        have h2 : (i.val - 1) % 2 = 0 := by omega
        simp [h1, h2, hi1]
      · simp only [hi, dite_false, if_neg hij, neg_zero]
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        split_ifs <;> first | norm_num | omega
  · intro m _ hm
    have h0 : stdSymplecticJ k i m = 0 := by
      simp only [stdSymplecticJ, Matrix.of_apply]
      have hne : m.val ≠ (pairIdx i).val := fun h => hm (Fin.ext h)
      simp only [pairIdx] at hne
      split_ifs at hne ⊢ <;> first | rfl | omega
    rw [h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ (pairIdx i)) h

/-- 标准辛矩阵反对称：`J_{2k}ᵀ = -J_{2k}`。 -/
theorem stdSymplecticJ_skew (k : ℕ) :
    (stdSymplecticJ k)ᵀ = -stdSymplecticJ k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, stdSymplecticJ, Matrix.of_apply]
  split_ifs <;> first | norm_num | omega

/-- 强化版充要刻画：`M_n(ℝ)` 存在反对称全局复结构 `J^2 = -1 ∧ Jᵀ = -J` 当且仅当 `n` 为偶数。 -/
theorem exists_skew_complex_structure_iff_even (n : ℕ) :
    (∃ J : Matrix (Fin n) (Fin n) ℝ, J * J = -1 ∧ Jᵀ = -J) ↔ Even n := by
  constructor
  · rintro ⟨J, hJ2, _⟩
    rcases Nat.even_or_odd n with heven | hodd
    · exact heven
    · exact absurd hJ2 (odd_dim_no_complex_structure hodd J)
  · rintro ⟨k, hk⟩
    have h2k : n = 2 * k := by omega
    subst h2k
    exact ⟨stdSymplecticJ k, stdSymplecticJ_sq k, stdSymplecticJ_skew k⟩

/-- 主定理（充要刻画）：`M_n(ℝ)` 存在全局复结构 `J^2 = -1` 当且仅当 `n` 为偶数。 -/
theorem exists_complex_structure_iff_even (n : ℕ) :
    (∃ J : Matrix (Fin n) (Fin n) ℝ, J * J = -1) ↔ Even n := by
  constructor
  · rintro ⟨J, hJ2⟩
    rcases Nat.even_or_odd n with heven | hodd
    · exact heven
    · exact absurd hJ2 (odd_dim_no_complex_structure hodd J)
  · intro heven
    rcases (exists_skew_complex_structure_iff_even n).mpr heven with ⟨J, hJ2, _⟩
    exact ⟨J, hJ2⟩

end STG

#print axioms STG.stdSymplecticJ_sq
#print axioms STG.stdSymplecticJ_skew
#print axioms STG.exists_skew_complex_structure_iff_even
#print axioms STG.exists_complex_structure_iff_even
