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

lemma pairIdx_val {k : ℕ} (i : Fin (2 * k)) :
    (pairIdx i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  unfold pairIdx
  split_ifs <;> rfl

lemma pairIdx_involutive {k : ℕ} (i : Fin (2 * k)) :
    pairIdx (pairIdx i) = i := by
  ext
  simp only [pairIdx_val]
  split_ifs <;> omega

lemma pairIdx_mod_two {k : ℕ} (i : Fin (2 * k)) :
    (pairIdx i).val % 2 = if i.val % 2 = 0 then 1 else 0 := by
  rw [pairIdx_val]
  split_ifs <;> omega

/-- `2k × 2k` 标准块对角反对称复结构矩阵 `J_{2k}`（每块为 `[[0, -1], [1, 0]]`）。 -/
def stdSymplecticJ (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j =>
    if j = pairIdx i then
      if i.val % 2 = 0 then -1 else 1
    else 0

/-- 标准辛矩阵平方等于负单位阵：`J_{2k} * J_{2k} = -1`。 -/
theorem stdSymplecticJ_sq (k : ℕ) :
    stdSymplecticJ k * stdSymplecticJ k = -1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (pairIdx i)]
  · simp only [stdSymplecticJ, Matrix.of_apply, ↓reduceIte, pairIdx_involutive]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, pairIdx_mod_two]
      split_ifs <;> first | contradiction | norm_num
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  · intro m _ hm
    simp [stdSymplecticJ, hm]
  · intro h
    exact absurd (Finset.mem_univ (pairIdx i)) h

/-- 标准辛矩阵反对称：`J_{2k}ᵀ = -J_{2k}`。 -/
theorem stdSymplecticJ_skew (k : ℕ) :
    (stdSymplecticJ k)ᵀ = -stdSymplecticJ k := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, stdSymplecticJ, Matrix.of_apply]
  by_cases h : i = pairIdx j
  · subst h
    simp only [↓reduceIte, pairIdx_involutive, pairIdx_mod_two]
    split_ifs <;> first | contradiction | norm_num
  · have h2 : j ≠ pairIdx i := by
      intro hj
      apply h
      rw [hj, pairIdx_involutive]
    simp [h, h2]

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
