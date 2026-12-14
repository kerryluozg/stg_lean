import STG.TauShiftDefect
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Periodic Boundary Suture & Cyclic Shift Closure (Tier A — Module 16)

承接 `STG.TauShiftDefect` 与 `STG.TauNilpotency`，在任意交换环 `K` 上通过单个秩-1 跨边界缝合项
`E_{n-1, 0}` 将幂零移位算子 `τ₊` 闭合为循环移位算子 `C = τ₊ + E_{n-1, 0}`：
1. 正交性：`C * Cᵀ = I` 且 `Cᵀ * C = I`（完全消除首末位边界缺陷）；
2. 零交换子：`[C, Cᵀ] = C * Cᵀ - Cᵀ * C = 0`；
3. `k` 步循环移位公式 `[C^k]_{i,j} = 1 ↔ (i + k) % n = j` 与精确阶数 `C^n = I`。
-/

/-- 跨边界秩-1 缝合矩阵 `E_{n-1, 0}`。 -/
def sutureMat {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧ j = ⟨0, hn⟩ then 1 else 0

/-- 周期边界循环移位算子：`C = τ₊ + E_{n-1, 0}`。 -/
def cyclicShift {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  tauPlus n K + sutureMat hn K

/-- `Fin n` 上的循环后继索引 `i ↦ (i + 1) mod n`。 -/
def nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else ⟨0, hn⟩

/-- `Fin n` 上的循环前驱索引 `i ↦ (i - 1) mod n`。 -/
def prevIdx {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

lemma nextIdx_prevIdx {n : ℕ} (hn : 0 < n) (i : Fin n) :
    nextIdx hn (prevIdx hn i) = i := by
  have hilt := i.isLt
  by_cases hi : 0 < i.val
  · have hlt : i.val - 1 + 1 < n := by omega
    ext
    simp [prevIdx, nextIdx, hi, hlt]
    omega
  · have hi0 : i.val = 0 := by omega
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    ext
    simp [prevIdx, nextIdx, hi, hnot, hi0]

lemma prevIdx_nextIdx {n : ℕ} (hn : 0 < n) (i : Fin n) :
    prevIdx hn (nextIdx hn i) = i := by
  have hilt := i.isLt
  by_cases hi : i.val + 1 < n
  · have hpos : 0 < i.val + 1 := Nat.succ_pos _
    ext
    simp [nextIdx, prevIdx, hi, hpos]
  · ext
    simp [nextIdx, prevIdx, hi]
    omega

lemma nextIdx_val {n : ℕ} (hn : 0 < n) (i : Fin n) :
    (nextIdx hn i).val = (i.val + 1) % n := by
  unfold nextIdx
  split_ifs with h
  · exact (Nat.mod_eq_of_lt h).symm
  · have hilt := i.isLt
    have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self]

lemma nextIdx_iterate_val {n : ℕ} (hn : 0 < n) (k : ℕ) (i : Fin n) :
    ((nextIdx hn)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply', nextIdx_val, ih, Nat.add_mod, Nat.mod_mod,
      ← Nat.add_mod, Nat.add_assoc]

/-- 循环移位算子逐元公式：`C_{i,j} = 1 ↔ nextIdx i = j`。 -/
theorem cyclicShift_apply {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (i j : Fin n) :
    cyclicShift hn K i j = if nextIdx hn i = j then 1 else 0 := by
  unfold cyclicShift tauPlus sutureMat nextIdx
  simp only [Matrix.add_apply, Matrix.of_apply]
  by_cases hi : i.val + 1 < n
  · have hne_last : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro h
      have hv : i.val = n - 1 := congrArg Fin.val h
      omega
    simp only [hi, ↓reduceDIte, hne_last, false_and, ↓reduceIte, add_zero]
    by_cases hij : i.val + 1 = j.val
    · have heq : (⟨i.val + 1, hi⟩ : Fin n) = j := Fin.ext hij
      simp [hij, heq]
    · have hne : (⟨i.val + 1, hi⟩ : Fin n) ≠ j := fun h => hij (congrArg Fin.val h)
      simp [hij, hne]
  · have hilt := i.isLt
    have hjlt := j.isLt
    have h_last : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    have hne_tau : i.val + 1 ≠ j.val := by omega
    rw [dif_neg hi, if_neg hne_tau, zero_add]
    by_cases hj : j = ⟨0, hn⟩
    · subst hj
      simp [h_last]
    · have hne : (⟨0, hn⟩ : Fin n) ≠ j := Ne.symm hj
      simp [h_last, hj, hne]

/-- 右正交性：`C * Cᵀ = I`。 -/
theorem cyclicShift_mul_transpose {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    cyclicShift hn K * (cyclicShift hn K)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (nextIdx hn i)]
  · simp only [Matrix.transpose_apply, cyclicShift_apply, ↓reduceIte, one_mul]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : nextIdx hn j ≠ nextIdx hn i := by
        intro h
        have h' := congrArg (prevIdx hn) h
        rw [prevIdx_nextIdx, prevIdx_nextIdx] at h'
        exact hij h'.symm
      simp [hij, hne]
  · intro k _ hk
    simp [Matrix.transpose_apply, cyclicShift_apply, Ne.symm hk]
  · intro h
    exact absurd (Finset.mem_univ (nextIdx hn i)) h

/-- 左正交性：`Cᵀ * C = I`。 -/
theorem cyclicShift_transpose_mul {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (cyclicShift hn K)ᵀ * cyclicShift hn K = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (prevIdx hn i)]
  · simp only [Matrix.transpose_apply, cyclicShift_apply, nextIdx_prevIdx, ↓reduceIte, one_mul]
  · intro k _ hk
    have hne : nextIdx hn k ≠ i := by
      intro h
      have h' := congrArg (prevIdx hn) h
      rw [prevIdx_nextIdx] at h'
      exact hk h'
    simp [Matrix.transpose_apply, cyclicShift_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ (prevIdx hn i)) h

/-- 零交换子定理：`[C, Cᵀ] = C * Cᵀ - Cᵀ * C = 0`（周期缝合完全消除边界缺陷）。 -/
theorem cyclicShift_commutator_zero {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    cyclicShift hn K * (cyclicShift hn K)ᵀ - (cyclicShift hn K)ᵀ * cyclicShift hn K = 0 := by
  rw [cyclicShift_mul_transpose hn K, cyclicShift_transpose_mul hn K, sub_self]

/-- `k` 步循环移位逐元公式：`[C^k]_{i,j} = 1 ↔ (i + k) % n = j`。 -/
theorem cyclicShift_pow_apply {n : ℕ} (hn : 0 < n) (k : ℕ) (K : Type*) [CommRing K] (i j : Fin n) :
    (cyclicShift hn K ^ k) i j = if (i.val + k) % n = j.val then 1 else 0 := by
  have hiter : ∀ k (i j : Fin n),
      (cyclicShift hn K ^ k) i j = if (nextIdx hn)^[k] i = j then 1 else 0 := by
    intro k
    induction k with
    | zero =>
      intro i j
      by_cases hij : i = j <;> simp [pow_zero, Function.iterate_zero_apply, Matrix.one_apply, hij]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_eq_single ((nextIdx hn)^[k] i)]
      · rw [ih, if_pos rfl, one_mul, cyclicShift_apply, Function.iterate_succ_apply']
      · intro r _ hr
        rw [ih, if_neg (Ne.symm hr), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ ((nextIdx hn)^[k] i)) h
  rw [hiter k i j]
  have hiff : (nextIdx hn)^[k] i = j ↔ (i.val + k) % n = j.val := by
    rw [Fin.ext_iff, nextIdx_iterate_val]
  by_cases h : (nextIdx hn)^[k] i = j
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- 精确阶数定理：`C^n = I`（从幂零 `τ₊^n = 0` 跃迁为 `n` 阶循环群生成元）。 -/
theorem cyclicShift_pow_n_eq_one {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    cyclicShift hn K ^ n = 1 := by
  ext i j
  rw [cyclicShift_pow_apply hn n K i j, Matrix.one_apply, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.isLt]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

end STG

#print axioms STG.cyclicShift_apply
#print axioms STG.cyclicShift_mul_transpose
#print axioms STG.cyclicShift_transpose_mul
#print axioms STG.cyclicShift_commutator_zero
#print axioms STG.cyclicShift_pow_apply
#print axioms STG.cyclicShift_pow_n_eq_one
