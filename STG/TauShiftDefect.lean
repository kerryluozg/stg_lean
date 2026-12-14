import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Tau Shift & Rank-1 Boundary Defect (Tier A — Module 9)

在任意交换环 `K` 上的 `n × n` 矩阵空间中形式化 STG 核心的 `τ₊`（前移/截断）与 `τ₋`（后移/缝合）算子代数：
1. `τ₊ᵀ = τ₋`；
2. `τ₊ * τ₋ = I - E_{n-1, n-1}`（末位秩-1 边界缺陷）；
3. `τ₋ * τ₊ = I - E_{0, 0}`（首位秩-1 边界缺陷）；
4. `[τ₊, τ₋] = E_{0,0} - E_{n-1, n-1}`（内部完全对易、缺陷仅驻留两端边界）。
-/

/-- 上移位算子 `τ₊`（`[τ₊]_{i,j} = 1` 当且仅当 `i + 1 = j`）。 -/
def tauPlus (n : ℕ) (K : Type*) [Zero K] [One K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else 0

/-- 下移位算子 `τ₋`（`τ₊` 的转置，`[τ₋]_{i,j} = 1` 当且仅当 `j + 1 = i`）。 -/
def tauMinus (n : ℕ) (K : Type*) [Zero K] [One K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j.val + 1 = i.val then 1 else 0

/-- 边界秩-1 投影矩阵 `E_{k,k}`。 -/
def boundaryProj {n : ℕ} (k : Fin n) (K : Type*) [Zero K] [One K] :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = k ∧ j = k then 1 else 0

/-- 转置对偶：`τ₊ᵀ = τ₋`。 -/
theorem tauPlus_transpose (n : ℕ) (K : Type*) [Zero K] [One K] :
    (tauPlus n K)ᵀ = tauMinus n K := by
  ext i j
  rfl

/-- 截断-缝合缺陷律：`τ₊ * τ₋ = I - E_{n-1, n-1}`（末位秩-1 边界缺陷）。 -/
theorem tauPlus_mul_tauMinus {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    tauPlus n K * tauMinus n K =
      1 - boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    tauPlus, tauMinus, boundaryProj, Matrix.of_apply]
  by_cases hi : i.val + 1 < n
  · let m : Fin n := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single m]
    · have h_im : i.val + 1 = m.val := rfl
      have h_ne_last : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        intro h
        have hv : i.val = n - 1 := congrArg Fin.val h
        omega
      simp only [h_im, ↓reduceIte, one_mul, h_ne_last, false_and, sub_zero]
      by_cases hij : i = j
      · subst hij
        simp [h_im]
      · have hne : j.val + 1 ≠ m.val := by
          intro h
          apply hij
          exact Fin.ext (by dsimp [m] at h; omega)
        simp [hij, hne]
    · intro k _ hk
      have hne : i.val + 1 ≠ k.val := by
        intro h
        apply hk
        exact Fin.ext h.symm
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have hi_lt := i.isLt
    have h_last : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    have hsum : ∑ k : Fin n, (if i.val + 1 = k.val then (1 : K) else 0) *
        (if j.val + 1 = k.val then (1 : K) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hk_lt := k.isLt
      have hne : i.val + 1 ≠ k.val := by omega
      simp [hne]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp [h_last]
    · have hj_ne : j ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        intro hj
        apply hij
        rw [h_last, hj]
      simp [hij, hj_ne]

/-- 缝合-截断缺陷律：`τ₋ * τ₊ = I - E_{0, 0}`（首位秩-1 边界缺陷）。 -/
theorem tauMinus_mul_tauPlus {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    tauMinus n K * tauPlus n K =
      1 - boundaryProj ⟨0, hn⟩ K := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    tauPlus, tauMinus, boundaryProj, Matrix.of_apply]
  by_cases hi : 0 < i.val
  · have hi_lt := i.isLt
    let m : Fin n := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single m]
    · have h_mi : m.val + 1 = i.val := by dsimp [m]; omega
      have h_ne_zero : i ≠ ⟨0, hn⟩ := by
        intro h
        have hv : i.val = 0 := congrArg Fin.val h
        omega
      simp only [h_mi, ↓reduceIte, one_mul, h_ne_zero, false_and, sub_zero]
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        simp [hij, hne]
    · intro k _ hk
      have hne : k.val + 1 ≠ i.val := by
        intro h
        apply hk
        exact Fin.ext (by dsimp [m]; omega)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have h_zero : i = ⟨0, hn⟩ :=
      Fin.ext (by dsimp; omega)
    have hsum : ∑ k : Fin n, (if k.val + 1 = i.val then (1 : K) else 0) *
        (if k.val + 1 = j.val then (1 : K) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : k.val + 1 ≠ i.val := by omega
      simp [hne]
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      simp [h_zero]
    · have hj_ne : j ≠ ⟨0, hn⟩ := by
        intro hj
        apply hij
        rw [h_zero, hj]
      simp [hij, hj_ne]

/-- 交换子边界缺陷定理：`[τ₊, τ₋] = E_{0,0} - E_{n-1, n-1}`，内部完全对易、缺陷仅驻留边界。 -/
theorem tau_commutator_boundary_defect {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    tauPlus n K * tauMinus n K - tauMinus n K * tauPlus n K =
      boundaryProj ⟨0, hn⟩ K - boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K := by
  rw [tauPlus_mul_tauMinus hn K, tauMinus_mul_tauPlus hn K]
  abel

end STG

#print axioms STG.tauPlus_transpose
#print axioms STG.tauPlus_mul_tauMinus
#print axioms STG.tauMinus_mul_tauPlus
#print axioms STG.tau_commutator_boundary_defect
