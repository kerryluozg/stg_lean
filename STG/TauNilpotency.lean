import STG.TauShiftDefect
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Tau Nilpotency & Finite-Dimensional Trace Index (Tier A — Module 11)

承接 `STG.TauShiftDefect`，在任意交换环 `K` 上建立 `τ₊` / `τ₋` 算子的幂次代数与有限维指标结构：
1. `[(τ₊)^k]_{i,j} = 1 ↔ i + k = j` 与 `[(τ₋)^k]_{i,j} = 1 ↔ j + k = i`；
2. 精确幂零指数：`(τ₊)^n = 0`, `(τ₋)^n = 0`，且非平凡环上 `(τ₊)^(n-1) ≠ 0`；
3. 有限维 Toeplitz 零迹律：`tr([τ₊, τ₋]) = tr(E_{0,0}) - tr(E_{n-1,n-1}) = 0`。
-/

/-- `k` 步上移位逐元公式：`[(τ₊)^k]_{i,j} = 1` 当且仅当 `i + k = j`。 -/
theorem tauPlus_pow_apply (n k : ℕ) (K : Type*) [CommRing K] (i j : Fin n) :
    (tauPlus n K ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    by_cases hi : i.val + k < n
    · let m : Fin n := ⟨i.val + k, hi⟩
      rw [Finset.sum_eq_single m]
      · rw [ih i m]
        have him : i.val + k = m.val := rfl
        simp only [him, ↓reduceIte, one_mul, tauPlus, Matrix.of_apply]
        have hm_eq : m.val + 1 = i.val + (k + 1) := by dsimp [m]; omega
        rw [hm_eq]
      · intro r _ hr
        rw [ih i r]
        have hne : i.val + k ≠ r.val := by
          intro h
          apply hr
          exact Fin.ext h.symm
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ m) h
    · have hj_lt := j.isLt
      have hne_j : i.val + (k + 1) ≠ j.val := by omega
      simp only [if_neg hne_j]
      apply Finset.sum_eq_zero
      intro r _
      rw [ih i r]
      have hr_lt := r.isLt
      have hne_r : i.val + k ≠ r.val := by omega
      simp [hne_r]

/-- 幂次转置对偶：`((τ₊)^k)ᵀ = (τ₋)^k`。 -/
theorem tauPlus_pow_transpose (n k : ℕ) (K : Type*) [CommRing K] :
    (tauPlus n K ^ k)ᵀ = tauMinus n K ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.transpose_mul, ih, tauPlus_transpose, ← pow_succ']

/-- `k` 步下移位逐元公式：`[(τ₋)^k]_{i,j} = 1` 当且仅当 `j + k = i`。 -/
theorem tauMinus_pow_apply (n k : ℕ) (K : Type*) [CommRing K] (i j : Fin n) :
    (tauMinus n K ^ k) i j = if j.val + k = i.val then 1 else 0 := by
  rw [← tauPlus_pow_transpose, Matrix.transpose_apply, tauPlus_pow_apply]

/-- 上移位精确幂零性：`(τ₊)^n = 0`。 -/
theorem tauPlus_pow_n_eq_zero (n : ℕ) (K : Type*) [CommRing K] :
    tauPlus n K ^ n = 0 := by
  ext i j
  rw [tauPlus_pow_apply, Matrix.zero_apply]
  have hj := j.isLt
  have hne : i.val + n ≠ j.val := by omega
  simp [hne]

/-- 下移位精确幂零性：`(τ₋)^n = 0`。 -/
theorem tauMinus_pow_n_eq_zero (n : ℕ) (K : Type*) [CommRing K] :
    tauMinus n K ^ n = 0 := by
  rw [← tauPlus_pow_transpose, tauPlus_pow_n_eq_zero, Matrix.transpose_zero]

/-- 幂零指数不可再降：非平凡环上 `n > 0` 时 `(τ₊)^(n-1) ≠ 0`。 -/
theorem tauPlus_pow_pred_ne_zero {n : ℕ} (hn : 0 < n)
    (K : Type*) [CommRing K] [Nontrivial K] :
    tauPlus n K ^ (n - 1) ≠ 0 := by
  intro h
  have h0 : (tauPlus n K ^ (n - 1)) ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
    rw [h, Matrix.zero_apply]
  rw [tauPlus_pow_apply] at h0
  dsimp at h0
  rw [Nat.zero_add, if_pos rfl] at h0
  exact one_ne_zero h0

/-- 有限维 Toeplitz 零迹律：`tr([τ₊, τ₋]) = 0`（首末位边界缺陷在迹下精确抵消）。 -/
theorem tau_commutator_trace_zero {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    Matrix.trace (tauPlus n K * tauMinus n K - tauMinus n K * tauPlus n K) = 0 := by
  rw [tau_commutator_boundary_defect hn K, Matrix.trace_sub]
  have htr : ∀ k : Fin n, Matrix.trace (boundaryProj k K) = 1 := by
    intro k
    simp only [Matrix.trace, Matrix.diag, boundaryProj, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [htr, htr, sub_self]

end STG

#print axioms STG.tauPlus_pow_apply
#print axioms STG.tauMinus_pow_apply
#print axioms STG.tauPlus_pow_n_eq_zero
#print axioms STG.tauMinus_pow_n_eq_zero
#print axioms STG.tauPlus_pow_pred_ne_zero
#print axioms STG.tau_commutator_trace_zero
