import STG.CirculantSpectrum
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Algebraic DFT Unitarity & Simultaneous Diagonalization of Circulants (Tier A — Module 25)

承接 `STG.CirculantSpectrum`，脱离复指数分析依赖，在任意含 `n` 次本原单位根 `ω`（`ω^n = 1`
且对 `0 < m < n` 有 `ω^m ≠ 1`）且 `(n : K) ≠ 0` 的域 `K` 上建立：
1. 本原单位根离散正交律：`∑ j, ω^(j*a) * (ω⁻¹)^(j*b) = if a = b then n else 0`；
2. 离散傅里叶矩阵显式逆：`F(ω)⁻¹ = n⁻¹ • F(ω⁻¹)`；
3. 循环矩阵同时对角化主定理：`F(ω)⁻¹ * Circ(c) * F(ω) = diag(∑ k, c k * (ω^j)^k)`；
4. 周期离散拉普拉斯同时对角化推论：`F(ω)⁻¹ * Δ_P * F(ω) = diag(ω^j + (ω⁻¹)^j - 2)`。
-/

/-- 自包含有限等比级数求和恒等式：`(∑ j ∈ range n, q^j) * (q - 1) = q^n - 1`。 -/
lemma geom_sum_mul_sub_one {K : Type*} [CommRing K] (q : K) (n : ℕ) :
    (∑ j ∈ Finset.range n, q ^ j) * (q - 1) = q ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

/-- 代数离散傅里叶矩阵（范德蒙德矩阵）：`dftMat n ω j k = ω ^ (j.val * k.val)`。 -/
def dftMat (n : ℕ) {K : Type*} [CommRing K] (ω : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun j k => ω ^ (j.val * k.val)

/-- 本原单位根离散正交律：若 `ω^n = 1` 且对 `0 < m < n` 有 `ω^m ≠ 1`，
    则 `∑ j : Fin n, ω ^ (j.val * a.val) * (ω⁻¹) ^ (j.val * b.val) = if a = b then n else 0`。 -/
theorem dft_orthogonality {n : ℕ} {K : Type*} [Field K] {ω : K}
    (hω : ω ^ n = 1) (hprim : ∀ m : ℕ, 0 < m → m < n → ω ^ m ≠ 1) (a b : Fin n) :
    ∑ j : Fin n, ω ^ (j.val * a.val) * (ω⁻¹) ^ (j.val * b.val) =
      if a = b then (n : K) else 0 := by
  have hn0 : n ≠ 0 := fun h => by subst h; exact Fin.elim0 a
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn0] at hω
    exact zero_ne_one hω
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    have hterm : ∀ j : Fin n, ω ^ (j.val * a.val) * (ω⁻¹) ^ (j.val * a.val) = 1 := fun j => by
      rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow]
    simp [hterm]
  · rw [if_neg hab]
    set q : K := ω ^ a.val * (ω⁻¹) ^ b.val
    have hterm : ∀ j : Fin n, ω ^ (j.val * a.val) * (ω⁻¹) ^ (j.val * b.val) = q ^ j.val :=
      fun j => by
        rw [mul_comm j.val a.val, mul_comm j.val b.val, pow_mul, pow_mul, ← mul_pow]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun j => q ^ j) n]
    have hqn : q ^ n = 1 := by
      dsimp only [q]
      rw [mul_pow, ← pow_mul, mul_comm a.val n, pow_mul, hω, one_pow, one_mul,
        ← pow_mul, mul_comm b.val n, pow_mul, inv_pow, hω, inv_one, one_pow]
    have hq1 : q ≠ 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · set m := b.val - a.val
        have hm0 : 0 < m := by omega
        have hmn : m < n := by omega
        have hwm : ω ^ m ≠ 1 := hprim m hm0 hmn
        have hqm : q = (ω ^ m)⁻¹ := by
          dsimp only [q]
          have hb : b.val = m + a.val := by omega
          rw [hb, pow_add, inv_pow, inv_pow]
          field_simp [hω0]
        intro hq
        rw [hqm] at hq
        exact hwm (inv_eq_one.mp hq)
      · set m := a.val - b.val
        have hm0 : 0 < m := by omega
        have hmn : m < n := by omega
        have hwm : ω ^ m ≠ 1 := hprim m hm0 hmn
        have hqm : q = ω ^ m := by
          dsimp only [q]
          have ha : a.val = m + b.val := by omega
          rw [ha, pow_add, inv_pow]
          field_simp [hω0]
        intro hq
        rw [hqm] at hq
        exact hwm hq
    have hgeom : (∑ j ∈ Finset.range n, q ^ j) * (q - 1) = 0 := by
      rw [geom_sum_mul_sub_one, hqn, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hq1)

/-- 离散傅里叶矩阵右逆恒等式：`F(ω) * (n⁻¹ • F(ω⁻¹)) = I`。 -/
theorem dftMat_mul_inv {n : ℕ} {K : Type*} [Field K] {ω : K}
    (hω : ω ^ n = 1) (hprim : ∀ m : ℕ, 0 < m → m < n → ω ^ m ≠ 1) (hn : (n : K) ≠ 0) :
    dftMat n ω * ((n : K)⁻¹ • dftMat n ω⁻¹) = 1 := by
  rw [Matrix.mul_smul_comm]
  ext a b
  simp only [Matrix.smul_apply, Matrix.mul_apply, dftMat, Matrix.of_apply, smul_eq_mul,
    Matrix.one_apply]
  have hsum :
      ∑ j : Fin n, ω ^ (a.val * j.val) * (ω⁻¹) ^ (j.val * b.val) =
        if a = b then (n : K) else 0 := by
    simp only [mul_comm a.val]
    exact dft_orthogonality hω hprim a b
  rw [hsum]
  split_ifs
  · exact inv_mul_cancel₀ hn
  · exact mul_zero _

/-- 离散傅里叶矩阵显式逆主定理：`F(ω)⁻¹ = n⁻¹ • F(ω⁻¹)`。 -/
theorem dftMat_inv {n : ℕ} {K : Type*} [Field K] {ω : K}
    (hω : ω ^ n = 1) (hprim : ∀ m : ℕ, 0 < m → m < n → ω ^ m ≠ 1) (hn : (n : K) ≠ 0) :
    (dftMat n ω)⁻¹ = (n : K)⁻¹ • dftMat n ω⁻¹ :=
  Matrix.inv_eq_right_inv (dftMat_mul_inv hω hprim hn)

/-- 离散傅里叶矩阵左逆引理：`F(ω)⁻¹ * F(ω) = I`。 -/
lemma dftMat_inv_mul {n : ℕ} {K : Type*} [Field K] {ω : K}
    (hω : ω ^ n = 1) (hprim : ∀ m : ℕ, 0 < m → m < n → ω ^ m ≠ 1) (hn : (n : K) ≠ 0) :
    (dftMat n ω)⁻¹ * dftMat n ω = 1 := by
  rw [dftMat_inv hω hprim hn]
  exact Matrix.mul_eq_one_comm.mp (dftMat_mul_inv hω hprim hn)

/-- 循环矩阵同时对角化主定理：
    `F(ω)⁻¹ * Circ(c) * F(ω) = diag(∑ k, c k * (ω ^ j)^k)`。 -/
theorem dft_diagonalize_circulant {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] {ω : K}
    (hω : ω ^ n = 1) (hprim : ∀ m : ℕ, 0 < m → m < n → ω ^ m ≠ 1) (hnK : (n : K) ≠ 0)
    (c : Fin n → K) :
    (dftMat n ω)⁻¹ * circulant hn c * dftMat n ω =
      Matrix.diagonal (fun j : Fin n => ∑ k : Fin n, c k * (ω ^ j.val) ^ k.val) := by
  have hcomm :
      circulant hn c * dftMat n ω =
        dftMat n ω * Matrix.diagonal (fun j : Fin n => ∑ k : Fin n, c k * (ω ^ j.val) ^ k.val) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hωj : (ω ^ j.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm j.val n, pow_mul, hω, one_pow]
    have heig := congrFun (circulant_mulVec_fourierVec hn c hωj) i
    simp only [Matrix.mulVec, dotProduct, fourierVec, Pi.smul_apply, smul_eq_mul] at heig
    simp only [Matrix.mul_apply, dftMat, Matrix.of_apply]
    have hL :
        ∑ l : Fin n, circulant hn c i l * ω ^ (l.val * j.val) =
          ∑ l : Fin n, circulant hn c i l * (ω ^ j.val) ^ l.val := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm l.val j.val, pow_mul]
    rw [hL, heig, mul_comm i.val j.val, pow_mul, mul_comm]
  calc (dftMat n ω)⁻¹ * circulant hn c * dftMat n ω
      = (dftMat n ω)⁻¹ * (circulant hn c * dftMat n ω) := by rw [Matrix.mul_assoc]
    _ = (dftMat n ω)⁻¹ *
          (dftMat n ω *
            Matrix.diagonal (fun j : Fin n => ∑ k : Fin n, c k * (ω ^ j.val) ^ k.val)) := by
          rw [hcomm]
    _ = ((dftMat n ω)⁻¹ * dftMat n ω) *
          Matrix.diagonal (fun j : Fin n => ∑ k : Fin n, c k * (ω ^ j.val) ^ k.val) := by
          rw [Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal (fun j : Fin n => ∑ k : Fin n, c k * (ω ^ j.val) ^ k.val) := by
          rw [dftMat_inv_mul hω hprim hnK]
    _ = Matrix.diagonal (fun j : Fin n => ∑ k : Fin n, c k * (ω ^ j.val) ^ k.val) :=
          Matrix.one_mul _

/-- 周期离散拉普拉斯同时对角化推论：
    `F(ω)⁻¹ * Δ_P * F(ω) = diag(ω^j + (ω⁻¹)^j - 2)`。 -/
theorem dft_diagonalize_periodicLaplacian {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] {ω : K}
    (hω : ω ^ n = 1) (hprim : ∀ m : ℕ, 0 < m → m < n → ω ^ m ≠ 1) (hnK : (n : K) ≠ 0) :
    (dftMat n ω)⁻¹ * periodicLaplacian hn K * dftMat n ω =
      Matrix.diagonal (fun j : Fin n => ω ^ j.val + (ω⁻¹) ^ j.val - 2) := by
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.ne_of_gt hn)] at hω
    exact zero_ne_one hω
  have hcomm :
      periodicLaplacian hn K * dftMat n ω =
        dftMat n ω * Matrix.diagonal (fun j : Fin n => ω ^ j.val + (ω⁻¹) ^ j.val - 2) := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hωj : (ω ^ j.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm j.val n, pow_mul, hω, one_pow]
    have hωj0 : ω ^ j.val ≠ 0 := pow_ne_zero j.val hω0
    have heig := congrFun (periodicLaplacian_mulVec_fourierVec hn hωj hωj0) i
    simp only [Matrix.mulVec, dotProduct, fourierVec, Pi.smul_apply, smul_eq_mul] at heig
    simp only [Matrix.mul_apply, dftMat, Matrix.of_apply]
    have hL :
        ∑ l : Fin n, periodicLaplacian hn K i l * ω ^ (l.val * j.val) =
          ∑ l : Fin n, periodicLaplacian hn K i l * (ω ^ j.val) ^ l.val := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm l.val j.val, pow_mul]
    rw [hL, heig, inv_pow, mul_comm i.val j.val, pow_mul, mul_comm]
  calc (dftMat n ω)⁻¹ * periodicLaplacian hn K * dftMat n ω
      = (dftMat n ω)⁻¹ * (periodicLaplacian hn K * dftMat n ω) := by rw [Matrix.mul_assoc]
    _ = (dftMat n ω)⁻¹ *
          (dftMat n ω * Matrix.diagonal (fun j : Fin n => ω ^ j.val + (ω⁻¹) ^ j.val - 2)) := by
          rw [hcomm]
    _ = ((dftMat n ω)⁻¹ * dftMat n ω) *
          Matrix.diagonal (fun j : Fin n => ω ^ j.val + (ω⁻¹) ^ j.val - 2) := by
          rw [Matrix.mul_assoc]
    _ = 1 * Matrix.diagonal (fun j : Fin n => ω ^ j.val + (ω⁻¹) ^ j.val - 2) := by
          rw [dftMat_inv_mul hω hprim hnK]
    _ = Matrix.diagonal (fun j : Fin n => ω ^ j.val + (ω⁻¹) ^ j.val - 2) :=
          Matrix.one_mul _

end STG

#print axioms STG.dft_orthogonality
#print axioms STG.dftMat_mul_inv
#print axioms STG.dftMat_inv
#print axioms STG.dft_diagonalize_circulant
#print axioms STG.dft_diagonalize_periodicLaplacian
