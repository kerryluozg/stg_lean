import STG.CirculantSpectrum
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Algebraic Discrete Fourier Unitarity & Diagonalization (Tier A — Module 25)

在任意含本原 `n` 次单位根 `ω` 且 `n ≠ 0` 的域 `K` 上，建立纯代数离散傅里叶变换矩阵 `F` 与
逆变换矩阵 `F⁻¹` 的严格正交归一性、双边逆矩阵恒等式，以及循环矩阵与周期拉普拉斯算子的谱对角化：
1. 本原单位根正交关系：`∑ j, ω^(k*j) * (ω⁻¹)^(j*l) = δ_{k,l} * n`；
2. 傅里叶变换矩阵双边逆：`F * F⁻¹ = 1` 且 `F⁻¹ * F = 1`；
3. 循环矩阵代数对角化：`F⁻¹ * Circ(c) * F = diag(λ_c)`；
4. 周期离散拉普拉斯算子谱对角化：`F⁻¹ * Δ_P * F = diag(ω^k + ω^(-k) - 2)`。
-/

/-- 离散傅里叶正变换矩阵：`F_{i,j} = ω ^ (i * j)`。 -/
def dftMat {n : ℕ} (_hn : 0 < n) {K : Type*} [CommRing K] (ω : K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => ω ^ (i.val * j.val)

/-- 离散傅里叶逆变换矩阵：`F⁻¹_{i,j} = n⁻¹ * (ω⁻¹) ^ (i * j)`。 -/
def dftInvMat {n : ℕ} (_hn : 0 < n) {K : Type*} [Field K] (ω : K) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => (n : K)⁻¹ * (ω⁻¹) ^ (i.val * j.val)

/-- 循环矩阵在 `k` 阶傅里叶模上的特征值：`λ_k(c) = ∑ m, c_m * (ω^k)^m`。 -/
def circulantEigval {n : ℕ} {K : Type*} [CommRing K] (ω : K) (c : Fin n → K)
    (k : Fin n) : K :=
  ∑ m : Fin n, c m * (ω ^ k.val) ^ m.val

/-- 周期拉普拉斯算子在 `k` 阶傅里叶模上的特征值：`μ_k = ω^k + (ω^k)⁻¹ - 2`。 -/
def laplacianEigval {n : ℕ} {K : Type*} [Field K] (ω : K) (k : Fin n) : K :=
  ω ^ k.val + (ω ^ k.val)⁻¹ - 2

/-- 若 `0 < n` 且 `ω^n = 1`，则 `ω ≠ 0`。 -/
lemma root_ne_zero {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] {ω : K} (hω : ω ^ n = 1) :
    ω ≠ 0 := by
  intro h0
  rw [h0, zero_pow (Nat.ne_of_gt hn)] at hω
  exact zero_ne_one hω

/-- 非平凡 `n` 次单位根几何级数消没引理：若 `ζ^n = 1` 且 `ζ ≠ 1`，则 `∑ j : Fin n, ζ^j = 0`。 -/
lemma geom_sum_root_eq_zero {n : ℕ} (_hn : 0 < n) {K : Type*} [Field K]
    {ζ : K} (hζn : ζ ^ n = 1) (hζ1 : ζ ≠ 1) :
    ∑ j : Fin n, ζ ^ j.val = 0 := by
  have hsub : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ1
  suffices h : (ζ - 1) * ∑ j : Fin n, ζ ^ j.val = 0 from
    (mul_eq_zero.mp h).resolve_left hsub
  rw [Finset.mul_sum]
  have hteles : ∀ j : Fin n, (ζ - 1) * ζ ^ j.val = ζ ^ (j.val + 1) - ζ ^ j.val := by
    intro j
    rw [sub_mul, one_mul, pow_succ']
  simp_rw [hteles]
  rw [Fin.sum_univ_eq_sum_range (fun m => ζ ^ (m + 1) - ζ ^ m) n]
  rw [Finset.sum_range_sub (fun m => ζ ^ m) n]
  rw [hζn, pow_zero, sub_self]

/-- 代数离散傅里叶正交性定理：
    若 `ω` 为域 `K` 中的本原 `n` 次单位根，则 `∑ j, ω^(k*j) * (ω⁻¹)^(j*l) = δ_{k,l} * n`。 -/
theorem dft_orthogonality {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {ω : K} (hω : ω ^ n = 1) (hprim : ∀ d : ℕ, 0 < d → d < n → ω ^ d ≠ 1)
    (k l : Fin n) :
    ∑ j : Fin n, ω ^ (k.val * j.val) * (ω⁻¹) ^ (j.val * l.val) =
      if k = l then (n : K) else 0 := by
  have hω0 : ω ≠ 0 := root_ne_zero hn hω
  have hterm : ∀ j : Fin n,
      ω ^ (k.val * j.val) * (ω⁻¹) ^ (j.val * l.val) =
        (ω ^ k.val * (ω⁻¹) ^ l.val) ^ j.val := by
    intro j
    rw [pow_mul, mul_comm j.val l.val, pow_mul, ← mul_pow]
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hζ : ω ^ k.val * (ω⁻¹) ^ k.val = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hω0, one_pow]
    simp only [hterm, hζ, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  · rw [if_neg hkl]
    have hinvω : (ω⁻¹) ^ n = 1 := by
      have h1 : (ω⁻¹ * ω) ^ n = 1 := by rw [inv_mul_cancel₀ hω0, one_pow]
      rwa [mul_pow, hω, mul_one] at h1
    have hζn : (ω ^ k.val * (ω⁻¹) ^ l.val) ^ n = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm k.val n, pow_mul, hω, one_pow, one_mul,
        ← pow_mul, mul_comm l.val n, pow_mul, hinvω, one_pow]
    have hζ1 : ω ^ k.val * (ω⁻¹) ^ l.val ≠ 1 := by
      intro h1
      have heq_pow : ω ^ k.val = ω ^ l.val := by
        have hmul := congrArg (fun x => x * ω ^ l.val) h1
        rw [one_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ hω0, one_pow, mul_one] at hmul
        exact hmul
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
      · have hsplit : l.val = k.val + (l.val - k.val) := (Nat.add_sub_of_le (Nat.le_of_lt hlt)).symm
        rw [hsplit, pow_add] at heq_pow
        have hcancel : 1 = ω ^ (l.val - k.val) :=
          mul_left_cancel₀ (pow_ne_zero k.val hω0) (by simpa [mul_one] using heq_pow)
        exact hprim (l.val - k.val) (by omega) (by omega) hcancel.symm
      · have hsplit : k.val = l.val + (k.val - l.val) := (Nat.add_sub_of_le (Nat.le_of_lt hgt)).symm
        rw [hsplit, pow_add] at heq_pow
        have hcancel : ω ^ (k.val - l.val) = 1 :=
          mul_left_cancel₀ (pow_ne_zero l.val hω0) (by simpa [mul_one] using heq_pow)
        exact hprim (k.val - l.val) (by omega) (by omega) hcancel
    simp only [hterm]
    exact geom_sum_root_eq_zero hn hζn hζ1

/-- 离散傅里叶右逆定理：`F * F⁻¹ = 1`。 -/
theorem dftMat_mul_inv {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] (hnK : (n : K) ≠ 0)
    {ω : K} (hω : ω ^ n = 1) (hprim : ∀ d : ℕ, 0 < d → d < n → ω ^ d ≠ 1) :
    dftMat hn ω * dftInvMat hn ω = 1 := by
  ext i j
  simp only [Matrix.mul_apply, dftMat, dftInvMat, Matrix.one_apply]
  have hsum : ∑ k : Fin n, ω ^ (i.val * k.val) * ((n : K)⁻¹ * (ω⁻¹) ^ (k.val * j.val)) =
      (n : K)⁻¹ * ∑ k : Fin n, ω ^ (i.val * k.val) * (ω⁻¹) ^ (k.val * j.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, dft_orthogonality hn hω hprim i j]
  split_ifs
  · exact inv_mul_cancel₀ hnK
  · exact mul_zero _

/-- 离散傅里叶左逆定理：`F⁻¹ * F = 1`。 -/
theorem dftMat_inv {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] (hnK : (n : K) ≠ 0)
    {ω : K} (hω : ω ^ n = 1) (hprim : ∀ d : ℕ, 0 < d → d < n → ω ^ d ≠ 1) :
    dftInvMat hn ω * dftMat hn ω = 1 := by
  ext i j
  simp only [Matrix.mul_apply, dftMat, dftInvMat, Matrix.one_apply]
  have hsum : ∑ k : Fin n, ((n : K)⁻¹ * (ω⁻¹) ^ (i.val * k.val)) * ω ^ (k.val * j.val) =
      (n : K)⁻¹ * ∑ k : Fin n, ω ^ (j.val * k.val) * (ω⁻¹) ^ (k.val * i.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by
      rw [mul_comm i.val k.val, mul_comm k.val j.val]
      ring
  rw [hsum, dft_orthogonality hn hω hprim j i]
  split_ifs with hji hij hij
  · exact inv_mul_cancel₀ hnK
  · exact absurd hji.symm hij
  · exact absurd hij.symm hji
  · exact mul_zero _

/-- 循环矩阵傅里叶谱对角化定理：`F⁻¹ * Circ(c) * F = diag(λ_c)`。 -/
theorem dft_diagonalize_circulant {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] (hnK : (n : K) ≠ 0)
    {ω : K} (hω : ω ^ n = 1) (hprim : ∀ d : ℕ, 0 < d → d < n → ω ^ d ≠ 1)
    (c : Fin n → K) :
    dftInvMat hn ω * circulant hn c * dftMat hn ω =
      Matrix.diagonal (circulantEigval ω c) := by
  have hcomm : circulant hn c * dftMat hn ω =
      dftMat hn ω * Matrix.diagonal (circulantEigval ω c) := by
    ext i k
    simp only [Matrix.mul_apply, dftMat]
    have hωk : (ω ^ k.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm k.val n, pow_mul, hω, one_pow]
    have hcol : ∑ j : Fin n, circulant hn c i j * ω ^ (j.val * k.val) =
        (circulant hn c).mulVec (fourierVec n (ω ^ k.val)) i := by
      simp only [Matrix.mulVec, dotProduct, fourierVec]
      refine Finset.sum_congr rfl fun j _ => by
        rw [mul_comm j.val k.val, pow_mul]
    rw [hcol, congrFun (circulant_mulVec_fourierVec hn c hωk) i]
    simp only [Pi.smul_apply, smul_eq_mul, fourierVec]
    symm
    rw [Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq, mul_comm i.val k.val, pow_mul, mul_comm]
      rfl
    · intro j _ hj
      rw [Matrix.diagonal_apply_ne _ hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, dftMat_inv hn hnK hω hprim, Matrix.one_mul]

/-- 周期离散拉普拉斯算子傅里叶谱对角化定理：`F⁻¹ * Δ_P * F = diag(ω^k + (ω^k)⁻¹ - 2)`。 -/
theorem dft_diagonalize_periodicLaplacian {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (hnK : (n : K) ≠ 0) {ω : K} (hω : ω ^ n = 1)
    (hprim : ∀ d : ℕ, 0 < d → d < n → ω ^ d ≠ 1) :
    dftInvMat hn ω * periodicLaplacian hn K * dftMat hn ω =
      Matrix.diagonal (laplacianEigval ω) := by
  have hω0 : ω ≠ 0 := root_ne_zero hn hω
  have hcomm : periodicLaplacian hn K * dftMat hn ω =
      dftMat hn ω * Matrix.diagonal (laplacianEigval ω) := by
    ext i k
    simp only [Matrix.mul_apply, dftMat]
    have hωk : (ω ^ k.val) ^ n = 1 := by
      rw [← pow_mul, mul_comm k.val n, pow_mul, hω, one_pow]
    have hωk0 : ω ^ k.val ≠ 0 := pow_ne_zero k.val hω0
    have hcol : ∑ j : Fin n, periodicLaplacian hn K i j * ω ^ (j.val * k.val) =
        (periodicLaplacian hn K).mulVec (fourierVec n (ω ^ k.val)) i := by
      simp only [Matrix.mulVec, dotProduct, fourierVec]
      refine Finset.sum_congr rfl fun j _ => by
        rw [mul_comm j.val k.val, pow_mul]
    rw [hcol, congrFun (periodicLaplacian_mulVec_fourierVec hn hωk hωk0) i]
    simp only [Pi.smul_apply, smul_eq_mul, fourierVec]
    symm
    rw [Finset.sum_eq_single k]
    · rw [Matrix.diagonal_apply_eq, mul_comm i.val k.val, pow_mul, mul_comm]
      rfl
    · intro j _ hj
      rw [Matrix.diagonal_apply_ne _ hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, dftMat_inv hn hnK hω hprim, Matrix.one_mul]

end STG

#print axioms STG.dft_orthogonality
#print axioms STG.dftMat_mul_inv
#print axioms STG.dftMat_inv
#print axioms STG.dft_diagonalize_circulant
#print axioms STG.dft_diagonalize_periodicLaplacian
