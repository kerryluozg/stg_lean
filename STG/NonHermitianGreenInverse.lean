import STG.DiscreteGreenInverse
import STG.AsymmetricShiftGauge
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Non-Hermitian Hatano–Nelson Discrete Green's Function Inverse (Tier A — Module 22)

承接 `STG.DiscreteGreenInverse` 与 `STG.AsymmetricShiftGauge`，在任意域 `K` 上建立开放边界
非厄米 Hatano–Nelson 负离散拉普拉斯算子 `-Δ_NH(r) = (2 * r) • I - (τ₊ + r² • τ₋)` 的显式
格林函数逆、定向指数放大律与实数域严格正性：
1. 逐元显式公式：`[G_NH(r)]_{i,j} = r⁻¹ * r^i * G_{i,j} * (r⁻¹)^j`；
2. 显式双边逆与矩阵逆主定理：`(-Δ_NH(r))⁻¹ = G_NH(r)`（当 `r ≠ 0` 且 `(n+1 : K) ≠ 0`）；
3. 非厄米定向不对称放大律：`r^(2*j) * G_NH(r)_{i,j} = r^(2*i) * G_NH(r)_{j,i}`；
4. 实数域严格正性：当 `r > 0` 时，`∀ i j, 0 < G_NH(r)_{i,j}`。
-/

/-- 非厄米开放边界负离散拉普拉斯算子：`-Δ_NH(r) = (2 * r) • I - (τ₊ + r² • τ₋)`。 -/
def negNonHermitianLaplacian (n : ℕ) {K : Type*} [Field K] (r : K) :
    Matrix (Fin n) (Fin n) K :=
  (2 * r) • (1 : Matrix (Fin n) (Fin n) K) - (tauPlus n K + (r ^ 2) • tauMinus n K)

/-- 非厄米离散格林函数矩阵：`G_NH(r) = r⁻¹ • (S(r) * G * S(r)⁻¹)`。 -/
def nonHermitianGreen (n : ℕ) {K : Type*} [Field K] (r : K) :
    Matrix (Fin n) (Fin n) K :=
  r⁻¹ • (gaugeDiag n r * discreteGreen n K * gaugeDiag n r⁻¹)

/-- 逐元显式公式：`[G_NH(r)]_{i,j} = r⁻¹ * r^i * G_{i,j} * (r⁻¹)^j`。 -/
theorem nonHermitianGreen_apply (n : ℕ) {K : Type*} [Field K] (r : K) (i j : Fin n) :
    nonHermitianGreen n r i j = r⁻¹ * (r ^ i.val) * discreteGreen n K i j * (r⁻¹ ^ j.val) := by
  unfold nonHermitianGreen
  rw [Matrix.smul_apply, smul_eq_mul]
  have hconj := gauge_conj_apply n r⁻¹ (discreteGreen n K) i j
  rw [inv_inv] at hconj
  rw [hconj]
  ring

/-- 规范相似归约引理：`S(r)⁻¹ * (-Δ_NH(r)) * S(r) = r • (-Δ_D)`（当 `r ≠ 0`）。 -/
lemma gauge_conj_negNonHermitianLaplacian (n : ℕ) {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * negNonHermitianLaplacian n r * gaugeDiag n r =
      r • (-dirichletLaplacian n K) := by
  unfold negNonHermitianLaplacian dirichletLaplacian
  rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
    gaugeDiag_inv_mul n hr, obc_hatano_nelson_symmetrization n hr]
  have h2 : (2 : Matrix (Fin n) (Fin n) K) = (2 : K) • (1 : Matrix (Fin n) (Fin n) K) := by
    calc (2 : Matrix (Fin n) (Fin n) K)
        = 1 + 1 := one_add_one_eq_two.symm
      _ = ((1 : K) + 1) • (1 : Matrix (Fin n) (Fin n) K) := by rw [add_smul, one_smul]
      _ = (2 : K) • (1 : Matrix (Fin n) (Fin n) K) := by rw [one_add_one_eq_two]
  rw [neg_sub, smul_sub, h2, smul_smul, mul_comm r 2]

/-- 右逆恒等式：`(-Δ_NH(r)) * G_NH(r) = I`（当 `r ≠ 0` 且 `(n+1 : K) ≠ 0`）。 -/
theorem negNonHermitianLaplacian_mul_green (n : ℕ) {K : Type*} [Field K] {r : K}
    (hr : r ≠ 0) (hn1 : (n + 1 : K) ≠ 0) :
    negNonHermitianLaplacian n r * nonHermitianGreen n r = 1 := by
  have hconj := gauge_conj_negNonHermitianLaplacian n hr
  have hfactor : negNonHermitianLaplacian n r =
      r • (gaugeDiag n r * (-dirichletLaplacian n K) * gaugeDiag n r⁻¹) := by
    calc negNonHermitianLaplacian n r
        = (gaugeDiag n r * gaugeDiag n r⁻¹) * negNonHermitianLaplacian n r *
            (gaugeDiag n r * gaugeDiag n r⁻¹) := by
          rw [gaugeDiag_mul_inv n hr, Matrix.one_mul, Matrix.mul_one]
      _ = gaugeDiag n r * (gaugeDiag n r⁻¹ * negNonHermitianLaplacian n r * gaugeDiag n r) *
            gaugeDiag n r⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = gaugeDiag n r * (r • (-dirichletLaplacian n K)) * gaugeDiag n r⁻¹ := by rw [hconj]
      _ = r • (gaugeDiag n r * (-dirichletLaplacian n K) * gaugeDiag n r⁻¹) := by
          rw [mul_smul_comm, smul_mul_assoc]
  rw [hfactor]
  unfold nonHermitianGreen
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hr, one_smul]
  calc gaugeDiag n r * (-dirichletLaplacian n K) * gaugeDiag n r⁻¹ *
        (gaugeDiag n r * discreteGreen n K * gaugeDiag n r⁻¹)
      = gaugeDiag n r * (-dirichletLaplacian n K) * (gaugeDiag n r⁻¹ * gaugeDiag n r) *
          discreteGreen n K * gaugeDiag n r⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = gaugeDiag n r * ((-dirichletLaplacian n K) * discreteGreen n K) *
          gaugeDiag n r⁻¹ := by
        rw [gaugeDiag_inv_mul n hr, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = gaugeDiag n r * 1 * gaugeDiag n r⁻¹ := by
        rw [neg_dirichletLaplacian_mul_green n K (by simpa using hn1)]
    _ = 1 := by rw [Matrix.mul_one, gaugeDiag_mul_inv n hr]

/-- 左逆恒等式：`G_NH(r) * (-Δ_NH(r)) = I`（当 `r ≠ 0` 且 `(n+1 : K) ≠ 0`）。 -/
theorem green_mul_negNonHermitianLaplacian (n : ℕ) {K : Type*} [Field K] {r : K}
    (hr : r ≠ 0) (hn1 : (n + 1 : K) ≠ 0) :
    nonHermitianGreen n r * negNonHermitianLaplacian n r = 1 := by
  have hconj := gauge_conj_negNonHermitianLaplacian n hr
  have hfactor : negNonHermitianLaplacian n r =
      r • (gaugeDiag n r * (-dirichletLaplacian n K) * gaugeDiag n r⁻¹) := by
    calc negNonHermitianLaplacian n r
        = (gaugeDiag n r * gaugeDiag n r⁻¹) * negNonHermitianLaplacian n r *
            (gaugeDiag n r * gaugeDiag n r⁻¹) := by
          rw [gaugeDiag_mul_inv n hr, Matrix.one_mul, Matrix.mul_one]
      _ = gaugeDiag n r * (gaugeDiag n r⁻¹ * negNonHermitianLaplacian n r * gaugeDiag n r) *
            gaugeDiag n r⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = gaugeDiag n r * (r • (-dirichletLaplacian n K)) * gaugeDiag n r⁻¹ := by rw [hconj]
      _ = r • (gaugeDiag n r * (-dirichletLaplacian n K) * gaugeDiag n r⁻¹) := by
          rw [mul_smul_comm, smul_mul_assoc]
  rw [hfactor]
  unfold nonHermitianGreen
  rw [smul_mul_smul_comm, inv_mul_cancel₀ hr, one_smul]
  calc gaugeDiag n r * discreteGreen n K * gaugeDiag n r⁻¹ *
        (gaugeDiag n r * (-dirichletLaplacian n K) * gaugeDiag n r⁻¹)
      = gaugeDiag n r * discreteGreen n K * (gaugeDiag n r⁻¹ * gaugeDiag n r) *
          (-dirichletLaplacian n K) * gaugeDiag n r⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = gaugeDiag n r * (discreteGreen n K * (-dirichletLaplacian n K)) *
          gaugeDiag n r⁻¹ := by
        rw [gaugeDiag_inv_mul n hr, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = gaugeDiag n r * 1 * gaugeDiag n r⁻¹ := by
        rw [green_mul_neg_dirichletLaplacian n K (by simpa using hn1)]
    _ = 1 := by rw [Matrix.mul_one, gaugeDiag_mul_inv n hr]

/-- 显式矩阵逆主定理：`(-Δ_NH(r))⁻¹ = G_NH(r)`（当 `r ≠ 0` 且 `(n+1 : K) ≠ 0`）。 -/
theorem negNonHermitianLaplacian_inv (n : ℕ) {K : Type*} [Field K] {r : K}
    (hr : r ≠ 0) (hn1 : (n + 1 : K) ≠ 0) :
    (negNonHermitianLaplacian n r)⁻¹ = nonHermitianGreen n r :=
  Matrix.inv_eq_right_inv (negNonHermitianLaplacian_mul_green n hr hn1)

/-- 非厄米定向不对称放大律：`r^(2*j) * G_NH(r)_{i,j} = r^(2*i) * G_NH(r)_{j,i}`。 -/
theorem nonHermitianGreen_asymmetry_law (n : ℕ) {K : Type*} [Field K] {r : K}
    (hr : r ≠ 0) (i j : Fin n) :
    (r ^ (2 * j.val)) * nonHermitianGreen n r i j =
      (r ^ (2 * i.val)) * nonHermitianGreen n r j i := by
  rw [nonHermitianGreen_apply, nonHermitianGreen_apply]
  have hsymm : discreteGreen n K i j = discreteGreen n K j i := by
    have htr := congrFun (congrFun (discreteGreen_transpose n K) i) j
    simpa [Matrix.transpose_apply] using htr.symm
  rw [hsymm, two_mul, two_mul, pow_add, pow_add, inv_pow, inv_pow]
  field_simp

/-- 实数域严格正性：当 `r > 0` 时，`∀ i j, 0 < G_NH(r)_{i,j}`。 -/
theorem nonHermitianGreen_pos (n : ℕ) {r : ℝ} (hr : 0 < r) (i j : Fin n) :
    0 < nonHermitianGreen n r i j := by
  rw [nonHermitianGreen_apply]
  have hG : 0 < discreteGreen n ℝ i j := by apply discreteGreen_pos
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  positivity

end STG

#print axioms STG.nonHermitianGreen_apply
#print axioms STG.negNonHermitianLaplacian_mul_green
#print axioms STG.green_mul_negNonHermitianLaplacian
#print axioms STG.negNonHermitianLaplacian_inv
#print axioms STG.nonHermitianGreen_asymmetry_law
#print axioms STG.nonHermitianGreen_pos
