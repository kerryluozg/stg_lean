import STG.AsymmetricShiftGauge
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Non-Hermitian Twisted-Boundary Isospectrality & Skin Eigenmodes (Tier A — Module 19)

承接 `STG.PeriodicShiftClosure` 与 `STG.AsymmetricShiftGauge`，在任意域 `K` (`r ≠ 0`) 上建立
广义布里渊区 (GBZ) 扭曲周期边界规范消除、特征多项式等谱定理与非厄米趋肤局域化本征模构造：
1. 扭曲周期边界规范消除：`S(r)⁻¹ * C_twist(r) * S(r) = r • C`；
2. 开放边界 Hatano–Nelson 特征多项式实谱还原：`charpoly(τ₊ + r² • τ₋) = charpoly(r • (τ₊ + τ₋))`；
3. 扭曲周期边界 (GBZ) 特征多项式等谱定理：
   `charpoly(C_twist(r) + r² • C_twist(r⁻¹)ᵀ) = charpoly(r • (C + Cᵀ))`；
4. 非厄米趋肤局域化本征模构造：`(τ₊ + τ₋) *ᵥ v = λ • v → (τ₊ + r² • τ₋) *ᵥ (S(r) *ᵥ v) = (r * λ) • (S(r) *ᵥ v)`。
-/

/-- 携带广义布里渊区 (GBZ) 扭曲穿刺因子的周期循环移位算子：
    `C_twist(r) = τ₊ + r^n • E_{n-1,0}`。 -/
def twistedCyclicShift {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] (r : K) :
    Matrix (Fin n) (Fin n) K :=
  tauPlus n K + (r ^ n) • sutureMat hn K

/-- 扭曲边界规范消除定理：`S(r)⁻¹ * C_twist(r) * S(r) = r • C`（当 `r ≠ 0`）。 -/
theorem twistedCyclicShift_gauge_recovery {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * twistedCyclicShift hn r * gaugeDiag n r = r • cyclicShift hn K := by
  unfold twistedCyclicShift cyclicShift
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    gauge_conj_tauPlus n hr, gauge_conj_sutureMat hn r, smul_smul, smul_add]
  congr 1
  congr 1
  rw [inv_pow]
  have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  calc r ^ n * (r ^ (n - 1))⁻¹
      = (r ^ (n - 1) * r) * (r ^ (n - 1))⁻¹ := by rw [← pow_succ, hn_eq]
    _ = r * (r ^ (n - 1) * (r ^ (n - 1))⁻¹) := by ring
    _ = r := by field_simp

/-- 扭曲循环移位转置共轭律：`S(r)⁻¹ * C_twist(r⁻¹)ᵀ * S(r) = r⁻¹ • Cᵀ`（当 `r ≠ 0`）。 -/
theorem twistedCyclicShift_transpose_gauge_recovery {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * (twistedCyclicShift hn r⁻¹)ᵀ * gaugeDiag n r =
      r⁻¹ • (cyclicShift hn K)ᵀ := by
  have hrec := twistedCyclicShift_gauge_recovery hn (inv_ne_zero hr)
  rw [inv_inv] at hrec
  have htr := congrArg Matrix.transpose hrec
  have hdiag_tr : ∀ x : K, (gaugeDiag n x)ᵀ = gaugeDiag n x := fun x =>
    Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hdiag_tr r, hdiag_tr r⁻¹,
    Matrix.transpose_smul, ← mul_assoc] at htr
  exact htr

/-- 通用相似特征多项式不变引理：若 `P_inv * P = 1` 且 `P_inv * A * P = B`，
    则 `A.charpoly = B.charpoly`（基于 `Matrix.charpoly_mul_comm`）。 -/
lemma charpoly_eq_of_similar {n : ℕ} {K : Type*} [CommRing K]
    (P P_inv A B : Matrix (Fin n) (Fin n) K)
    (hinv : P * P_inv = 1) (hsim : P_inv * A * P = B) :
    A.charpoly = B.charpoly := by
  calc A.charpoly
      = (1 * A).charpoly := by rw [Matrix.one_mul]
    _ = ((P * P_inv) * A).charpoly := by rw [hinv]
    _ = (P * (P_inv * A)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((P_inv * A) * P).charpoly := Matrix.charpoly_mul_comm P (P_inv * A)
    _ = B.charpoly := by rw [hsim]

/-- 开放边界 Hatano–Nelson 特征多项式实谱还原定理：
    `charpoly(τ₊ + r² • τ₋) = charpoly(r • (τ₊ + τ₋))`。 -/
theorem obc_hatano_nelson_charpoly {n : ℕ} {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    (tauPlus n K + (r ^ 2) • tauMinus n K).charpoly =
      (r • (tauPlus n K + tauMinus n K)).charpoly :=
  charpoly_eq_of_similar (gaugeDiag n r) (gaugeDiag n r⁻¹) _ _
    (gaugeDiag_mul_inv n hr) (obc_hatano_nelson_symmetrization n hr)

/-- 扭曲周期边界 (GBZ) 特征多项式等谱定理：
    `charpoly(C_twist(r) + r² • C_twist(r⁻¹)ᵀ) = charpoly(r • (C + Cᵀ))`。 -/
theorem gbz_twisted_pbc_charpoly {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) :
    (twistedCyclicShift hn r + (r ^ 2) • (twistedCyclicShift hn r⁻¹)ᵀ).charpoly =
      (r • (cyclicShift hn K + (cyclicShift hn K)ᵀ)).charpoly := by
  have hconj :
      gaugeDiag n r⁻¹ * (twistedCyclicShift hn r + (r ^ 2) • (twistedCyclicShift hn r⁻¹)ᵀ) *
        gaugeDiag n r = r • (cyclicShift hn K + (cyclicShift hn K)ᵀ) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      twistedCyclicShift_gauge_recovery hn hr,
      twistedCyclicShift_transpose_gauge_recovery hn hr, smul_smul, smul_add]
    congr 1
    congr 1
    field_simp
  exact charpoly_eq_of_similar (gaugeDiag n r) (gaugeDiag n r⁻¹) _ _
    (gaugeDiag_mul_inv n hr) hconj

/-- 非厄米趋肤局域化本征模构造：
    若 `(τ₊ + τ₋) *ᵥ v = λ • v`，则指数加权向量 `S(r) *ᵥ v` 是 `τ₊ + r² • τ₋` 的
    严格本征向量，对应特征值 `r * λ`。 -/
theorem obc_skin_eigenmode_localization {n : ℕ} {K : Type*} [Field K]
    {r lam : K} (hr : r ≠ 0) {v : Fin n → K}
    (hv : (tauPlus n K + tauMinus n K).mulVec v = lam • v) :
    (tauPlus n K + (r ^ 2) • tauMinus n K).mulVec (gaugeDiag n r *ᵥ v) =
      (r * lam) • (gaugeDiag n r *ᵥ v) := by
  have hsim := obc_hatano_nelson_symmetrization n hr
  have h1 :
      (gaugeDiag n r⁻¹ * (tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r) *ᵥ v =
        (r * lam) • v := by
    rw [hsim, Matrix.smul_mulVec, hv, smul_smul]
  have h2 :
      gaugeDiag n r *ᵥ
        ((gaugeDiag n r⁻¹ * (tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r) *ᵥ v) =
        gaugeDiag n r *ᵥ ((r * lam) • v) := congrArg (gaugeDiag n r).mulVec h1
  calc (tauPlus n K + (r ^ 2) • tauMinus n K).mulVec (gaugeDiag n r *ᵥ v)
      = (1 * ((tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r)) *ᵥ v := by
          rw [Matrix.one_mul, Matrix.mulVec_mulVec]
    _ = ((gaugeDiag n r * gaugeDiag n r⁻¹) *
          ((tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r)) *ᵥ v := by
          rw [gaugeDiag_mul_inv n hr]
    _ = gaugeDiag n r *ᵥ
          ((gaugeDiag n r⁻¹ * (tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r) *ᵥ v) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = gaugeDiag n r *ᵥ ((r * lam) • v) := h2
    _ = (r * lam) • (gaugeDiag n r *ᵥ v) := Matrix.mulVec_smul _ _ _

end STG

#print axioms STG.twistedCyclicShift_gauge_recovery
#print axioms STG.twistedCyclicShift_transpose_gauge_recovery
#print axioms STG.obc_hatano_nelson_charpoly
#print axioms STG.gbz_twisted_pbc_charpoly
#print axioms STG.obc_skin_eigenmode_localization
