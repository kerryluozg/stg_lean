import STG.PeriodicShiftClosure
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Asymmetric Shift Gauge Transformation & OBC/PBC Obstruction (Tier A — Module 18)

承接 `STG.TauShiftDefect` 与 `STG.PeriodicShiftClosure`，在任意域 `K` 上建立非对称跃迁算子
（Hatano–Nelson 模型）的指数规范变换 `S(r) = diag(r^0, r^1, ..., r^{n-1})` 与边界对称化障碍：
1. 规范矩阵逆：`S(r) * S(r⁻¹) = S(r⁻¹) * S(r) = I`（当 `r ≠ 0`）；
2. 开放边界对称化定理：`S(r)⁻¹ * (τ₊ + r² • τ₋) * S(r) = r • (τ₊ + τ₋)`；
3. 周期边界规范障碍定理：`S(r)⁻¹ * C * S(r) = r • τ₊ + (r⁻¹)^(n-1) • E_{n-1,0}`；
4. 周期规范相容充要刻画：`S(r)⁻¹ * C * S(r) = r • C ↔ r^n = 1`。
-/

/-- 指数对角规范矩阵：`S(r) = diag(r^0, r^1, ..., r^{n-1})`。 -/
def gaugeDiag (n : ℕ) {K : Type*} [Field K] (r : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i : Fin n => r ^ i.val

/-- 右逆：`S(r) * S(r⁻¹) = I`（当 `r ≠ 0`）。 -/
theorem gaugeDiag_mul_inv (n : ℕ) {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    gaugeDiag n r * gaugeDiag n r⁻¹ = 1 := by
  ext i j
  unfold gaugeDiag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, inv_pow]
    field_simp
  · simp [hij]

/-- 左逆：`S(r⁻¹) * S(r) = I`（当 `r ≠ 0`）。 -/
theorem gaugeDiag_inv_mul (n : ℕ) {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * gaugeDiag n r = 1 := by
  ext i j
  unfold gaugeDiag
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, inv_pow]
    field_simp
  · simp [hij]

/-- 指数对角规范共轭逐元公式：`[S(r)⁻¹ * A * S(r)]_{i,j} = (r⁻¹)^i * A_{i,j} * r^j`。 -/
lemma gauge_conj_apply (n : ℕ) {K : Type*} [Field K] (r : K)
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (gaugeDiag n r⁻¹ * A * gaugeDiag n r) i j =
      (r⁻¹ ^ i.val) * A i j * (r ^ j.val) := by
  simp only [Matrix.mul_apply, gaugeDiag, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk, Ne.symm hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro l _ hl
    simp [hl, Ne.symm hl]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- 前移算子规范变换律：`S(r)⁻¹ * τ₊ * S(r) = r • τ₊`。 -/
theorem gauge_conj_tauPlus (n : ℕ) {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * tauPlus n K * gaugeDiag n r = r • tauPlus n K := by
  ext i j
  rw [gauge_conj_apply, Matrix.smul_apply, smul_eq_mul]
  unfold tauPlus
  simp only [Matrix.of_apply]
  by_cases hij : i.val + 1 = j.val
  · simp only [hij, ↓reduceIte, mul_one]
    rw [← hij, pow_succ, inv_pow]
    field_simp
  · simp [hij]

/-- 后移算子规范变换律：`S(r)⁻¹ * τ₋ * S(r) = r⁻¹ • τ₋`。 -/
theorem gauge_conj_tauMinus (n : ℕ) {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * tauMinus n K * gaugeDiag n r = r⁻¹ • tauMinus n K := by
  ext i j
  rw [gauge_conj_apply, Matrix.smul_apply, smul_eq_mul]
  unfold tauMinus
  simp only [Matrix.of_apply]
  by_cases hij : j.val + 1 = i.val
  · simp only [hij, ↓reduceIte, mul_one]
    rw [← hij, pow_succ, inv_pow]
    field_simp
  · simp [hij]

/-- 开放边界 Hatano–Nelson 对称化定理：`S(r)⁻¹ * (τ₊ + r² • τ₋) * S(r) = r • (τ₊ + τ₋)`。 -/
theorem obc_hatano_nelson_symmetrization (n : ℕ) {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * (tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r =
      r • (tauPlus n K + tauMinus n K) := by
  have hdist :
      gaugeDiag n r⁻¹ * (tauPlus n K + (r ^ 2) • tauMinus n K) * gaugeDiag n r =
        gaugeDiag n r⁻¹ * tauPlus n K * gaugeDiag n r +
          (r ^ 2) • (gaugeDiag n r⁻¹ * tauMinus n K * gaugeDiag n r) := by
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [hdist, gauge_conj_tauPlus n hr, gauge_conj_tauMinus n hr, smul_smul, smul_add]
  congr 1
  congr 1
  field_simp

/-- 跨边界缝合项规范变换律：`S(r)⁻¹ * E_{n-1,0} * S(r) = (r⁻¹)^(n-1) • E_{n-1,0}`。 -/
theorem gauge_conj_sutureMat {n : ℕ} (hn : 0 < n) {K : Type*} [Field K] (r : K) :
    gaugeDiag n r⁻¹ * sutureMat hn K * gaugeDiag n r =
      (r⁻¹ ^ (n - 1)) • sutureMat hn K := by
  ext i j
  rw [gauge_conj_apply, Matrix.smul_apply, smul_eq_mul]
  unfold sutureMat
  simp only [Matrix.of_apply]
  by_cases h : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ∧ j = ⟨0, hn⟩
  · rcases h with ⟨hi, hj⟩
    subst hi; subst hj
    simp
  · simp [h]

/-- 周期边界规范障碍定理：`S(r)⁻¹ * C * S(r) = r • τ₊ + (r⁻¹)^(n-1) • E_{n-1,0}`。 -/
theorem pbc_cyclicShift_gauge_obstruction {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * cyclicShift hn K * gaugeDiag n r =
      r • tauPlus n K + (r⁻¹ ^ (n - 1)) • sutureMat hn K := by
  unfold cyclicShift
  rw [mul_add, add_mul, gauge_conj_tauPlus n hr, gauge_conj_sutureMat hn r]

/-- 周期规范相容充要刻画：当且仅当 `r^n = 1` 时，跨边界规范因子与体块因子匹配
    `S(r)⁻¹ * C * S(r) = r • C`（否则非厄米趋肤模式在边界处发生相似破缺）。 -/
theorem pbc_cyclicShift_gauge_compatible_iff {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {r : K} (hr : r ≠ 0) :
    gaugeDiag n r⁻¹ * cyclicShift hn K * gaugeDiag n r = r • cyclicShift hn K ↔
      r ^ n = 1 := by
  rw [pbc_cyclicShift_gauge_obstruction hn hr]
  have hrhs : r • cyclicShift hn K = r • tauPlus n K + r • sutureMat hn K := by
    unfold cyclicShift
    rw [smul_add]
  rw [hrhs]
  constructor
  · intro h
    have hsut : (r⁻¹ ^ (n - 1)) • sutureMat hn K = r • sutureMat hn K :=
      add_left_cancel h
    have hentry := congrFun (congrFun hsut ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ⟨0, hn⟩
    simp only [Matrix.smul_apply, sutureMat, Matrix.of_apply, and_self, ↓reduceIte,
      smul_eq_mul, mul_one] at hentry
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    rw [hn_eq, pow_succ]
    calc r ^ (n - 1) * r
        = r ^ (n - 1) * (r⁻¹ ^ (n - 1)) := by rw [hentry]
      _ = r ^ (n - 1) * (r ^ (n - 1))⁻¹ := by rw [inv_pow]
      _ = 1 := by field_simp
  · intro hrn
    congr 1
    congr 1
    rw [inv_pow]
    field_simp
    rw [← pow_succ, Nat.sub_add_cancel hn, hrn]

end STG

#print axioms STG.gaugeDiag_mul_inv
#print axioms STG.gaugeDiag_inv_mul
#print axioms STG.gauge_conj_tauPlus
#print axioms STG.gauge_conj_tauMinus
#print axioms STG.obc_hatano_nelson_symmetrization
#print axioms STG.gauge_conj_sutureMat
#print axioms STG.pbc_cyclicShift_gauge_obstruction
#print axioms STG.pbc_cyclicShift_gauge_compatible_iff
