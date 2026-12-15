import STG.PeriodicLaplacian
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Circulant Commutative Algebra & Algebraic Discrete Fourier Spectrum (Tier A — Module 24)

承接 `STG.PeriodicShiftClosure` 与 `STG.PeriodicLaplacian`，脱离复指数分析依赖，在任意含 `n` 次
单位根 `ω`（`ω^n = 1`）的交换环/域 `K` 上建立纯代数离散傅里叶本征模与循环矩阵交换代数：
1. 循环移位精确本征方程：`C *ᵥ v_ω = ω • v_ω` 与 `Cᵀ *ᵥ v_ω = ω⁻¹ • v_ω`；
2. 周期拉普拉斯精确傅里叶色散关系：`Δ_P *ᵥ v_ω = (ω + ω⁻¹ - 2) • v_ω`；
3. 任意循环矩阵傅里叶特征值定理：`Circ(c) *ᵥ v_ω = (∑ k, c k * ω^k) • v_ω`；
4. 循环矩阵交换子代数：`Circ(c) * Circ(d) = Circ(d) * Circ(c)`。
-/

/-- 代数离散傅里叶本征向量：`fourierVec n ω j = ω ^ j.val`。 -/
def fourierVec (n : ℕ) {K : Type*} [CommRing K] (ω : K) : Fin n → K :=
  fun j => ω ^ j.val

/-- 循环矩阵构造：`circulant hn c = ∑ k : Fin n, c k • (cyclicShift hn K) ^ k.val`。 -/
def circulant {n : ℕ} (hn : 0 < n) {K : Type*} [CommRing K] (c : Fin n → K) :
    Matrix (Fin n) (Fin n) K :=
  ∑ k : Fin n, c k • (cyclicShift hn K) ^ k.val

/-- 循环移位算子的精确傅里叶本征方程：若 `ω^n = 1`，则 `C *ᵥ v_ω = ω • v_ω`。 -/
theorem cyclicShift_mulVec_fourierVec {n : ℕ} (hn : 0 < n) {K : Type*} [CommRing K]
    {ω : K} (hω : ω ^ n = 1) :
    (cyclicShift hn K).mulVec (fourierVec n ω) = ω • fourierVec n ω := by
  ext i
  simp only [Matrix.mulVec, dotProduct, cyclicShift_apply, Pi.smul_apply,
    smul_eq_mul, fourierVec]
  by_cases hi : i.val + 1 < n
  · let j₀ : Fin n := ⟨i.val + 1, hi⟩
    have hmain :
        (if (i.val + 1) % n = j₀.val then (1 : K) else 0) * ω ^ j₀.val = ω * ω ^ i.val := by
      have hmod : (i.val + 1) % n = j₀.val := Nat.mod_eq_of_lt hi
      rw [if_pos hmod, one_mul]
      exact (pow_succ' ω i.val).symm
    rw [Finset.sum_eq_single j₀]
    · exact hmain
    · intro j _ hj
      have hjv : (i.val + 1) % n ≠ j.val := by
        rw [Nat.mod_eq_of_lt hi]
        exact fun h => hj (Fin.ext h.symm)
      rw [if_neg hjv, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · let j₀ : Fin n := ⟨0, hn⟩
    have hi_eq : i.val + 1 = n := by omega
    have hmain :
        (if (i.val + 1) % n = j₀.val then (1 : K) else 0) * ω ^ j₀.val = ω * ω ^ i.val := by
      have hmod : (i.val + 1) % n = j₀.val := by
        dsimp only [j₀]
        rw [hi_eq, Nat.mod_self]
      rw [if_pos hmod, one_mul]
      dsimp only [j₀]
      rw [pow_zero, ← pow_succ', hi_eq, hω]
    rw [Finset.sum_eq_single j₀]
    · exact hmain
    · intro j _ hj
      have hjv : (i.val + 1) % n ≠ j.val := by
        rw [hi_eq, Nat.mod_self]
        exact fun h => hj (Fin.ext h.symm)
      rw [if_neg hjv, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₀) h

/-- 转置循环移位算子的精确傅里叶本征方程：若 `ω^n = 1` 且 `ω ≠ 0`，
    则 `Cᵀ *ᵥ v_ω = ω⁻¹ • v_ω`。 -/
theorem cyclicShift_transpose_mulVec_fourierVec {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {ω : K} (hω : ω ^ n = 1) (hω0 : ω ≠ 0) :
    (cyclicShift hn K)ᵀ.mulVec (fourierVec n ω) = ω⁻¹ • fourierVec n ω := by
  have h1 := congrArg (cyclicShift hn K)ᵀ.mulVec (cyclicShift_mulVec_fourierVec hn hω)
  rw [Matrix.mulVec_mulVec, cyclicShift_transpose_mul hn K, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h1
  have h2 := congrArg (fun v => ω⁻¹ • v) h1
  simpa [smul_smul, inv_mul_cancel₀ hω0] using h2.symm

/-- 周期离散拉普拉斯算子的精确傅里叶色散关系：
    若 `ω^n = 1` 且 `ω ≠ 0`，则 `Δ_P *ᵥ v_ω = (ω + ω⁻¹ - 2) • v_ω`。 -/
theorem periodicLaplacian_mulVec_fourierVec {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    {ω : K} (hω : ω ^ n = 1) (hω0 : ω ≠ 0) :
    (periodicLaplacian hn K).mulVec (fourierVec n ω) = (ω + ω⁻¹ - 2) • fourierVec n ω := by
  unfold periodicLaplacian
  rw [Matrix.sub_mulVec, Matrix.add_mulVec,
    cyclicShift_mulVec_fourierVec hn hω,
    cyclicShift_transpose_mulVec_fourierVec hn hω hω0]
  try rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  try rw [← one_add_one_eq_two, Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `k` 次循环移位本征引理：`C^k *ᵥ v_ω = ω^k • v_ω`（当 `ω^n = 1`）。 -/
lemma cyclicShift_pow_mulVec_fourierVec {n : ℕ} (hn : 0 < n) {K : Type*} [CommRing K]
    {ω : K} (hω : ω ^ n = 1) (k : ℕ) :
    ((cyclicShift hn K) ^ k).mulVec (fourierVec n ω) = (ω ^ k) • fourierVec n ω := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      cyclicShift_mulVec_fourierVec hn hω, smul_smul]
    congr 1
    exact (pow_succ' ω k).symm

/-- 任意循环矩阵的精确傅里叶特征值定理：
    `Circ(c) *ᵥ v_ω = (∑ k, c k * ω^k) • v_ω`（当 `ω^n = 1`）。 -/
theorem circulant_mulVec_fourierVec {n : ℕ} (hn : 0 < n) {K : Type*} [CommRing K]
    (c : Fin n → K) {ω : K} (hω : ω ^ n = 1) :
    (circulant hn c).mulVec (fourierVec n ω) =
      (∑ k : Fin n, c k * ω ^ k.val) • fourierVec n ω := by
  unfold circulant
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, Pi.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hk := congrFun (cyclicShift_pow_mulVec_fourierVec hn hω k.val) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
  calc ∑ j : Fin n, c k * ((cyclicShift hn K) ^ k.val) i j * fourierVec n ω j
      = c k * ∑ j : Fin n, ((cyclicShift hn K) ^ k.val) i j * fourierVec n ω j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
    _ = c k * (ω ^ k.val * fourierVec n ω i) := by rw [hk]
    _ = c k * ω ^ k.val * fourierVec n ω i := by ring

/-- 循环矩阵交换律：`Circ(c) * Circ(d) = Circ(d) * Circ(c)`。 -/
theorem circulant_mul_comm {n : ℕ} (hn : 0 < n) {K : Type*} [CommRing K]
    (c d : Fin n → K) :
    circulant hn c * circulant hn d = circulant hn d * circulant hn c := by
  unfold circulant
  calc (∑ k : Fin n, c k • (cyclicShift hn K) ^ k.val) *
          (∑ l : Fin n, d l • (cyclicShift hn K) ^ l.val)
      = ∑ k : Fin n, ∑ l : Fin n,
          (c k * d l) • ((cyclicShift hn K) ^ k.val * (cyclicShift hn K) ^ l.val) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          exact smul_mul_smul_comm _ _ _ _
    _ = ∑ l : Fin n, ∑ k : Fin n,
          (c k * d l) • ((cyclicShift hn K) ^ k.val * (cyclicShift hn K) ^ l.val) :=
          Finset.sum_comm
    _ = ∑ l : Fin n, ∑ k : Fin n,
          (d l * c k) • ((cyclicShift hn K) ^ l.val * (cyclicShift hn K) ^ k.val) := by
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm (c k) (d l), ← pow_add, add_comm k.val l.val, pow_add]
    _ = (∑ l : Fin n, d l • (cyclicShift hn K) ^ l.val) *
          (∑ k : Fin n, c k • (cyclicShift hn K) ^ k.val) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          exact smul_mul_smul_comm _ _ _ _

end STG

#print axioms STG.cyclicShift_mulVec_fourierVec
#print axioms STG.cyclicShift_transpose_mulVec_fourierVec
#print axioms STG.periodicLaplacian_mulVec_fourierVec
#print axioms STG.circulant_mulVec_fourierVec
#print axioms STG.circulant_mul_comm
