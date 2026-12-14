import STG.PeriodicShiftClosure
import STG.DiscreteLaplacianDefect
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Periodic (Circulant) Discrete Laplacian (Tier A — Module 17)

承接 `STG.DiscreteLaplacianDefect` 与 `STG.PeriodicShiftClosure`，在任意交换环 `K` 上建立
一维周期边界离散拉普拉斯算子 `Δ_P = C + Cᵀ - 2I` 的核心代数性质：
1. 对称性：`Δ_Pᵀ = Δ_P`；
2. 对称因式分解：`(I - C)ᵀ * (I - C) = -Δ_P`；
3. 平移不变对易律：`C * Δ_P = Δ_P * C`；
4. 周期边界零漏流：`Δ_P * 1 = 0`；
5. 与 Dirichlet 拉普拉斯的秩-2 边界缝合差：`Δ_P - Δ_D = E_{n-1,0} + E_{n-1,0}ᵀ`。
-/

/-- 周期（循环）离散拉普拉斯算子：`Δ_P = C + Cᵀ - 2I`。 -/
def periodicLaplacian {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    Matrix (Fin n) (Fin n) K :=
  cyclicShift hn K + (cyclicShift hn K)ᵀ - (2 : K) • 1

/-- 对称性：`Δ_Pᵀ = Δ_P`。 -/
theorem periodicLaplacian_transpose {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (periodicLaplacian hn K)ᵀ = periodicLaplacian hn K := by
  unfold periodicLaplacian
  rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_transpose,
    Matrix.transpose_smul, Matrix.transpose_one, add_comm (cyclicShift hn K)ᵀ]

/-- 对称因式分解：`(I - C)ᵀ * (I - C) = -Δ_P`。 -/
theorem periodicLaplacian_factorization {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (1 - cyclicShift hn K)ᵀ * (1 - cyclicShift hn K) = -periodicLaplacian hn K := by
  unfold periodicLaplacian
  rw [Matrix.transpose_sub, Matrix.transpose_one]
  have hexp :
      (1 - (cyclicShift hn K)ᵀ) * (1 - cyclicShift hn K) =
        1 - cyclicShift hn K - (cyclicShift hn K)ᵀ +
          (cyclicShift hn K)ᵀ * cyclicShift hn K := by
    noncomm_ring
  rw [hexp, cyclicShift_transpose_mul hn K]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
    smul_eq_mul]
  ring

/-- 平移不变性（与循环移位精确对易）：`C * Δ_P = Δ_P * C`。 -/
theorem cyclicShift_comm_periodicLaplacian {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    cyclicShift hn K * periodicLaplacian hn K =
      periodicLaplacian hn K * cyclicShift hn K := by
  unfold periodicLaplacian
  rw [mul_sub, mul_add, sub_mul, add_mul,
    cyclicShift_mul_transpose hn K, cyclicShift_transpose_mul hn K,
    mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma cyclicShift_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (cyclicShift hn K).mulVec (fun _ => (1 : K)) = fun _ => 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one]
  rw [Finset.sum_eq_single (nextIdx hn i)]
  · simp [cyclicShift_apply]
  · intro j _ hj
    simp [cyclicShift_apply, Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ (nextIdx hn i)) h

lemma cyclicShift_transpose_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (cyclicShift hn K)ᵀ.mulVec (fun _ => (1 : K)) = fun _ => 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Matrix.transpose_apply]
  rw [Finset.sum_eq_single (prevIdx hn i)]
  · simp [cyclicShift_apply, nextIdx_prevIdx]
  · intro j _ hj
    have hne : nextIdx hn j ≠ i := by
      intro h
      have h' := congrArg (prevIdx hn) h
      rw [prevIdx_nextIdx] at h'
      exact hj h'
    simp [cyclicShift_apply, hne]
  · intro h
    exact absurd (Finset.mem_univ (prevIdx hn i)) h

/-- 周期边界零漏流：`Δ_P * 1 = 0`。 -/
theorem periodicLaplacian_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (periodicLaplacian hn K).mulVec (fun _ => (1 : K)) = 0 := by
  unfold periodicLaplacian
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    cyclicShift_mulVec_const hn K, cyclicShift_transpose_mulVec_const hn K]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- 与开放边界 Dirichlet 拉普拉斯的秩-2 边界缝合差：`Δ_P - Δ_D = E_{n-1,0} + E_{n-1,0}ᵀ`。 -/
theorem periodicLaplacian_sub_dirichlet {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    periodicLaplacian hn K - dirichletLaplacian n K =
      sutureMat hn K + (sutureMat hn K)ᵀ := by
  unfold periodicLaplacian dirichletLaplacian cyclicShift
  rw [Matrix.transpose_add, tauPlus_transpose]
  have h2 : (2 : K) • (1 : Matrix (Fin n) (Fin n) K) = 2 := by
    calc (2 : K) • (1 : Matrix (Fin n) (Fin n) K)
        = ((1 : K) + 1) • (1 : Matrix (Fin n) (Fin n) K) := by rw [one_add_one_eq_two]
      _ = 1 + 1 := by rw [add_smul, one_smul]
      _ = 2 := one_add_one_eq_two
  rw [h2]
  abel

end STG

#print axioms STG.periodicLaplacian_transpose
#print axioms STG.periodicLaplacian_factorization
#print axioms STG.cyclicShift_comm_periodicLaplacian
#print axioms STG.periodicLaplacian_mulVec_const
#print axioms STG.periodicLaplacian_sub_dirichlet
