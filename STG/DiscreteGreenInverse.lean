import STG.DiscreteLaplacianDefect
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Discrete Green's Function & Explicit Inverse of `-Δ_D` (Tier A — Module 14)

承接 `STG.DiscreteLaplacianDefect` 与 `STG.InvolutionInverse`，在任意满足 `(n + 1 : K) ≠ 0`
的域 `K` 上建立 Dirichlet 负拉普拉斯算子 `-Δ_D = 2I - τ₊ - τ₋` 的显式格林函数逆：
1. `G_{ij} = (min(i,j) + 1)(n - max(i,j)) / (n + 1)` 且 `Gᵀ = G`；
2. `(-Δ_D) * G = I`、`G * (-Δ_D) = I` 及显式逆 `(-Δ_D)⁻¹ = G`；
3. 实数域上的严格正性 `∀ i j, 0 < G_{ij}`（离散极值原理内核）。
-/

/-- 一维离散格林函数矩阵：`G_{ij} = (min(i,j) + 1)(n - max(i,j)) / (n + 1)`。 -/
def discreteGreen (n : ℕ) (K : Type*) [Field K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (((min i.val j.val : ℕ) + 1 : K) * ((n - max i.val j.val : ℕ) : K)) / ((n + 1 : ℕ) : K)

/-- 整数坐标延拓的格林函数值（在 `a = -1` 与 `a = n` 处自动归零）。 -/
private def greenValInt (n : ℕ) (K : Type*) [Field K] (a b : ℤ) : K :=
  (((min a b + 1 : ℤ) : K) * (((n : ℤ) - max a b : ℤ) : K)) / ((n + 1 : ℕ) : K)

private lemma discreteGreen_eq_greenValInt (n : ℕ) (K : Type*) [Field K] (i j : Fin n) :
    discreteGreen n K i j = greenValInt n K (i.val : ℤ) (j.val : ℤ) := by
  simp only [discreteGreen, Matrix.of_apply, greenValInt]
  have hmax : max i.val j.val ≤ n := le_of_lt (max_lt i.isLt j.isLt)
  have hmin : ((min i.val j.val : ℕ) : ℤ) = min (i.val : ℤ) (j.val : ℤ) := Nat.cast_min i.val j.val
  have hmax_eq : ((max i.val j.val : ℕ) : ℤ) = max (i.val : ℤ) (j.val : ℤ) := Nat.cast_max i.val j.val
  have h1 : (((min i.val j.val : ℕ) + 1 : K)) =
      ((min (i.val : ℤ) (j.val : ℤ) + 1 : ℤ) : K) := by
    rw [← hmin, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have h2 : ((n - max i.val j.val : ℕ) : K) =
      (((n : ℤ) - max (i.val : ℤ) (j.val : ℤ) : ℤ) : K) := by
    rw [← Int.cast_natCast (n - max i.val j.val), Nat.cast_sub hmax, hmax_eq]
  rw [h1, h2]

private lemma greenValInt_second_diff (n : ℕ) (K : Type*) [Field K]
    (hn : ((n + 1 : ℕ) : K) ≠ 0) (a b : ℤ) :
    2 * greenValInt n K a b - greenValInt n K (a + 1) b - greenValInt n K (a - 1) b =
      if a = b then 1 else 0 := by
  unfold greenValInt
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [if_neg (ne_of_lt hlt)]
    rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
      min_eq_left (by omega : a + 1 ≤ b), max_eq_right (by omega : a + 1 ≤ b),
      min_eq_left (by omega : a - 1 ≤ b), max_eq_right (by omega : a - 1 ≤ b)]
    field_simp [hn]
    push_cast
    ring
  · rw [if_pos rfl]
    rw [min_self, max_self,
      min_eq_right (by omega : a ≤ a + 1), max_eq_left (by omega : a ≤ a + 1),
      min_eq_left (by omega : a - 1 ≤ a), max_eq_right (by omega : a - 1 ≤ a)]
    field_simp [hn]
    push_cast
    ring
  · rw [if_neg (ne_of_gt hgt)]
    rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
      min_eq_right (by omega : b ≤ a + 1), max_eq_left (by omega : b ≤ a + 1),
      min_eq_right (by omega : b ≤ a - 1), max_eq_left (by omega : b ≤ a - 1)]
    field_simp [hn]
    push_cast
    ring

private lemma tauPlus_mul_discreteGreen (n : ℕ) (K : Type*) [Field K] (i j : Fin n) :
    (tauPlus n K * discreteGreen n K) i j = greenValInt n K ((i.val : ℤ) + 1) (j.val : ℤ) := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val + 1 < n
  · let m : Fin n := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single m]
    · simp only [tauPlus, Matrix.of_apply, show i.val + 1 = m.val from rfl, ↓reduceIte, one_mul]
      rw [discreteGreen_eq_greenValInt]
      have hm : (m.val : ℤ) = (i.val : ℤ) + 1 := by dsimp [m]
      rw [hm]
    · intro k _ hk
      have hne : i.val + 1 ≠ k.val := fun h => hk (Fin.ext h.symm)
      simp [tauPlus, hne]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have hilt := i.isLt
    have hjlt := j.isLt
    have hsum : ∑ k : Fin n, tauPlus n K i k * discreteGreen n K k j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hklt := k.isLt
      have hne : i.val + 1 ≠ k.val := by omega
      simp [tauPlus, hne]
    rw [hsum]
    unfold greenValInt
    have heq : (i.val : ℤ) + 1 = (n : ℤ) := by omega
    rw [heq, max_eq_left (by omega : (j.val : ℤ) ≤ (n : ℤ)), sub_self, Int.cast_zero,
      mul_zero, zero_div]

private lemma tauMinus_mul_discreteGreen (n : ℕ) (K : Type*) [Field K] (i j : Fin n) :
    (tauMinus n K * discreteGreen n K) i j = greenValInt n K ((i.val : ℤ) - 1) (j.val : ℤ) := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · have hilt := i.isLt
    let m : Fin n := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single m]
    · have hm : m.val + 1 = i.val := by dsimp [m]; omega
      simp only [tauMinus, Matrix.of_apply, hm, ↓reduceIte, one_mul]
      rw [discreteGreen_eq_greenValInt]
      have hm' : (m.val : ℤ) = (i.val : ℤ) - 1 := by dsimp [m]; omega
      rw [hm']
    · intro k _ hk
      have hne : k.val + 1 ≠ i.val := by
        intro h
        apply hk
        exact Fin.ext (by dsimp [m]; omega)
      simp [tauMinus, hne]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have hsum : ∑ k : Fin n, tauMinus n K i k * discreteGreen n K k j = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : k.val + 1 ≠ i.val := by omega
      simp [tauMinus, hne]
    rw [hsum]
    unfold greenValInt
    have heq : (i.val : ℤ) - 1 = -1 := by omega
    rw [heq, min_eq_left (by omega : (-1 : ℤ) ≤ (j.val : ℤ))]
    simp

/-- 对称性：`Gᵀ = G`。 -/
theorem discreteGreen_transpose (n : ℕ) (K : Type*) [Field K] :
    (discreteGreen n K)ᵀ = discreteGreen n K := by
  ext i j
  simp only [Matrix.transpose_apply, discreteGreen, Matrix.of_apply, min_comm, max_comm]

private lemma neg_dirichletLaplacian_transpose (n : ℕ) (K : Type*) [CommRing K] :
    (-dirichletLaplacian n K)ᵀ = -dirichletLaplacian n K := by
  unfold dirichletLaplacian
  rw [Matrix.transpose_neg, Matrix.transpose_sub, Matrix.transpose_add, tauPlus_transpose]
  have h2 : (2 : Matrix (Fin n) (Fin n) K)ᵀ = 2 := by
    rw [← one_add_one_eq_two, Matrix.transpose_add, Matrix.transpose_one]
  have htm : (tauMinus n K)ᵀ = tauPlus n K := by
    rw [← tauPlus_transpose, Matrix.transpose_transpose]
  rw [h2, htm]
  abel

/-- 右逆验证：`(-Δ_D) * G = I`（当 `(n + 1 : K) ≠ 0`）。 -/
theorem neg_dirichletLaplacian_mul_green (n : ℕ) (K : Type*) [Field K]
    (hn : ((n + 1 : ℕ) : K) ≠ 0) :
    (-dirichletLaplacian n K) * discreteGreen n K = 1 := by
  have hneg : -dirichletLaplacian n K = 2 - tauPlus n K - tauMinus n K := by
    unfold dirichletLaplacian
    abel
  rw [hneg]
  ext i j
  rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply,
    tauPlus_mul_discreteGreen, tauMinus_mul_discreteGreen, Matrix.one_apply]
  have h2G : ((2 : Matrix (Fin n) (Fin n) K) * discreteGreen n K) i j =
      2 * discreteGreen n K i j := by
    rw [← one_add_one_eq_two, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    ring
  rw [h2G, discreteGreen_eq_greenValInt, greenValInt_second_diff n K hn]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (i.val : ℤ) ≠ (j.val : ℤ) := by
      intro h
      apply hij
      exact Fin.ext (Int.ofNat.inj h)
    simp [hij, hne]

/-- 左逆验证：`G * (-Δ_D) = I`（由对称性与右逆直接转置导出）。 -/
theorem green_mul_neg_dirichletLaplacian (n : ℕ) (K : Type*) [Field K]
    (hn : ((n + 1 : ℕ) : K) ≠ 0) :
    discreteGreen n K * (-dirichletLaplacian n K) = 1 := by
  have h := congrArg Matrix.transpose (neg_dirichletLaplacian_mul_green n K hn)
  rw [Matrix.transpose_mul, discreteGreen_transpose, neg_dirichletLaplacian_transpose,
    Matrix.transpose_one] at h
  exact h

/-- 主定理：Dirichlet 负拉普拉斯显式逆 `(-Δ_D)⁻¹ = G`。 -/
theorem neg_dirichletLaplacian_inv (n : ℕ) (K : Type*) [Field K]
    (hn : ((n + 1 : ℕ) : K) ≠ 0) :
    (-dirichletLaplacian n K)⁻¹ = discreteGreen n K :=
  Matrix.inv_eq_right_inv (neg_dirichletLaplacian_mul_green n K hn)

/-- 实数域上的严格正性（离散极值原理内核）：`∀ i j, 0 < G_{ij}`。 -/
theorem discreteGreen_pos (n : ℕ) (i j : Fin n) :
    0 < discreteGreen n ℝ i j := by
  simp only [discreteGreen, Matrix.of_apply]
  have hmax : max i.val j.val < n := max_lt i.isLt j.isLt
  have h1 : (0 : ℝ) < ((min i.val j.val : ℕ) + 1 : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((n - max i.val j.val : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hmax
  have h3 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  exact div_pos (mul_pos h1 h2) h3

end STG

#print axioms STG.discreteGreen_transpose
#print axioms STG.neg_dirichletLaplacian_mul_green
#print axioms STG.green_mul_neg_dirichletLaplacian
#print axioms STG.neg_dirichletLaplacian_inv
#print axioms STG.discreteGreen_pos
