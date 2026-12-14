import STG.TauShiftDefect
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Discrete Laplacian & Boundary Defect Factorization (Tier A — Module 13)

承接 `STG.TauShiftDefect`，在任意交换环 `K` 上建立离散拉普拉斯算子的边界缺陷分解与漏流定理：
1. `Δ_D = τ₊ + τ₋ - 2I`（Dirichlet）与 `Δ_N = Δ_D + E_{0,0} + E_{n-1,n-1}`（Neumann）；
2. `(I - τ₊)(I - τ₋) = -Δ_D - E_{n-1,n-1}` 与 `-Δ_N = (I - τ₊)(I - τ₋) - E_{0,0}`；
3. 前向差分算子 `D = τ₊ - I + E_{n-1,n-1}` 满足精确对称因式分解 `Dᵀ * D = -Δ_N`；
4. 常向量漏流定理：`Δ_D · 1 = -(e₀ + e_{n-1})`（漏流严格驻留两端），`Δ_N · 1 = 0`（零漏流）。
-/

/-- Dirichlet 离散拉普拉斯算子：`Δ_D = τ₊ + τ₋ - 2I`。 -/
def dirichletLaplacian (n : ℕ) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  tauPlus n K + tauMinus n K - 2

/-- Neumann 离散拉普拉斯算子：`Δ_N = Δ_D + E_{0,0} + E_{n-1,n-1}`。 -/
def neumannLaplacian {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  dirichletLaplacian n K + boundaryProj ⟨0, hn⟩ K +
    boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K

/-- 前向差分算子：`D = τ₊ - I + E_{n-1,n-1}`。 -/
def diffOp {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] : Matrix (Fin n) (Fin n) K :=
  tauPlus n K - 1 + boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K

lemma boundaryProj_transpose {n : ℕ} (k : Fin n) (K : Type*) [CommRing K] :
    (boundaryProj k K)ᵀ = boundaryProj k K := by
  ext i j
  simp [boundaryProj, and_comm]

lemma boundaryProj_sq {n : ℕ} (k : Fin n) (K : Type*) [CommRing K] :
    boundaryProj k K * boundaryProj k K = boundaryProj k K := by
  ext i j
  simp only [Matrix.mul_apply, boundaryProj, Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · by_cases hi : i = k <;> by_cases hj : j = k <;> simp [hi, hj]
  · intro m _ hm
    simp [hm]
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma tauMinus_mul_boundaryProj_last {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    tauMinus n K * boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.zero_apply, tauMinus, boundaryProj, Matrix.of_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hk
    have hi := i.isLt
    have hne : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).val + 1 ≠ i.val := by dsimp; omega
    simp [hne]
  · simp [hk]

lemma boundaryProj_last_mul_tauPlus {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K * tauPlus n K = 0 := by
  have h := congrArg Matrix.transpose (tauMinus_mul_boundaryProj_last hn K)
  rw [Matrix.transpose_mul, boundaryProj_transpose, ← tauPlus_transpose,
    Matrix.transpose_transpose, Matrix.transpose_zero] at h
  exact h

/-- 单边移位因式分解：`(I - τ₊)(I - τ₋) = -Δ_D - E_{n-1,n-1}`。 -/
theorem one_sub_tauPlus_mul_one_sub_tauMinus {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (1 - tauPlus n K) * (1 - tauMinus n K) =
      -dirichletLaplacian n K - boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K := by
  unfold dirichletLaplacian
  have h : (1 - tauPlus n K) * (1 - tauMinus n K) =
      1 - tauPlus n K - tauMinus n K + tauPlus n K * tauMinus n K := by
    noncomm_ring
  rw [h, tauPlus_mul_tauMinus hn K]
  noncomm_ring

/-- Neumann 拉普拉斯与单边因式分解的精确关系：`-Δ_N = (I - τ₊)(I - τ₋) - E_{0,0}`。 -/
theorem neumannLaplacian_eq_factor_sub {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    -neumannLaplacian hn K =
      (1 - tauPlus n K) * (1 - tauMinus n K) - boundaryProj ⟨0, hn⟩ K := by
  rw [one_sub_tauPlus_mul_one_sub_tauMinus hn K]
  unfold neumannLaplacian
  noncomm_ring

/-- 精确对称因式分解：`Dᵀ * D = -Δ_N`（其中 `D = τ₊ - I + E_{n-1,n-1}`）。 -/
theorem diffOp_transpose_mul_diffOp {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (diffOp hn K)ᵀ * diffOp hn K = -neumannLaplacian hn K := by
  unfold diffOp neumannLaplacian dirichletLaplacian
  rw [Matrix.transpose_add, Matrix.transpose_sub, tauPlus_transpose,
    Matrix.transpose_one, boundaryProj_transpose]
  set E_last := boundaryProj ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K
  have hexp :
      (tauMinus n K - 1 + E_last) * (tauPlus n K - 1 + E_last) =
        tauMinus n K * tauPlus n K - tauMinus n K + tauMinus n K * E_last
        - tauPlus n K + 1 - E_last + E_last * tauPlus n K - E_last + E_last * E_last := by
    noncomm_ring
  rw [hexp, tauMinus_mul_tauPlus hn K, tauMinus_mul_boundaryProj_last hn K,
    boundaryProj_last_mul_tauPlus hn K, boundaryProj_sq]
  noncomm_ring

lemma tauPlus_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (i : Fin n) :
    (tauPlus n K).mulVec (fun _ => 1) i =
      if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 0 else 1 := by
  simp only [Matrix.mulVec, dotProduct, tauPlus, Matrix.of_apply, mul_one]
  by_cases hi : i.val + 1 < n
  · have hne : i ≠ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      intro h
      have hv : i.val = n - 1 := congrArg Fin.val h
      omega
    rw [if_neg hne]
    let m : Fin n := ⟨i.val + 1, hi⟩
    rw [Finset.sum_eq_single m]
    · simp [m]
    · intro j _ hj
      have hne_j : i.val + 1 ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hne_j]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have hilt := i.isLt
    have h_last : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    rw [if_pos h_last]
    apply Finset.sum_eq_zero
    intro j _
    have hjlt := j.isLt
    have hne_j : i.val + 1 ≠ j.val := by omega
    simp [hne_j]

lemma tauMinus_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] (i : Fin n) :
    (tauMinus n K).mulVec (fun _ => 1) i =
      if i = ⟨0, hn⟩ then 0 else 1 := by
  simp only [Matrix.mulVec, dotProduct, tauMinus, Matrix.of_apply, mul_one]
  by_cases hi : 0 < i.val
  · have hne : i ≠ ⟨0, hn⟩ := by
      intro h
      have hv : i.val = 0 := congrArg Fin.val h
      omega
    rw [if_neg hne]
    have hilt := i.isLt
    let m : Fin n := ⟨i.val - 1, by omega⟩
    rw [Finset.sum_eq_single m]
    · have hm : m.val + 1 = i.val := by dsimp [m]; omega
      simp [hm]
    · intro j _ hj
      have hne_j : j.val + 1 ≠ i.val := by
        intro h
        apply hj
        exact Fin.ext (by dsimp [m]; omega)
      simp [hne_j]
    · intro h
      exact absurd (Finset.mem_univ m) h
  · have h_zero : i = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
    rw [if_pos h_zero]
    apply Finset.sum_eq_zero
    intro j _
    have hne_j : j.val + 1 ≠ i.val := by omega
    simp [hne_j]

lemma boundaryProj_mulVec_const {n : ℕ} (k : Fin n) (K : Type*) [CommRing K] (i : Fin n) :
    (boundaryProj k K).mulVec (fun _ => 1) i = if i = k then 1 else 0 := by
  simp only [Matrix.mulVec, dotProduct, boundaryProj, Matrix.of_apply, mul_one]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Dirichlet 常向量边界漏流定理：`Δ_D · 1 = -(e₀ + e_{n-1})`（漏流严格集中在两端边界）。 -/
theorem dirichletLaplacian_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (dirichletLaplacian n K).mulVec (fun _ => 1) =
      fun i =>
        -(if i = ⟨0, hn⟩ then (1 : K) else 0) -
        (if i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then (1 : K) else 0) := by
  ext i
  unfold dirichletLaplacian
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply,
    tauPlus_mulVec_const hn K i, tauMinus_mulVec_const hn K i]
  have h2 : ((2 : Matrix (Fin n) (Fin n) K).mulVec fun _ => (1 : K)) i = 2 := by
    rw [← one_add_one_eq_two, Matrix.add_mulVec, Pi.add_apply, Matrix.one_mulVec]
    ring
  rw [h2]
  by_cases h0 : i = ⟨0, hn⟩ <;> by_cases h1 : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ <;>
    simp [h0, h1] <;> ring

/-- Neumann 常向量零漏流定理：`Δ_N · 1 = 0`（常向量落在 Neumann 拉普拉斯核中）。 -/
theorem neumannLaplacian_mulVec_const {n : ℕ} (hn : 0 < n) (K : Type*) [CommRing K] :
    (neumannLaplacian hn K).mulVec (fun _ => 1) = 0 := by
  ext i
  unfold neumannLaplacian
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, Pi.zero_apply,
    dirichletLaplacian_mulVec_const hn K,
    boundaryProj_mulVec_const ⟨0, hn⟩ K i,
    boundaryProj_mulVec_const ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ K i]
  ring

end STG

#print axioms STG.one_sub_tauPlus_mul_one_sub_tauMinus
#print axioms STG.neumannLaplacian_eq_factor_sub
#print axioms STG.diffOp_transpose_mul_diffOp
#print axioms STG.dirichletLaplacian_mulVec_const
#print axioms STG.neumannLaplacian_mulVec_const
