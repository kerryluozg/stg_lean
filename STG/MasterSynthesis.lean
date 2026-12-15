import STG.DiscreteFourierUnitarity
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Master Synthesis & Non-Vacuity Certificate (v1.0.0 Capstone — Module 26)

收官总纲模块，贯通稀疏陶几何（Sparse Tau Geometry）形式化验证库的四大支柱：
1. `stg_parity_sasakian_dichotomy`：任意维数 `d ≥ 2` 严格互斥二分进入偶数维 Kähler 复结构分支
   （`J² = -I`）或奇数维 Sasakian / 几乎切触分支（`φ² = -I + ξ ⊗ η`）；
2. `stg_operator_chain_synthesis`：贯通周期移位酉性、循环矩阵交换子代数、傅里叶本征模与
   `F⁻¹ * Δ_P * F = diag(ω^k + ω^(-k) - 2)` 同步谱对角化；
3. `stg_nonvacuity_master_certificate`：在 `ℝ` 与 `ℚ` 上构造性给出四支柱全部公理与前件的
   具体非空见证（含 `d = 2` Kähler、`d = 3` Sasakian、`sl(2, ℝ) ≅ so(2, 1)` 李括号、
   以及 `n = 2, ω = -1 ∈ ℚ` 的有理 DFT 对角化）。
-/

/-- 秩一外积矩阵 `(ξ ⊗ η)_{i,k} = ξ_i * η_k`。 -/
def rankOneMat {n : ℕ} (ξ η : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => ξ i * η k

/-- 偶数维 `2m` 上的典范辛/复结构矩阵 `J`（满足 `J² = -I`）。 -/
def J_even (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun i j =>
    if i.val + m = j.val then (-1 : ℝ)
    else if j.val + m = i.val then (1 : ℝ)
    else 0

lemma J_even_apply (m : ℕ) (i j : Fin (2 * m)) :
    J_even m i j =
      if i.val + m = j.val then (-1 : ℝ)
      else if j.val + m = i.val then (1 : ℝ)
      else 0 := rfl

/-- 偶数维复结构恒等式：`J_even m * J_even m = -1`。 -/
theorem J_even_sq (m : ℕ) :
    J_even m * J_even m = -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) := by
  ext i k
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases hi : i.val < m
  · let j₀ : Fin (2 * m) := ⟨i.val + m, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · rw [J_even_apply, J_even_apply]
      have hj₀ : j₀.val = i.val + m := rfl
      rw [hj₀]
      have h1 : i.val + m = i.val + m := rfl
      have h2 : ¬ (i.val + m + m = k.val) := by omega
      rw [if_pos h1, if_neg h2]
      by_cases hik : i = k
      · subst hik
        rw [if_pos rfl, if_pos rfl]
        norm_num
      · have hne : ¬ (k.val + m = i.val + m) := by
          have := Fin.val_ne_of_ne hik
          omega
        rw [if_neg hne, if_neg hik]
        norm_num
    · intro j _ hj
      have hj_lt := j.isLt
      have hjne : j.val ≠ i.val + m := fun h => hj (Fin.ext h)
      have h1 : ¬ (i.val + m = j.val) := hjne.symm
      have h2 : ¬ (j.val + m = i.val) := by omega
      rw [J_even_apply, if_neg h1, if_neg h2, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · let j₀ : Fin (2 * m) := ⟨i.val - m, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · rw [J_even_apply, J_even_apply]
      have hj₀ : j₀.val = i.val - m := rfl
      rw [hj₀]
      have h1 : ¬ (i.val + m = i.val - m) := by omega
      have h2 : i.val - m + m = i.val := by omega
      rw [if_neg h1, if_pos h2]
      by_cases hik : i = k
      · subst hik
        rw [if_pos h2, if_pos rfl]
        norm_num
      · have hne1 : ¬ (i.val - m + m = k.val) := by
          have := Fin.val_ne_of_ne hik
          omega
        have hne2 : ¬ (k.val + m = i.val - m) := by omega
        rw [if_neg hne1, if_neg hne2, if_neg hik]
        norm_num
    · intro j _ hj
      have hj_lt := j.isLt
      have hjne : j.val ≠ i.val - m := fun h => hj (Fin.ext h)
      have h1 : ¬ (i.val + m = j.val) := by omega
      have h2 : ¬ (j.val + m = i.val) := by omega
      rw [J_even_apply, if_neg h1, if_neg h2, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ j₀) h

/-- 奇数维 `2m + 1` 上的典范 Reeb 特征向量 `ξ`。 -/
def ξ_odd (m : ℕ) : Fin (2 * m + 1) → ℝ :=
  fun i => if i.val = 2 * m then 1 else 0

/-- 奇数维 `2m + 1` 上的典范切触 1-形式 `η`。 -/
def η_odd (m : ℕ) : Fin (2 * m + 1) → ℝ :=
  fun i => if i.val = 2 * m then 1 else 0

/-- 奇数维 `2m + 1` 上的典范横向复结构自同态 `φ`。 -/
def φ_odd (m : ℕ) : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun i j =>
    if i.val < 2 * m ∧ j.val < 2 * m then
      if i.val + m = j.val then (-1 : ℝ)
      else if j.val + m = i.val then (1 : ℝ)
      else 0
    else 0

lemma φ_odd_apply (m : ℕ) (i j : Fin (2 * m + 1)) :
    φ_odd m i j =
      if i.val < 2 * m ∧ j.val < 2 * m then
        if i.val + m = j.val then (-1 : ℝ)
        else if j.val + m = i.val then (1 : ℝ)
        else 0
      else 0 := rfl

/-- Reeb 归一化引理：`η(ξ) = 1`。 -/
theorem η_odd_dot_ξ_odd (m : ℕ) : dotProduct (η_odd m) (ξ_odd m) = 1 := by
  simp only [dotProduct, η_odd, ξ_odd]
  let i₀ : Fin (2 * m + 1) := ⟨2 * m, by omega⟩
  rw [Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro i _ hi
    have hne : i.val ≠ 2 * m := fun h => hi (Fin.ext h)
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- Reeb 核消没引理：`φ *ᵥ ξ = 0`。 -/
theorem φ_odd_mulVec_ξ_odd (m : ℕ) : (φ_odd m).mulVec (ξ_odd m) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val = 2 * m
  · simp [φ_odd, hj]
  · simp [ξ_odd, hj]

/-- 对偶切触核消没引理：`φᵀ *ᵥ η = 0`。 -/
theorem φ_odd_transpose_mulVec_η_odd (m : ℕ) : (φ_odd m)ᵀ.mulVec (η_odd m) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val = 2 * m
  · simp [φ_odd, hj]
  · simp [η_odd, hj]

/-- 奇数维 Sasakian / 几乎切触恒等式：`φ² = -I + ξ ⊗ η`。 -/
theorem φ_odd_sasakian_sq (m : ℕ) :
    φ_odd m * φ_odd m =
      -(1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
        rankOneMat (ξ_odd m) (η_odd m) := by
  ext i k
  have hi_lt := i.isLt
  have hk_lt := k.isLt
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply,
    rankOneMat, Matrix.of_apply]
  by_cases hi2m : i.val = 2 * m
  · have hsum0 : ∑ j : Fin (2 * m + 1), φ_odd m i j * φ_odd m j k = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : ¬ (i.val < 2 * m ∧ j.val < 2 * m) := by omega
      rw [φ_odd_apply, if_neg hnot, zero_mul]
    rw [hsum0]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl]
      dsimp only [ξ_odd, η_odd]
      rw [if_pos hi2m]
      norm_num
    · have hkne : k.val ≠ 2 * m := by
        have := Fin.val_ne_of_ne hik
        omega
      rw [if_neg hik]
      dsimp only [ξ_odd, η_odd]
      rw [if_pos hi2m, if_neg hkne]
      norm_num
  · have hi_lt2m : i.val < 2 * m := by omega
    have hξ0 : ξ_odd m i = 0 := by simp [ξ_odd, hi2m]
    rw [hξ0, zero_mul, add_zero]
    by_cases hi : i.val < m
    · let j₀ : Fin (2 * m + 1) := ⟨i.val + m, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · rw [φ_odd_apply, φ_odd_apply]
        have hj₀ : j₀.val = i.val + m := rfl
        rw [hj₀]
        have hlt1 : i.val < 2 * m ∧ i.val + m < 2 * m := ⟨hi_lt2m, by omega⟩
        have h1 : i.val + m = i.val + m := rfl
        rw [if_pos hlt1, if_pos h1]
        by_cases hk2m : k.val < 2 * m
        · have hlt2 : i.val + m < 2 * m ∧ k.val < 2 * m := ⟨by omega, hk2m⟩
          have h2 : ¬ (i.val + m + m = k.val) := by omega
          rw [if_pos hlt2, if_neg h2]
          by_cases hik : i = k
          · subst hik
            rw [if_pos rfl, if_pos rfl]
            norm_num
          · have hne : ¬ (k.val + m = i.val + m) := by
              have := Fin.val_ne_of_ne hik
              omega
            rw [if_neg hne, if_neg hik]
            norm_num
        · have hnot2 : ¬ (i.val + m < 2 * m ∧ k.val < 2 * m) := fun h => hk2m h.2
          have hik : i ≠ k := fun h => hk2m (h ▸ hi_lt2m)
          rw [if_neg hnot2, if_neg hik]
          norm_num
      · intro j _ hj
        have hj_lt := j.isLt
        by_cases hj2m : j.val < 2 * m
        · have hjne : j.val ≠ i.val + m := fun h => hj (Fin.ext h)
          have h1 : ¬ (i.val + m = j.val) := hjne.symm
          have h2 : ¬ (j.val + m = i.val) := by omega
          rw [φ_odd_apply, if_pos ⟨hi_lt2m, hj2m⟩, if_neg h1, if_neg h2, zero_mul]
        · have hnot : ¬ (i.val < 2 * m ∧ j.val < 2 * m) := fun h => hj2m h.2
          rw [φ_odd_apply, if_neg hnot, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    · let j₀ : Fin (2 * m + 1) := ⟨i.val - m, by omega⟩
      rw [Finset.sum_eq_single j₀]
      · rw [φ_odd_apply, φ_odd_apply]
        have hj₀ : j₀.val = i.val - m := rfl
        rw [hj₀]
        have hlt1 : i.val < 2 * m ∧ i.val - m < 2 * m := ⟨hi_lt2m, by omega⟩
        have h1 : ¬ (i.val + m = i.val - m) := by omega
        have h2 : i.val - m + m = i.val := by omega
        rw [if_pos hlt1, if_neg h1, if_pos h2]
        by_cases hk2m : k.val < 2 * m
        · have hlt2 : i.val - m < 2 * m ∧ k.val < 2 * m := ⟨by omega, hk2m⟩
          rw [if_pos hlt2]
          by_cases hik : i = k
          · subst hik
            rw [if_pos h2, if_pos rfl]
            norm_num
          · have hne1 : ¬ (i.val - m + m = k.val) := by
              have := Fin.val_ne_of_ne hik
              omega
            have hne2 : ¬ (k.val + m = i.val - m) := by omega
            rw [if_neg hne1, if_neg hne2, if_neg hik]
            norm_num
        · have hnot2 : ¬ (i.val - m < 2 * m ∧ k.val < 2 * m) := fun h => hk2m h.2
          have hik : i ≠ k := fun h => hk2m (h ▸ hi_lt2m)
          rw [if_neg hnot2, if_neg hik]
          norm_num
      · intro j _ hj
        have hj_lt := j.isLt
        by_cases hj2m : j.val < 2 * m
        · have hjne : j.val ≠ i.val - m := fun h => hj (Fin.ext h)
          have h1 : ¬ (i.val + m = j.val) := by omega
          have h2 : ¬ (j.val + m = i.val) := by omega
          rw [φ_odd_apply, if_pos ⟨hi_lt2m, hj2m⟩, if_neg h1, if_neg h2, zero_mul]
        · have hnot : ¬ (i.val < 2 * m ∧ j.val < 2 * m) := fun h => hj2m h.2
          rw [φ_odd_apply, if_neg hnot, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j₀) h

/-- **总纲定理 I（奇偶维二分与 Kähler–Sasakian 对偶定理）**：
    任意空间维数 `d ≥ 2` 严格互斥地落入偶数维 Kähler 分支（`d = 2m, J² = -I`）
    或奇数维 Sasakian 几乎切触分支（`d = 2m + 1, φ² = -I + ξ ⊗ η`）。 -/
theorem stg_parity_sasakian_dichotomy (d : ℕ) (hd : 2 ≤ d) :
    (¬ ((∃ m₁ : ℕ, d = 2 * m₁) ∧ (∃ m₂ : ℕ, d = 2 * m₂ + 1))) ∧
    (((∃ m : ℕ, 1 ≤ m ∧ d = 2 * m) ∧
      ∀ m : ℕ, d = 2 * m →
        ∃ J : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ,
          J * J = -(1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)) ∨
     ((∃ m : ℕ, 1 ≤ m ∧ d = 2 * m + 1) ∧
      ∀ m : ℕ, d = 2 * m + 1 →
        ∃ (φ : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ)
          (ξ η : Fin (2 * m + 1) → ℝ),
          dotProduct η ξ = 1 ∧
          φ.mulVec ξ = 0 ∧
          φᵀ.mulVec η = 0 ∧
          φ * φ = -(1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℝ) +
            rankOneMat ξ η)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨m₁, h1⟩, ⟨m₂, h2⟩⟩
    omega
  · rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      refine ⟨⟨m, by omega, by omega⟩, fun m' hm' => ⟨J_even m', J_even_sq m'⟩⟩
    · right
      refine ⟨⟨m, by omega, hm⟩, fun m' hm' =>
        ⟨φ_odd m', ξ_odd m', η_odd m',
          η_odd_dot_ξ_odd m',
          φ_odd_mulVec_ξ_odd m',
          φ_odd_transpose_mulVec_η_odd m',
          φ_odd_sasakian_sq m'⟩⟩

/-- **总纲定理 II（非厄米循环算子链与离散傅里叶谱对角化合成定理）**：
    贯通循环移位酉性、循环矩阵交换代数、精确傅里叶本征方程、双边 DFT 逆矩阵恒等式，
    以及任意循环算子与周期离散拉普拉斯算子的同步对角化。 -/
theorem stg_operator_chain_synthesis {n : ℕ} (hn : 0 < n) {K : Type*} [Field K]
    (hnK : (n : K) ≠ 0) {ω : K} (hω : ω ^ n = 1)
    (hprim : ∀ d : ℕ, 0 < d → d < n → ω ^ d ≠ 1)
    (c d : Fin n → K) :
    (cyclicShift hn K)ᵀ * cyclicShift hn K = 1 ∧
    circulant hn c * circulant hn d = circulant hn d * circulant hn c ∧
    (cyclicShift hn K).mulVec (fourierVec n ω) = ω • fourierVec n ω ∧
    (periodicLaplacian hn K).mulVec (fourierVec n ω) =
      (ω + ω⁻¹ - 2) • fourierVec n ω ∧
    dftMat hn ω * dftInvMat hn ω = 1 ∧
    dftInvMat hn ω * dftMat hn ω = 1 ∧
    dftInvMat hn ω * circulant hn c * dftMat hn ω =
      Matrix.diagonal (circulantEigval ω c) ∧
    dftInvMat hn ω * periodicLaplacian hn K * dftMat hn ω =
      Matrix.diagonal (laplacianEigval ω) := by
  have hω0 : ω ≠ 0 := root_ne_zero hn hω
  exact ⟨cyclicShift_transpose_mul hn K,
    circulant_mul_comm hn c d,
    cyclicShift_mulVec_fourierVec hn hω,
    periodicLaplacian_mulVec_fourierVec hn hω hω0,
    dftMat_mul_inv hn hnK hω hprim,
    dftMat_inv hn hnK hω hprim,
    dft_diagonalize_circulant hn hnK hω hprim c,
    dft_diagonalize_periodicLaplacian hn hnK hω hprim⟩

/-- 非厄米 `sl(2, ℝ) ≅ so(2, 1)` 典范 Cartan-Weyl 生成元 `H, E, F`。 -/
def sl2H : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

def sl2E : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

def sl2F : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- **总纲定理 III（STG 四大支柱非空性构造性总证书）**：
    同时给出偶数维 Kähler（`d = 2`）、奇数维 Sasakian（`d = 3`）、
    非厄米李代数 `sl(2, ℝ) ≅ so(2, 1)` 精确对易子、以及有理域 `ℚ` 上 `n = 2, ω = -1`
    的 DFT 酉逆与周期拉普拉斯谱对角化具体见证。 -/
theorem stg_nonvacuity_master_certificate :
    (J_even 1 * J_even 1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (dotProduct (η_odd 1) (ξ_odd 1) = 1 ∧
      φ_odd 1 * φ_odd 1 =
        -(1 : Matrix (Fin 3) (Fin 3) ℝ) + rankOneMat (ξ_odd 1) (η_odd 1)) ∧
    (sl2H * sl2E - sl2E * sl2H = (2 : ℝ) • sl2E ∧
      sl2H * sl2F - sl2F * sl2H = (-2 : ℝ) • sl2F ∧
      sl2E * sl2F - sl2F * sl2E = sl2H) ∧
    (dftMat (by decide : 0 < 2) (-1 : ℚ) * dftInvMat (by decide : 0 < 2) (-1 : ℚ) = 1 ∧
      dftInvMat (by decide : 0 < 2) (-1 : ℚ) *
        periodicLaplacian (by decide : 0 < 2) ℚ *
        dftMat (by decide : 0 < 2) (-1 : ℚ) =
        Matrix.diagonal (laplacianEigval (-1 : ℚ))) := by
  refine ⟨J_even_sq 1, ⟨η_odd_dot_ξ_odd 1, φ_odd_sasakian_sq 1⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two, sl2H, sl2E, Matrix.of_apply, Fin.ext_iff, Fin.val_zero,
          Fin.val_one, zero_ne_one, one_ne_zero, and_self, and_true, and_false,
          true_and, false_and, ite_true, ite_false]; norm_num)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
          Fin.sum_univ_two, sl2H, sl2F, Matrix.of_apply, Fin.ext_iff, Fin.val_zero,
          Fin.val_one, zero_ne_one, one_ne_zero, and_self, and_true, and_false,
          true_and, false_and, ite_true, ite_false]; norm_num)
    · ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.mul_apply,
          Fin.sum_univ_two, sl2H, sl2E, sl2F, Matrix.of_apply, Fin.ext_iff, Fin.val_zero,
          Fin.val_one, zero_ne_one, one_ne_zero, and_self, and_true, and_false,
          true_and, false_and, ite_true, ite_false]; norm_num)
  · have hn : 0 < 2 := by decide
    have hnQ : ((2 : ℕ) : ℚ) ≠ 0 := by norm_num
    have hω : (-1 : ℚ) ^ 2 = 1 := by norm_num
    have hprim : ∀ d : ℕ, 0 < d → d < 2 → (-1 : ℚ) ^ d ≠ 1 := by
      intro d hd1 hd2
      have hd_eq : d = 1 := by omega
      subst hd_eq
      norm_num
    exact ⟨dftMat_mul_inv hn hnQ hω hprim,
      dft_diagonalize_periodicLaplacian hn hnQ hω hprim⟩

end STG

#print axioms STG.stg_parity_sasakian_dichotomy
#print axioms STG.stg_operator_chain_synthesis
#print axioms STG.stg_nonvacuity_master_certificate
