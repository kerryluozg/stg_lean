import STG.ParityDichotomy
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Almost Contact Metric Algebra (Tier A — Module 12)

承接 `STG.ParityObstruction` 与 `STG.ParityDichotomy`，将奇数维实空间的 1 维必然暗通道
正式统一为微分几何中的几乎切触度量结构（Almost Contact Metric Structure, `(φ, ξ, η)`）：
1. `φ² = -I + ξ ⊗ η`，`η(ξ) = 1`，`φξ = 0`，`ηφ = 0`；
2. 在任意奇数维 `2k + 1` 上显式构造反对称标准实例 `stdAlmostContact k`；
3. 导出度量相容正交投影律 `φᵀ * φ = I - ξ ⊗ η` 与奇数维存在性主定理。
-/

/-- `n` 维空间上的代数几乎切触结构 `(φ, ξ, η)`。 -/
structure AlmostContactStructure (n : ℕ) (K : Type*) [CommRing K] where
  φ : Matrix (Fin n) (Fin n) K
  ξ : Fin n → K
  η : Fin n → K
  phi_sq : φ * φ = -1 + Matrix.vecMulVec ξ η
  eta_xi : dotProduct η ξ = 1
  phi_xi : φ.mulVec ξ = 0
  eta_phi : Matrix.vecMul η φ = 0

/-- 奇数维 `2 * k + 1` 中的末位 Reeb（暗通道）索引。 -/
def reebIdx (k : ℕ) : Fin (2 * k + 1) := ⟨2 * k, by omega⟩

/-- 奇数维 `2 * k + 1` 中的对合配对：前 `2k` 维两两配对，末位 `reebIdx k` 为不动点。 -/
def oddPairIdx {k : ℕ} (i : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if h : i.val < 2 * k then
    if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩
    else ⟨i.val - 1, by omega⟩
  else i

lemma oddPairIdx_val {k : ℕ} (i : Fin (2 * k + 1)) :
    (oddPairIdx i).val =
      if i.val < 2 * k then
        if i.val % 2 = 0 then i.val + 1 else i.val - 1
      else i.val := by
  unfold oddPairIdx
  split_ifs <;> rfl

lemma oddPairIdx_involutive {k : ℕ} (i : Fin (2 * k + 1)) :
    oddPairIdx (oddPairIdx i) = i := by
  have hi := i.isLt
  ext
  simp only [oddPairIdx_val]
  split_ifs <;> omega

lemma oddPairIdx_eq_reeb_iff {k : ℕ} (i : Fin (2 * k + 1)) :
    oddPairIdx i = reebIdx k ↔ i = reebIdx k := by
  have hi := i.isLt
  constructor
  · intro h
    have hv : (oddPairIdx i).val = 2 * k := congrArg Fin.val h
    rw [oddPairIdx_val] at hv
    exact Fin.ext (by dsimp [reebIdx]; split_ifs at hv <;> omega)
  · intro h
    subst h
    exact Fin.ext (by rw [oddPairIdx_val]; dsimp [reebIdx]; split_ifs <;> omega)

lemma oddPairIdx_mod_two {k : ℕ} {i : Fin (2 * k + 1)} (hi : i ≠ reebIdx k) :
    (oddPairIdx i).val % 2 = if i.val % 2 = 0 then 1 else 0 := by
  have hilt := i.isLt
  have hne : i.val ≠ 2 * k := fun h => hi (Fin.ext h)
  rw [oddPairIdx_val]
  split_ifs <;> omega

/-- 标准几乎切触张量 `φ`（前 `2k` 维为标准辛块，末位 Reeb 通道全零）。 -/
def stdPhi (k : ℕ) : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ :=
  Matrix.of fun i j =>
    if i ≠ reebIdx k ∧ j = oddPairIdx i then
      if i.val % 2 = 0 then -1 else 1
    else 0

/-- 标准 Reeb 单位向量 / 切触 1-形式 `e_{2k}`。 -/
def stdReebVec (k : ℕ) : Fin (2 * k + 1) → ℝ :=
  fun i => if i = reebIdx k then 1 else 0

/-- 在 `2k + 1` 维实空间上显式构造标准反对称几乎切触结构。 -/
def stdAlmostContact (k : ℕ) : AlmostContactStructure (2 * k + 1) ℝ where
  φ := stdPhi k
  ξ := stdReebVec k
  η := stdReebVec k
  phi_sq := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, stdReebVec]
    by_cases hri : i = reebIdx k
    · subst hri
      have hsum : ∑ m : Fin (2 * k + 1), stdPhi k (reebIdx k) m * stdPhi k m j = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        simp [stdPhi]
      rw [hsum]
      by_cases hij : reebIdx k = j
      · subst hij; simp
      · have hji : j ≠ reebIdx k := Ne.symm hij
        simp [hij, hji]
    · rw [Finset.sum_eq_single (oddPairIdx i)]
      · have hpair_ne : oddPairIdx i ≠ reebIdx k := mt (oddPairIdx_eq_reeb_iff i).mp hri
        simp only [stdPhi, Matrix.of_apply, hri, hpair_ne, ne_eq, not_false_eq_true,
          true_and, ↓reduceIte, oddPairIdx_involutive]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, oddPairIdx_mod_two hri]
          split_ifs <;> first | contradiction | norm_num
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      · intro m _ hm
        simp [stdPhi, hm]
      · intro h
        exact absurd (Finset.mem_univ (oddPairIdx i)) h
  eta_xi := by
    unfold dotProduct
    rw [Finset.sum_eq_single (reebIdx k)]
    · simp [stdReebVec]
    · intro m _ hm
      simp [stdReebVec, hm]
    · intro h
      exact absurd (Finset.mem_univ (reebIdx k)) h
  phi_xi := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = reebIdx k
    · subst hj
      by_cases hi : i = reebIdx k
      · subst hi; simp [stdPhi]
      · have hne : reebIdx k ≠ oddPairIdx i :=
          Ne.symm (mt (oddPairIdx_eq_reeb_iff i).mp hi)
        simp [stdPhi, hne]
    · simp [stdReebVec, hj]
  eta_phi := by
    ext j
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = reebIdx k
    · subst hi; simp [stdPhi]
    · simp [stdReebVec, hi]

/-- 反对称性（欧氏度量相容）：`φᵀ = -φ`。 -/
theorem stdAlmostContact_skew (k : ℕ) :
    (stdAlmostContact k).φᵀ = -(stdAlmostContact k).φ := by
  ext i j
  simp only [stdAlmostContact, Matrix.transpose_apply, Matrix.neg_apply, stdPhi, Matrix.of_apply]
  by_cases hj : j = reebIdx k
  · subst hj
    by_cases hi : i = reebIdx k
    · subst hi; simp
    · have hne : reebIdx k ≠ oddPairIdx i :=
        Ne.symm (mt (oddPairIdx_eq_reeb_iff i).mp hi)
      simp [hne]
  · by_cases hij : i = oddPairIdx j
    · subst hij
      have hpair_ne : oddPairIdx j ≠ reebIdx k := mt (oddPairIdx_eq_reeb_iff j).mp hj
      simp only [hj, hpair_ne, ne_eq, not_false_eq_true, true_and, ↓reduceIte,
        oddPairIdx_involutive, oddPairIdx_mod_two hj]
      split_ifs <;> first | contradiction | norm_num
    · have hji : j ≠ oddPairIdx i := by
        intro h
        apply hij
        rw [h, oddPairIdx_involutive]
      simp [hij, hji]

/-- 度量相容正交投影律：`φᵀ * φ = I - ξ ⊗ η`（在 Reeb 暗通道上退化为零，在水平分布上为等距）。 -/
theorem stdAlmostContact_metric_compat (k : ℕ) :
    (stdAlmostContact k).φᵀ * (stdAlmostContact k).φ =
      1 - Matrix.vecMulVec (stdAlmostContact k).ξ (stdAlmostContact k).η := by
  rw [stdAlmostContact_skew, neg_mul, (stdAlmostContact k).phi_sq]
  ext i j
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply]
  ring

/-- 主定理：任意奇数维实空间 `ℝⁿ` 必存在反对称几乎切触度量结构。 -/
theorem exists_almost_contact_of_odd {n : ℕ} (hodd : Odd n) :
    ∃ S : AlmostContactStructure n ℝ, S.φᵀ = -S.φ := by
  rcases hodd with ⟨k, rfl⟩
  exact ⟨stdAlmostContact k, stdAlmostContact_skew k⟩

end STG

#print axioms STG.stdAlmostContact
#print axioms STG.stdAlmostContact_skew
#print axioms STG.stdAlmostContact_metric_compat
#print axioms STG.exists_almost_contact_of_odd
