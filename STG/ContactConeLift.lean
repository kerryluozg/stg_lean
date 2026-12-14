import STG.AlmostContactAlgebra
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Almost Contact Projection Decomposition & Kähler Cone Lift (Tier A — Module 15)

承接 `STG.AlmostContactAlgebra` 与 `STG.ParityDichotomy`，在任意交换环 `K` 上建立：
1. Reeb 垂直投影 `P_V = ξ ⊗ η` 与水平投影 `P_H = I - ξ ⊗ η` 的正交幂等分解；
2. Yano `f`-结构三次恒等式 `φ³ + φ = 0`；
3. Sasakian / Kähler 锥复化算子 `J_cone ∈ M_{n+1}(K)` 满足 `J_cone² = -I` 及反对称保持律。
-/

variable {n : ℕ} {K : Type*} [CommRing K]

/-- Reeb 垂直投影：`P_V = ξ ⊗ η`。 -/
def AlmostContactStructure.projV (S : AlmostContactStructure n K) : Matrix (Fin n) (Fin n) K :=
  Matrix.vecMulVec S.ξ S.η

/-- 水平切触分布投影：`P_H = I - ξ ⊗ η`。 -/
def AlmostContactStructure.projH (S : AlmostContactStructure n K) : Matrix (Fin n) (Fin n) K :=
  1 - S.projV

lemma AlmostContactStructure.projV_sq (S : AlmostContactStructure n K) :
    S.projV * S.projV = S.projV := by
  ext i j
  simp only [Matrix.mul_apply, projV, Matrix.vecMulVec_apply]
  have hsum :
      ∑ k : Fin n, S.ξ i * S.η k * (S.ξ k * S.η j) =
        S.ξ i * (∑ k : Fin n, S.η k * S.ξ k) * S.η j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have heta : ∑ k : Fin n, S.η k * S.ξ k = 1 := S.eta_xi
  rw [heta, mul_one]

/-- 水平-垂直正交幂等分解：`P_V² = P_V`, `P_H² = P_H`, `P_V * P_H = 0`, `P_H * P_V = 0`。 -/
theorem AlmostContactStructure.proj_decomp (S : AlmostContactStructure n K) :
    S.projV * S.projV = S.projV ∧
    S.projH * S.projH = S.projH ∧
    S.projV * S.projH = 0 ∧
    S.projH * S.projV = 0 := by
  have hV := S.projV_sq
  refine ⟨hV, ?_, ?_, ?_⟩
  · unfold projH
    have hexp : (1 - S.projV) * (1 - S.projV) = 1 - S.projV - S.projV + S.projV * S.projV := by
      noncomm_ring
    rw [hexp, hV]
    abel
  · unfold projH
    rw [mul_sub, mul_one, hV, sub_self]
  · unfold projH
    rw [sub_mul, one_mul, hV, sub_self]

lemma AlmostContactStructure.projV_mul_phi (S : AlmostContactStructure n K) :
    S.projV * S.φ = 0 := by
  ext i j
  simp only [Matrix.mul_apply, projV, Matrix.vecMulVec_apply, Matrix.zero_apply]
  have h0 : ∑ k : Fin n, S.η k * S.φ k j = 0 := by
    have h := congrFun S.eta_phi j
    simpa [Matrix.vecMul, dotProduct] using h
  have hsum :
      ∑ k : Fin n, S.ξ i * S.η k * S.φ k j = S.ξ i * ∑ k : Fin n, S.η k * S.φ k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, h0, mul_zero]

/-- Yano `f`-结构三次恒等式：`φ³ + φ = 0`。 -/
theorem AlmostContactStructure.phi_cube_add_phi (S : AlmostContactStructure n K) :
    S.φ * S.φ * S.φ + S.φ = 0 := by
  rw [S.phi_sq, add_mul, neg_mul, one_mul]
  change -S.φ + S.projV * S.φ + S.φ = 0
  rw [S.projV_mul_phi]
  abel

/-- Sasakian / Kähler 锥复化算子：`J_cone ∈ M_{n+1}(K)`（将 `Fin n ⊕ Unit` 嵌入全局复结构）。 -/
def AlmostContactStructure.coneJ (S : AlmostContactStructure n K) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K :=
  Matrix.fromBlocks S.φ (Matrix.of fun i _ => -S.ξ i) (Matrix.of fun _ j => S.η j) 0

/-- 锥复化主定理：任意几乎切触结构典范诱导出 `n + 1` 维全局复结构 `J_cone² = -I`。 -/
theorem AlmostContactStructure.coneJ_sq (S : AlmostContactStructure n K) :
    S.coneJ * S.coneJ = -1 := by
  have hneg1 : (-1 : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) K) =
      Matrix.fromBlocks (-1) 0 0 (-1) := by
    simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
  rw [coneJ, Matrix.fromBlocks_multiply, hneg1]
  congr 1
  · rw [S.phi_sq]
    have hBC :
        (Matrix.of fun i (_ : Unit) => -S.ξ i) * (Matrix.of fun (_ : Unit) j => S.η j) =
          -Matrix.vecMulVec S.ξ S.η := by
      ext i j
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
    rw [hBC]
    abel
  · rw [Matrix.mul_zero, add_zero]
    ext i u
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have h0 : ∑ k : Fin n, S.φ i k * S.ξ k = 0 := by
      have h := congrFun S.phi_xi i
      simpa [Matrix.mulVec, dotProduct] using h
    calc
      ∑ k : Fin n, S.φ i k * -S.ξ k = -(∑ k : Fin n, S.φ i k * S.ξ k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h0, neg_zero]
  · rw [Matrix.zero_mul, add_zero]
    ext u j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have h := congrFun S.eta_phi j
    simpa [Matrix.vecMul, dotProduct] using h
  · rw [mul_zero, add_zero]
    ext u v
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
      Subsingleton.elim u v, ↓reduceIte]
    have heta : ∑ k : Fin n, S.η k * S.ξ k = 1 := S.eta_xi
    calc
      ∑ k : Fin n, S.η k * -S.ξ k = -(∑ k : Fin n, S.η k * S.ξ k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ = -1 := by rw [heta]

/-- Kähler 锥反对称保持律：若 `φᵀ = -φ` 且 `ξ = η`，则 `J_coneᵀ = -J_cone`。 -/
theorem AlmostContactStructure.coneJ_skew (S : AlmostContactStructure n K)
    (hskew : S.φᵀ = -S.φ) (hξη : S.ξ = S.η) :
    S.coneJᵀ = -S.coneJ := by
  rw [coneJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hskew,
    Matrix.transpose_zero, neg_zero]
  congr 1
  · ext i u
    simp [hξη]
  · ext u j
    simp [hξη]

end STG

#print axioms STG.AlmostContactStructure.proj_decomp
#print axioms STG.AlmostContactStructure.phi_cube_add_phi
#print axioms STG.AlmostContactStructure.coneJ_sq
#print axioms STG.AlmostContactStructure.coneJ_skew
