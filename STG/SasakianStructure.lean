import STG.ContactConeLift
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Sasakian Transverse Complex Structure & Kähler Cone Symplectic Invariance (Tier A — Module 20)

承接 `STG.AlmostContactAlgebra` 与 `STG.ContactConeLift`，在任意交换环 `K` 上建立奇数维
几乎切触度量结构的 Sasakian 几何核心兼容性：
1. 横截水平切触子空间复结构限制：`φ * P_H = P_H * φ = φ` 且 `(φ * P_H)^2 = -P_H`；
2. 切触基本 2-形式 Reeb 核退化性：`(-φ) *ᵥ ξ = 0`；
3. Kähler 锥辛形式非退化性与 `J_cone`-辛不变性：`J_coneᵀ * (-J_cone) * J_cone = -J_cone`；
4. 奇数维标准结构 `stdAlmostContact k` 的 Sasakian 锥兼容性实例化。
-/

/-- 水平切触投影与 `-φ²` 的恒等关系：`P_H = -(φ * φ)`。 -/
lemma AlmostContactStructure.projH_eq_neg_phi_sq {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    S.projH = -(S.phi * S.phi) := by
  unfold AlmostContactStructure.projH AlmostContactStructure.projV
  rw [S.phi_sq]
  abel

/-- `φ` 右吸收水平投影：`φ * P_H = φ`。 -/
theorem AlmostContactStructure.phi_mul_projH {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    S.phi * S.projH = S.phi := by
  rw [S.projH_eq_neg_phi_sq, mul_neg, ← Matrix.mul_assoc]
  have h3 : S.phi * S.phi * S.phi + S.phi = 0 := by
    have hc := S.phi_cube_add_phi
    simpa [pow_succ, pow_zero, Matrix.one_mul] using hc
  calc -(S.phi * S.phi * S.phi)
      = -(S.phi * S.phi * S.phi) + (S.phi * S.phi * S.phi + S.phi) := by rw [h3, add_zero]
    _ = S.phi := by abel

/-- `φ` 左吸收水平投影：`P_H * φ = φ`。 -/
theorem AlmostContactStructure.projH_mul_phi {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    S.projH * S.phi = S.phi := by
  rw [S.projH_eq_neg_phi_sq, neg_mul]
  have h3 : S.phi * S.phi * S.phi + S.phi = 0 := by
    have hc := S.phi_cube_add_phi
    simpa [pow_succ, pow_zero, Matrix.one_mul] using hc
  calc -(S.phi * S.phi * S.phi)
      = -(S.phi * S.phi * S.phi) + (S.phi * S.phi * S.phi + S.phi) := by rw [h3, add_zero]
    _ = S.phi := by abel

/-- `φ` 与水平切触投影精确对易：`φ * P_H = P_H * φ`。 -/
theorem AlmostContactStructure.phi_comm_projH {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    S.phi * S.projH = S.projH * S.phi := by
  rw [S.phi_mul_projH, S.projH_mul_phi]

/-- 水平切触子空间上的严格复结构限制：`(φ * P_H)^2 = -P_H`。 -/
theorem AlmostContactStructure.phi_projH_sq {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    (S.phi * S.projH) ^ 2 = -S.projH := by
  rw [S.phi_mul_projH, sq, S.projH_eq_neg_phi_sq, neg_neg]

/-- 切触基本 2-形式矩阵 `Φ = -φ` 的 Reeb 核退化性：`(-φ) *ᵥ ξ = 0`。 -/
theorem AlmostContactStructure.fundamentalForm_mulVec_xi {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    (-S.phi).mulVec S.xi = 0 := by
  rw [Matrix.neg_mulVec, S.phi_xi, neg_zero]

/-- Kähler 锥辛形式矩阵 `Ω_cone = -J_cone` 的非退化平方律：`(-J_cone) * (-J_cone) = -I_{n+1}`。 -/
theorem AlmostContactStructure.coneSymplectic_sq {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K) :
    (-S.coneJ) * (-S.coneJ) = -1 := by
  rw [neg_mul_neg, S.coneJ_sq]

/-- Kähler 锥辛不变性主定理：在 `φᵀ = -φ` 且 `ξ = η` 下，
    `J_coneᵀ * (-J_cone) * J_cone = -J_cone`。 -/
theorem AlmostContactStructure.coneSymplectic_invariance {n : ℕ} {K : Type*} [CommRing K]
    (S : AlmostContactStructure n K)
    (hskew : S.phiᵀ = -S.phi) (hdual : S.xi = S.eta) :
    S.coneJᵀ * (-S.coneJ) * S.coneJ = -S.coneJ := by
  rw [S.coneJ_skew hskew hdual, neg_mul_neg, S.coneJ_sq, neg_mul, Matrix.one_mul]

/-- 奇数维标准结构 `stdAlmostContact k` 满足代数 Sasakian / Kähler 锥辛不变性。 -/
theorem stdAlmostContact_sasakian_cone_compatible (k : ℕ) :
    (stdAlmostContact k).coneJᵀ * (-(stdAlmostContact k).coneJ) *
      (stdAlmostContact k).coneJ = -(stdAlmostContact k).coneJ :=
  (stdAlmostContact k).coneSymplectic_invariance (stdAlmostContact_skew k) rfl

end STG

#print axioms STG.AlmostContactStructure.phi_mul_projH
#print axioms STG.AlmostContactStructure.projH_mul_phi
#print axioms STG.AlmostContactStructure.phi_comm_projH
#print axioms STG.AlmostContactStructure.phi_projH_sq
#print axioms STG.AlmostContactStructure.fundamentalForm_mulVec_xi
#print axioms STG.AlmostContactStructure.coneSymplectic_sq
#print axioms STG.AlmostContactStructure.coneSymplectic_invariance
#print axioms STG.stdAlmostContact_sasakian_cone_compatible
