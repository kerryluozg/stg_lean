import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace STG

/-!
# STG Algebra Closure (Tier A — Module 2)

在抽象 `SpectralPackage` 下完成三项零根式、零 `sorry` 的机械证明：
1. 无根式矩阵单位 `E_tilde` / `E_minus` 的完整 `M_q(K)` 乘法表与代数同态嵌入 `matrixRep`；
2. 暗通道投影 `P_dark` 的左右零泄漏与暗区算子完全解耦；
3. 跨频复结构交织与瞬移定理（含源频无关性、平方为 `-E_tilde m m` 及单重频精确恢复 `J_mode m`）。
-/

structure SpectralPackage (K : Type*) (A : Type*) [Field K] [Ring A] [Algebra K A] (q : ℕ) where
  P : Fin q → A
  J : A
  F : A
  w : Fin q → K
  P_mul : ∀ m l : Fin q, P m * P l = if m = l then P m else 0
  J_comm_P : ∀ m : Fin q, J * P m = P m * J
  J_sq_P : ∀ m : Fin q, J * J * P m = -P m
  F_P_F : ∀ m : Fin q, F * P m * F = w m • F
  F_JP_F : ∀ m : Fin q, F * (J * P m) * F = 0
  w_ne_zero : ∀ m : Fin q, w m ≠ 0

namespace SpectralPackage

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {q : ℕ}
variable (S : SpectralPackage K A q)

/-! ### 基础谱投影与局部复结构 -/

lemma P_idem (m : Fin q) : S.P m * S.P m = S.P m := by
  simpa using S.P_mul m m

lemma P_orth {m l : Fin q} (h : m ≠ l) : S.P m * S.P l = 0 := by
  simpa [h] using S.P_mul m l

def J_mode (m : Fin q) : A := S.J * S.P m

lemma J_mode_eq_P_mul_J (m : Fin q) : S.J_mode m = S.P m * S.J :=
  S.J_comm_P m

lemma J_P_J (m : Fin q) : S.J * S.P m * S.J = -S.P m := by
  calc S.J * S.P m * S.J = S.J * (S.P m * S.J) := mul_assoc _ _ _
    _ = S.J * (S.J * S.P m) := by rw [← S.J_comm_P m]
    _ = S.J * S.J * S.P m := (mul_assoc _ _ _).symm
    _ = -S.P m := S.J_sq_P m

lemma J_mode_sq (m : Fin q) : S.J_mode m * S.J_mode m = -S.P m := by
  unfold J_mode
  calc (S.J * S.P m) * (S.J * S.P m) = (S.J * S.P m * S.J) * S.P m := by simp only [mul_assoc]
    _ = (-S.P m) * S.P m := by rw [S.J_P_J m]
    _ = -(S.P m * S.P m) := neg_mul _ _
    _ = -S.P m := by rw [S.P_idem m]

lemma J_mode_orth {m l : Fin q} (h : m ≠ l) : S.J_mode m * S.J_mode l = 0 := by
  unfold J_mode
  calc (S.J * S.P m) * (S.J * S.P l) = S.J * (S.P m * S.J) * S.P l := by simp only [mul_assoc]
    _ = S.J * (S.J * S.P m) * S.P l := by rw [← S.J_comm_P m]
    _ = S.J * S.J * (S.P m * S.P l) := by simp only [mul_assoc]
    _ = 0 := by rw [S.P_orth h, mul_zero]

/-! ### Part 1: 无根式矩阵单位与 M_q(K) 乘法闭环 -/

def G : A := S.F - S.J * S.F * S.J
def H : A := S.F + S.J * S.F * S.J

def E_tilde (m l : Fin q) : A := (S.w l)⁻¹ • (S.P m * S.G * S.P l)
def E_minus (m l : Fin q) : A := (S.w l)⁻¹ • (S.P m * S.H * S.P l)

private lemma F_P_JFJ (m : Fin q) : S.F * S.P m * (S.J * S.F * S.J) = 0 := by
  calc S.F * S.P m * (S.J * S.F * S.J)
      = (S.F * (S.P m * S.J) * S.F) * S.J := by simp only [mul_assoc]
    _ = (S.F * (S.J * S.P m) * S.F) * S.J := by rw [← S.J_comm_P m]
    _ = 0 * S.J := by rw [S.F_JP_F m]
    _ = 0 := zero_mul _

private lemma JFJ_P_F (m : Fin q) : (S.J * S.F * S.J) * S.P m * S.F = 0 := by
  calc (S.J * S.F * S.J) * S.P m * S.F
      = S.J * (S.F * (S.J * S.P m) * S.F) := by simp only [mul_assoc]
    _ = S.J * 0 := by rw [S.F_JP_F m]
    _ = 0 := mul_zero _

private lemma JFJ_P_JFJ (m : Fin q) :
    (S.J * S.F * S.J) * S.P m * (S.J * S.F * S.J) = -(S.w m • (S.J * S.F * S.J)) := by
  calc (S.J * S.F * S.J) * S.P m * (S.J * S.F * S.J)
      = S.J * S.F * (S.J * S.P m * S.J) * S.F * S.J := by simp only [mul_assoc]
    _ = S.J * S.F * (-S.P m) * S.F * S.J := by rw [S.J_P_J m]
    _ = -(S.J * (S.F * S.P m * S.F) * S.J) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(S.J * (S.w m • S.F) * S.J) := by rw [S.F_P_F m]
    _ = -(S.w m • (S.J * S.F * S.J)) := by simp only [mul_smul_comm, smul_mul_assoc]

lemma G_P_G (m : Fin q) : S.G * S.P m * S.G = S.w m • S.G := by
  unfold G
  simp only [sub_mul, mul_sub, S.F_P_F m, S.F_P_JFJ m, S.JFJ_P_F m, S.JFJ_P_JFJ m, sub_zero, zero_sub, neg_neg, smul_sub]

lemma H_P_H (m : Fin q) : S.H * S.P m * S.H = S.w m • S.G := by
  unfold G H
  simp only [add_mul, mul_add, S.F_P_F m, S.F_P_JFJ m, S.JFJ_P_F m, S.JFJ_P_JFJ m, add_zero, zero_add, smul_sub, sub_eq_add_neg]

lemma G_P_H (m : Fin q) : S.G * S.P m * S.H = S.w m • S.H := by
  unfold G H
  simp only [sub_mul, add_mul, mul_add, mul_sub, S.F_P_F m, S.F_P_JFJ m, S.JFJ_P_F m, S.JFJ_P_JFJ m, add_zero, zero_add, sub_neg_eq_add, smul_add]

lemma H_P_G (m : Fin q) : S.H * S.P m * S.G = S.w m • S.H := by
  unfold G H
  simp only [add_mul, sub_mul, mul_sub, mul_add, S.F_P_F m, S.F_P_JFJ m, S.JFJ_P_F m, S.JFJ_P_JFJ m, sub_zero, zero_sub, neg_neg, smul_add]

private lemma unit_mul_aux (X Y Z : A) (hXYZ : ∀ a : Fin q, X * S.P a * Y = S.w a • Z)
    (m l a b : Fin q) :
    ((S.w l)⁻¹ • (S.P m * X * S.P l)) * ((S.w b)⁻¹ • (S.P a * Y * S.P b)) =
    if l = a then (S.w b)⁻¹ • (S.P m * Z * S.P b) else 0 := by
  by_cases h : l = a
  · subst a
    rw [if_pos rfl]
    have hcore : S.P m * X * S.P l * (S.P l * Y * S.P b) = S.w l • (S.P m * Z * S.P b) := by
      calc S.P m * X * S.P l * (S.P l * Y * S.P b)
          = S.P m * X * (S.P l * S.P l) * Y * S.P b := by simp only [mul_assoc]
        _ = S.P m * (X * S.P l * Y) * S.P b := by rw [S.P_idem l]; simp only [mul_assoc]
        _ = S.P m * (S.w l • Z) * S.P b := by rw [hXYZ l]
        _ = S.w l • (S.P m * Z * S.P b) := by simp only [mul_smul_comm, smul_mul_assoc]
    calc (S.w l)⁻¹ • (S.P m * X * S.P l) * ((S.w b)⁻¹ • (S.P l * Y * S.P b))
        = ((S.w l)⁻¹ * (S.w b)⁻¹) • (S.P m * X * S.P l * (S.P l * Y * S.P b)) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ((S.w l)⁻¹ * (S.w b)⁻¹ * S.w l) • (S.P m * Z * S.P b) := by
            rw [hcore, smul_smul]
      _ = (S.w b)⁻¹ • (S.P m * Z * S.P b) := by
            congr 1; rw [mul_right_comm, inv_mul_cancel₀ (S.w_ne_zero l), one_mul]
  · rw [if_neg h]
    have hzero : S.P m * X * S.P l * (S.P a * Y * S.P b) = 0 := by
      calc S.P m * X * S.P l * (S.P a * Y * S.P b)
          = S.P m * X * (S.P l * S.P a) * Y * S.P b := by simp only [mul_assoc]
        _ = 0 := by rw [S.P_orth h]; simp only [mul_zero, zero_mul]
    simp only [smul_mul_assoc, mul_smul_comm, hzero, smul_zero]

theorem E_tilde_mul (m l a b : Fin q) :
    S.E_tilde m l * S.E_tilde a b = if l = a then S.E_tilde m b else 0 :=
  S.unit_mul_aux S.G S.G S.G S.G_P_G m l a b

theorem E_minus_mul_E_minus (m l a b : Fin q) :
    S.E_minus m l * S.E_minus a b = if l = a then S.E_tilde m b else 0 :=
  S.unit_mul_aux S.H S.H S.G S.H_P_H m l a b

theorem E_tilde_mul_E_minus (m l a b : Fin q) :
    S.E_tilde m l * S.E_minus a b = if l = a then S.E_minus m b else 0 :=
  S.unit_mul_aux S.G S.H S.H S.G_P_H m l a b

theorem E_minus_mul_E_tilde (m l a b : Fin q) :
    S.E_minus m l * S.E_tilde a b = if l = a then S.E_minus m b else 0 :=
  S.unit_mul_aux S.H S.G S.H S.H_P_G m l a b

def matrixRep (C : Matrix (Fin q) (Fin q) K) : A :=
  ∑ m : Fin q, ∑ l : Fin q, C m l • S.E_tilde m l

theorem matrixRep_mul (C D : Matrix (Fin q) (Fin q) K) :
    S.matrixRep (C * D) = S.matrixRep C * S.matrixRep D := by
  unfold matrixRep
  symm
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  have hstep :
      ∑ l : Fin q, (C m l • S.E_tilde m l) * (∑ a : Fin q, ∑ b : Fin q, D a b • S.E_tilde a b) =
      ∑ l : Fin q, ∑ b : Fin q, (C m l * D l b) • S.E_tilde m b := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    have hinner :
        ∑ a : Fin q, (C m l • S.E_tilde m l) * (∑ b : Fin q, D a b • S.E_tilde a b) =
        ∑ a : Fin q, if l = a then ∑ b : Fin q, (C m l * D a b) • S.E_tilde m b else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : l = a
      · subst a
        rw [if_pos rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, S.E_tilde_mul, if_pos rfl]
      · rw [if_neg h, Finset.mul_sum]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, S.E_tilde_mul, if_neg h, smul_zero, smul_zero]
    rw [hinner, Finset.sum_ite_eq, if_pos (Finset.mem_univ l)]
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_apply, Finset.sum_smul]

theorem matrixRep_one : S.matrixRep 1 = ∑ m : Fin q, S.E_tilde m m := by
  unfold matrixRep
  refine Finset.sum_congr rfl fun m _ => ?_
  have h : ∑ l : Fin q, (1 : Matrix (Fin q) (Fin q) K) m l • S.E_tilde m l =
      ∑ l : Fin q, if m = l then S.E_tilde m l else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hml : m = l
    · subst aml; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hml]
  rw [h, Finset.sum_ite_eq, if_pos (Finset.mem_univ m)]

/-! ### Part 2: 暗通道零泄漏与暗区算子完全解耦 -/

def P_bright : A := ∑ m : Fin q, S.P m
def P_dark : A := 1 - S.P_bright

lemma P_mul_P_bright (m : Fin q) : S.P m * S.P_bright = S.P m := by
  unfold P_bright
  rw [Finset.mul_sum]
  have h : ∑ k : Fin q, S.P m * S.P k = ∑ k : Fin q, if m = k then S.P m else 0 :=
    Finset.sum_congr rfl fun k _ => S.P_mul m k
  rw [h, Finset.sum_ite_eq, if_pos (Finset.mem_univ m)]

lemma P_bright_mul_P (m : Fin q) : S.P_bright * S.P m = S.P m := by
  unfold P_bright
  rw [Finset.sum_mul]
  have h : ∑ k : Fin q, S.P k * S.P m = ∑ k : Fin q, if k = m then S.P k else 0 :=
    Finset.sum_congr rfl fun k _ => S.P_mul k m
  rw [h, Finset.sum_ite_eq', if_pos (Finset.mem_univ m)]

lemma P_bright_idem : S.P_bright * S.P_bright = S.P_bright := by
  calc S.P_bright * S.P_bright = (∑ m : Fin q, S.P m) * S.P_bright := rfl
    _ = ∑ m : Fin q, S.P m * S.P_bright := Finset.sum_mul _ _ _
    _ = ∑ m : Fin q, S.P m := Finset.sum_congr rfl fun m _ => S.P_mul_P_bright m
    _ = S.P_bright := rfl

lemma P_dark_idem : S.P_dark * S.P_dark = S.P_dark := by
  unfold P_dark
  simp only [sub_mul, mul_sub, one_mul, mul_one, S.P_bright_idem]
  abel

lemma P_mul_P_dark (m : Fin q) : S.P m * S.P_dark = 0 := by
  unfold P_dark
  rw [mul_sub, mul_one, S.P_mul_P_bright m, sub_self]

lemma P_dark_mul_P (m : Fin q) : S.P_dark * S.P m = 0 := by
  unfold P_dark
  rw [sub_mul, one_mul, S.P_bright_mul_P m, sub_self]

theorem dark_channel_zero_leakage_units (m l : Fin q) :
    S.P_dark * S.E_tilde m l = 0 ∧ S.E_tilde m l * S.P_dark = 0 ∧
    S.P_dark * S.E_minus m l = 0 ∧ S.E_minus m l * S.P_dark = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold E_tilde
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, S.P_dark_mul_P m, zero_mul, zero_mul, smul_zero]
  · unfold E_tilde
    rw [smul_mul_assoc, mul_assoc, S.P_mul_P_dark l, mul_zero, smul_zero]
  · unfold E_minus
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, S.P_dark_mul_P m, zero_mul, zero_mul, smul_zero]
  · unfold E_minus
    rw [smul_mul_assoc, mul_assoc, S.P_mul_P_dark l, mul_zero, smul_zero]

theorem dark_channel_zero_leakage (C : Matrix (Fin q) (Fin q) K) :
    S.P_dark * S.matrixRep C = 0 ∧ S.matrixRep C * S.P_dark = 0 := by
  unfold matrixRep
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [mul_smul_comm, (S.dark_channel_zero_leakage_units m l).1, smul_zero]
  · rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [smul_mul_assoc, (S.dark_channel_zero_leakage_units m l).2.1, smul_zero]

theorem dark_sector_decoupling (C : Matrix (Fin q) (Fin q) K) (X : A)
    (hX : S.P_dark * X * S.P_dark = X) :
    S.matrixRep C * X = 0 ∧ X * S.matrixRep C = 0 := by
  obtain ⟨hL, hR⟩ := S.dark_channel_zero_leakage C
  constructor
  · calc S.matrixRep C * X = S.matrixRep C * (S.P_dark * X * S.P_dark) := by rw [hX]
      _ = (S.matrixRep C * S.P_dark) * (X * S.P_dark) := by simp only [mul_assoc]
      _ = 0 := by rw [hR, zero_mul]
  · calc X * S.matrixRep C = (S.P_dark * X * S.P_dark) * S.matrixRep C := by rw [hX]
      _ = (S.P_dark * X) * (S.P_dark * S.matrixRep C) := by simp only [mul_assoc]
      _ = 0 := by rw [hL, mul_zero]

/-! ### Part 3: 跨频复结构交织与瞬移定理 -/

private lemma PF_P_J (m l : Fin q) :
    S.P m * S.F * S.P l * (S.J * S.P l) = S.P m * S.F * S.J * S.P l := by
  calc S.P m * S.F * S.P l * (S.J * S.P l)
      = S.P m * S.F * (S.P l * S.J) * S.P l := by simp only [mul_assoc]
    _ = S.P m * S.F * (S.J * S.P l) * S.P l := by rw [← S.J_comm_P l]
    _ = S.P m * S.F * S.J * (S.P l * S.P l) := by simp only [mul_assoc]
    _ = S.P m * S.F * S.J * S.P l := by rw [S.P_idem l]

private lemma PJFJ_P_J (m l : Fin q) :
    S.P m * (S.J * S.F * S.J) * S.P l * (S.J * S.P l) = -(S.P m * S.J * S.F * S.P l) := by
  calc S.P m * (S.J * S.F * S.J) * S.P l * (S.J * S.P l)
      = S.P m * S.J * S.F * (S.J * S.P l * S.J) * S.P l := by simp only [mul_assoc]
    _ = S.P m * S.J * S.F * (-S.P l) * S.P l := by rw [S.J_P_J l]
    _ = -(S.P m * S.J * S.F * (S.P l * S.P l)) := by simp only [mul_neg, neg_mul, mul_assoc]
    _ = -(S.P m * S.J * S.F * S.P l) := by rw [S.P_idem l]

private lemma J_P_PF (m l : Fin q) :
    (S.J * S.P m) * (S.P m * S.F * S.P l) = S.P m * S.J * S.F * S.P l := by
  calc (S.J * S.P m) * (S.P m * S.F * S.P l)
      = S.J * (S.P m * S.P m) * S.F * S.P l := by simp only [mul_assoc]
    _ = (S.J * S.P m) * S.F * S.P l := by rw [S.P_idem m]
    _ = S.P m * S.J * S.F * S.P l := by rw [S.J_comm_P m]

private lemma J_P_PJFJ (m l : Fin q) :
    (S.J * S.P m) * (S.P m * (S.J * S.F * S.J) * S.P l) = -(S.P m * S.F * S.J * S.P l) := by
  calc (S.J * S.P m) * (S.P m * (S.J * S.F * S.J) * S.P l)
      = S.J * (S.P m * S.P m) * S.J * S.F * S.J * S.P l := by simp only [mul_assoc]
    _ = (S.J * S.P m * S.J) * S.F * S.J * S.P l := by rw [S.P_idem m]
    _ = (-S.P m) * S.F * S.J * S.P l := by rw [S.J_P_J m]
    _ = -(S.P m * S.F * S.J * S.P l) := by simp only [neg_mul]

theorem E_tilde_intertwine_J_mode (m l : Fin q) :
    S.E_tilde m l * S.J_mode l = S.J_mode m * S.E_tilde m l := by
  unfold E_tilde G J_mode
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  have hL : S.P m * (S.F - S.J * S.F * S.J) * S.P l * (S.J * S.P l) =
      S.P m * S.F * S.J * S.P l + S.P m * S.J * S.F * S.P l := by
    simp only [mul_sub, sub_mul, S.PF_P_J m l, S.PJFJ_P_J m l, sub_neg_eq_add]
  have hR : (S.J * S.P m) * (S.P m * (S.F - S.J * S.F * S.J) * S.P l) =
      S.P m * S.J * S.F * S.P l + S.P m * S.F * S.J * S.P l := by
    simp only [mul_sub, sub_mul, S.J_P_PF m l, S.J_P_PJFJ m l, sub_neg_eq_add]
  rw [hL, hR, add_comm]

theorem E_minus_anti_intertwine_J_mode (m l : Fin q) :
    S.E_minus m l * S.J_mode l = -(S.J_mode m * S.E_minus m l) := by
  unfold E_minus H J_mode
  rw [smul_mul_assoc, mul_smul_comm, ← smul_neg]
  congr 1
  have hL : S.P m * (S.F + S.J * S.F * S.J) * S.P l * (S.J * S.P l) =
      S.P m * S.F * S.J * S.P l + -(S.P m * S.J * S.F * S.P l) := by
    simp only [mul_add, add_mul, S.PF_P_J m l, S.PJFJ_P_J m l]
  have hR : (S.J * S.P m) * (S.P m * (S.F + S.J * S.F * S.J) * S.P l) =
      S.P m * S.J * S.F * S.P l + -(S.P m * S.F * S.J * S.P l) := by
    simp only [mul_add, add_mul, S.J_P_PF m l, S.J_P_PJFJ m l]
  rw [hL, hR]
  abel

theorem E_tilde_comm_J (m l : Fin q) : S.E_tilde m l * S.J = S.J * S.E_tilde m l := by
  have hR : S.E_tilde m l * S.J = S.E_tilde m l * S.J_mode l := by
    unfold E_tilde J_mode
    rw [smul_mul_assoc, smul_mul_assoc]
    congr 1
    calc S.P m * S.G * S.P l * S.J
        = S.P m * S.G * (S.P l * S.P l) * S.J := by rw [S.P_idem l]
      _ = S.P m * S.G * S.P l * (S.P l * S.J) := by simp only [mul_assoc]
      _ = S.P m * S.G * S.P l * (S.J * S.P l) := by rw [← S.J_comm_P l]
  have hL : S.J * S.E_tilde m l = S.J_mode m * S.E_tilde m l := by
    unfold E_tilde J_mode
    rw [mul_smul_comm, mul_smul_comm]
    congr 1
    calc S.J * (S.P m * S.G * S.P l)
        = S.J * ((S.P m * S.P m) * S.G * S.P l) := by rw [S.P_idem m]
      _ = (S.J * S.P m) * (S.P m * S.G * S.P l) := by simp only [mul_assoc]
  rw [hR, hL, S.E_tilde_intertwine_J_mode m l]

theorem matrixRep_comm_J (C : Matrix (Fin q) (Fin q) K) :
    S.matrixRep C * S.J = S.J * S.matrixRep C := by
  unfold matrixRep
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, S.E_tilde_comm_J m l]

theorem complex_structure_teleportation (m l : Fin q) :
    let J_tele := S.E_tilde m l * S.J_mode l * S.E_tilde l m
    let J_tele_minus := S.E_minus m l * S.J_mode l * S.E_minus l m
    J_tele = S.J_mode m * S.E_tilde m m ∧
    J_tele = S.E_tilde m m * S.J_mode m ∧
    J_tele * J_tele = -S.E_tilde m m ∧
    J_tele_minus = -(S.J_mode m * S.E_tilde m m) := by
  intro J_tele J_tele_minus
  have h1 : J_tele = S.J_mode m * S.E_tilde m m := by
    dsimp only [J_tele]
    rw [S.E_tilde_intertwine_J_mode m l, mul_assoc, S.E_tilde_mul m l l m, if_pos rfl]
  have h2 : J_tele = S.E_tilde m m * S.J_mode m := by
    rw [h1, ← S.E_tilde_intertwine_J_mode m m]
  have hP_E : S.P m * S.E_tilde m m = S.E_tilde m m := by
    unfold E_tilde
    rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, S.P_idem m]
  have h3 : J_tele * J_tele = -S.E_tilde m m := by
    calc J_tele * J_tele
        = (S.J_mode m * S.E_tilde m m) * (S.J_mode m * S.E_tilde m m) := by rw [h1]
      _ = S.J_mode m * (S.E_tilde m m * S.J_mode m) * S.E_tilde m m := by simp only [mul_assoc]
      _ = S.J_mode m * (S.J_mode m * S.E_tilde m m) * S.E_tilde m m := by
            rw [S.E_tilde_intertwine_J_mode m m]
      _ = (S.J_mode m * S.J_mode m) * (S.E_tilde m m * S.E_tilde m m) := by simp only [mul_assoc]
      _ = (-S.P m) * S.E_tilde m m := by rw [S.J_mode_sq m, S.E_tilde_mul m m m m, if_pos rfl]
      _ = -(S.P m * S.E_tilde m m) := neg_mul _ _
      _ = -S.E_tilde m m := by rw [hP_E]
  have h4 : J_tele_minus = -(S.J_mode m * S.E_tilde m m) := by
    dsimp only [J_tele_minus]
    rw [S.E_minus_anti_intertwine_J_mode m l, neg_mul, mul_assoc,
      S.E_minus_mul_E_minus m l l m, if_pos rfl]
  exact ⟨h1, h2, h3, h4⟩

theorem complex_structure_teleportation_simple (m l : Fin q)
    (hsimple : S.E_tilde m m = S.P m) :
    S.E_tilde m l * S.J_mode l * S.E_tilde l m = S.J_mode m ∧
    S.E_minus m l * S.J_mode l * S.E_minus l m = -S.J_mode m := by
  obtain ⟨h1, _, _, h4⟩ := S.complex_structure_teleportation m l
  have hJmP : S.J_mode m * S.P m = S.J_mode m := by
    unfold J_mode; rw [mul_assoc, S.P_idem m]
  exact ⟨by rw [h1, hsimple, hJmP], by rw [h4, hsimple, hJmP]⟩

theorem complex_structure_teleportation_source_indep (m l₁ l₂ : Fin q) :
    S.E_tilde m l₁ * S.J_mode l₁ * S.E_tilde l₁ m =
    S.E_tilde m l₂ * S.J_mode l₂ * S.E_tilde l₂ m := by
  rw [(S.complex_structure_teleportation m l₁).1, (S.complex_structure_teleportation m l₂).1]

end SpectralPackage
end STG

#print axioms STG.SpectralPackage.E_tilde_mul
#print axioms STG.SpectralPackage.E_minus_mul_E_minus
#print axioms STG.SpectralPackage.matrixRep_mul
#print axioms STG.SpectralPackage.dark_channel_zero_leakage
#print axioms STG.SpectralPackage.dark_sector_decoupling
#print axioms STG.SpectralPackage.E_tilde_intertwine_J_mode
#print axioms STG.SpectralPackage.complex_structure_teleportation
#print axioms STG.SpectralPackage.complex_structure_teleportation_simple
