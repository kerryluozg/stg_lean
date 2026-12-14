import STG.KricheverAlgebraic
import Mathlib.Tactic

namespace STG

/-!
# STG Trigonometric / Hyperbolic CM Realization (Tier A — Module 10)

在任意特征非 2、非 3 的域 `K` 上，采用乘法坐标 `u : Fin 3 → K` 与 `w : K`
（对应 `u_i = e^{2α q_i}, w = e^{2α z}`，完全不依赖超越函数）构造非退化
（`g2 = 4/3 ≠ 0, g3 = -8/27 ≠ 0`）的 3 粒子三角/双曲 Calogero-Moser 核，
将其完整实例化为 `FayEllipticKernel K`。
-/

/-- 单射乘法坐标差非零辅助引理。 -/
lemma trig_sub_ne_zero {K : Type*} [Field K] {u : Fin 3 → K}
    (hu : Function.Injective u) {i j : Fin 3} (hij : i ≠ j) :
    u i - u j ≠ 0 :=
  sub_ne_zero.mpr fun h => hij (hu h)

/-! ### 1. 乘法坐标下的三角/双曲 Calogero-Moser 核函数 -/

def Φ_trig {K : Type*} [Field K] (u : Fin 3 → K) (w : K) (i j : Fin 3) : K :=
  if i = j then 0 else (w + 1) / (w - 1) + (u i + u j) / (u i - u j)

def Φ'_trig {K : Type*} [Field K] (u : Fin 3 → K) (i j : Fin 3) : K :=
  if i = j then 0 else -(4 * u i * u j) / (u i - u j) ^ 2

def wp_trig {K : Type*} [Field K] (u : Fin 3 → K) (i j : Fin 3) : K :=
  if i = j then 0 else (4 * u i * u j) / (u i - u j) ^ 2 + 1 / 3

def wp'_trig {K : Type*} [Field K] (u : Fin 3 → K) (i j : Fin 3) : K :=
  if i = j then 0 else -(8 * u i * u j * (u i + u j)) / (u i - u j) ^ 3

/-! ### 2. 6 条 Fay / Weierstrass 乘法坐标恒等式 -/

lemma wp_trig_symm {K : Type*} [Field K] (u : Fin 3 → K) (i j : Fin 3) :
    wp_trig u i j = wp_trig u j i := by
  by_cases h : i = j
  · subst h; rfl
  · have hji : j ≠ i := Ne.symm h
    simp only [wp_trig, if_neg h, if_neg hji]
    have hnum : 4 * u i * u j = 4 * u j * u i := by ring
    have hden : (u i - u j) ^ 2 = (u j - u i) ^ 2 := by ring
    rw [hnum, hden]

lemma fay_trisecant_trig {K : Type*} [Field K] (u : Fin 3 → K) (w : K)
    (hu : Function.Injective u) (hw1 : w ≠ 1)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Φ_trig u w i k * Φ'_trig u k j - Φ'_trig u i k * Φ_trig u w k j =
      Φ_trig u w i j * (wp_trig u i k - wp_trig u k j) := by
  have hik : i ≠ k := Ne.symm hki
  have hkj : k ≠ j := Ne.symm hjk
  simp only [Φ_trig, Φ'_trig, wp_trig, if_neg hik, if_neg hkj, if_neg hij]
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have h1 : u i - u k ≠ 0 := trig_sub_ne_zero hu hik
  have h2 : u k - u j ≠ 0 := trig_sub_ne_zero hu hkj
  have h3 : u i - u j ≠ 0 := trig_sub_ne_zero hu hij
  field_simp [hw, h1, h2, h3]
  ring

lemma fay_pair_prod_trig {K : Type*} [Field K] (u : Fin 3 → K) (w : K)
    (hu : Function.Injective u) (hw1 : w ≠ 1) (i j : Fin 3) (hij : i ≠ j) :
    Φ_trig u w i j * Φ_trig u w j i =
      ((4 * w) / (w - 1) ^ 2 + 1 / 3) - wp_trig u i j := by
  have hji : j ≠ i := Ne.symm hij
  simp only [Φ_trig, wp_trig, if_neg hij, if_neg hji]
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have h1 : u i - u j ≠ 0 := trig_sub_ne_zero hu hij
  have h2 : u j - u i ≠ 0 := trig_sub_ne_zero hu hji
  field_simp [hw, h1, h2]
  ring

lemma fay_pair_wronskian_trig {K : Type*} [Field K] (u : Fin 3 → K) (w : K)
    (hu : Function.Injective u) (hw1 : w ≠ 1) (i j : Fin 3) (hij : i ≠ j) :
    Φ_trig u w i j * Φ'_trig u j i - Φ'_trig u i j * Φ_trig u w j i =
      wp'_trig u i j := by
  have hji : j ≠ i := Ne.symm hij
  simp only [Φ_trig, Φ'_trig, wp'_trig, if_neg hij, if_neg hji]
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have h1 : u i - u j ≠ 0 := trig_sub_ne_zero hu hij
  have h2 : u j - u i ≠ 0 := trig_sub_ne_zero hu hji
  field_simp [hw, h1, h2]
  ring

lemma fay_triple_sum_trig {K : Type*} [Field K] (u : Fin 3 → K) (w : K)
    (hu : Function.Injective u) (hw1 : w ≠ 1) :
    Φ_trig u w 0 1 * Φ_trig u w 1 2 * Φ_trig u w 2 0 +
      Φ_trig u w 0 2 * Φ_trig u w 2 1 * Φ_trig u w 1 0 =
      -(-(8 * w * (w + 1)) / (w - 1) ^ 3) + 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp only [Φ_trig, if_neg h01, if_neg h12, if_neg h20,
    if_neg h02, if_neg h21, if_neg h10]
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have d01 : u 0 - u 1 ≠ 0 := trig_sub_ne_zero hu h01
  have d12 : u 1 - u 2 ≠ 0 := trig_sub_ne_zero hu h12
  have d20 : u 2 - u 0 ≠ 0 := trig_sub_ne_zero hu h20
  have d02 : u 0 - u 2 ≠ 0 := trig_sub_ne_zero hu h02
  have d21 : u 2 - u 1 ≠ 0 := trig_sub_ne_zero hu h21
  have d10 : u 1 - u 0 ≠ 0 := trig_sub_ne_zero hu h10
  field_simp [hw, d01, d12, d20, d02, d21, d10]
  ring

lemma weierstrass_z_trig {K : Type*} [Field K]
    (h3 : (3 : K) ≠ 0) (w : K) (hw1 : w ≠ 1) :
    (-(8 * w * (w + 1)) / (w - 1) ^ 3) ^ 2 =
      4 * ((4 * w) / (w - 1) ^ 2 + 1 / 3) ^ 3 -
      (4 / 3) * ((4 * w) / (w - 1) ^ 2 + 1 / 3) - (-(8 / 27)) := by
  have hw : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 3 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h3 h3) h3
  field_simp [hw, h3, h27]
  ring

/-! ### 3. 实例化非退化 FayEllipticKernel 与自动继承推论 -/

/-- 将任意特征非 2、非 3 的域 `K` 上的 3 粒子三角/双曲 CM 构型实例化为 `FayEllipticKernel K`。 -/
def trigCMKernel {K : Type*} [Field K]
    (h3 : (3 : K) ≠ 0)
    (γ : K) (p u : Fin 3 → K) (w : K)
    (hu : Function.Injective u) (hw1 : w ≠ 1) :
    FayEllipticKernel K where
  γ := γ
  p := p
  Φ := Φ_trig u w
  Φ' := Φ'_trig u
  wp := wp_trig u
  wp' := wp'_trig u
  wp_z := (4 * w) / (w - 1) ^ 2 + 1 / 3
  wp'_z := -(8 * w * (w + 1)) / (w - 1) ^ 3
  g2 := 4 / 3
  g3 := -(8 / 27)
  c_q := 0
  wp_symm := wp_trig_symm u
  fay_trisecant := fay_trisecant_trig u w hu hw1
  fay_pair_prod := fay_pair_prod_trig u w hu hw1
  fay_pair_wronskian := fay_pair_wronskian_trig u w hu hw1
  fay_triple_sum := fay_triple_sum_trig u w hu hw1
  weierstrass_z := weierstrass_z_trig h3 w hw1

/-- 推论：非退化模不变量 `g2 = 4/3 ≠ 0, g3 = -8/27 ≠ 0` 下直接继承 Lax 方程与三守恒量。 -/
theorem trigCM_lax_and_nondegenerate {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (γ : K) (p u : Fin 3 → K) (w : K)
    (hu : Function.Injective u) (hw1 : w ≠ 1) :
    let S := trigCMKernel h3 γ p u w hu hw1
    S.g2 = 4 / 3 ∧ S.g3 = -(8 / 27) ∧
    S.g2 ≠ 0 ∧ S.g3 ≠ 0 ∧
    S.L_dot = S.L * S.M - S.M * S.L := by
  intro S
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h8 : (8 : K) ≠ 0 := by
    have : (8 : K) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
  refine ⟨rfl, rfl, div_ne_zero h4 h3, neg_ne_zero.mpr (div_ne_zero h8 h27), S.lax_equation⟩

end STG

#print axioms STG.trigCMKernel
#print axioms STG.trigCM_lax_and_nondegenerate
