import STG.KricheverAlgebraic
import Mathlib.Tactic

namespace STG

/-!
# STG Krichever Realization (Tier A — Module 7)

在任意域 `K` 上取 Weierstrass 函数的有理退化极限（`g2 = 0, g3 = 0, c_q = 0`），
将 3 粒子有理 Calogero-Moser 构型完整实例化为 `FayEllipticKernel K`，
证明抽象椭圆可积接口非空，并自动继承 `3×3` Lax 方程与三次判别式高阶项抵消。
-/

/-- 单射粒子位置差非零辅助引理。 -/
lemma sub_ne_zero_of_injective {K : Type*} [Field K] {q : Fin 3 → K}
    (hq : Function.Injective q) {i j : Fin 3} (hij : i ≠ j) :
    q i - q j ≠ 0 :=
  sub_ne_zero.mpr fun h => hij (hq h)

/-! ### 1. 有理 Calogero-Moser 核函数定义 -/

def Φ_rat {K : Type*} [Field K] (q : Fin 3 → K) (z : K) (i j : Fin 3) : K :=
  if i = j then 0 else z⁻¹ + (q i - q j)⁻¹

def Φ'_rat {K : Type*} [Field K] (q : Fin 3 → K) (i j : Fin 3) : K :=
  if i = j then 0 else -((q i - q j) ^ 2)⁻¹

def wp_rat {K : Type*} [Field K] (q : Fin 3 → K) (i j : Fin 3) : K :=
  if i = j then 0 else ((q i - q j) ^ 2)⁻¹

def wp'_rat {K : Type*} [Field K] (q : Fin 3 → K) (i j : Fin 3) : K :=
  if i = j then 0 else -2 * ((q i - q j) ^ 3)⁻¹

/-! ### 2. Fay / Weierstrass 有理恒等式引理 -/

lemma wp_rat_symm {K : Type*} [Field K] (q : Fin 3 → K) (i j : Fin 3) :
    wp_rat q i j = wp_rat q j i := by
  by_cases h : i = j
  · subst h; rfl
  · have hji : j ≠ i := Ne.symm h
    simp only [wp_rat, if_neg h, if_neg hji]
    have hsq : (q i - q j) ^ 2 = (q j - q i) ^ 2 := by ring
    rw [hsq]

lemma fay_trisecant_rat {K : Type*} [Field K] (q : Fin 3 → K) (z : K)
    (hq : Function.Injective q) (hz : z ≠ 0)
    (i j k : Fin 3) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    Φ_rat q z i k * Φ'_rat q k j - Φ'_rat q i k * Φ_rat q z k j =
      Φ_rat q z i j * (wp_rat q i k - wp_rat q k j) := by
  have hik : i ≠ k := Ne.symm hki
  have hkj : k ≠ j := Ne.symm hjk
  simp only [Φ_rat, Φ'_rat, wp_rat, if_neg hik, if_neg hkj, if_neg hij]
  have h1 : q i - q k ≠ 0 := sub_ne_zero_of_injective hq hik
  have h2 : q k - q j ≠ 0 := sub_ne_zero_of_injective hq hkj
  have h3 : q i - q j ≠ 0 := sub_ne_zero_of_injective hq hij
  field_simp [hz, h1, h2, h3]
  ring

lemma fay_pair_prod_rat {K : Type*} [Field K] (q : Fin 3 → K) (z : K)
    (hq : Function.Injective q) (hz : z ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    Φ_rat q z i j * Φ_rat q z j i = (z ^ 2)⁻¹ - wp_rat q i j := by
  have hji : j ≠ i := Ne.symm hij
  simp only [Φ_rat, wp_rat, if_neg hij, if_neg hji]
  have h1 : q i - q j ≠ 0 := sub_ne_zero_of_injective hq hij
  have h2 : q j - q i ≠ 0 := sub_ne_zero_of_injective hq hji
  field_simp [hz, h1, h2]
  ring

lemma fay_pair_wronskian_rat {K : Type*} [Field K] (q : Fin 3 → K) (z : K)
    (hq : Function.Injective q) (hz : z ≠ 0) (i j : Fin 3) (hij : i ≠ j) :
    Φ_rat q z i j * Φ'_rat q j i - Φ'_rat q i j * Φ_rat q z j i = wp'_rat q i j := by
  have hji : j ≠ i := Ne.symm hij
  simp only [Φ_rat, Φ'_rat, wp'_rat, if_neg hij, if_neg hji]
  have h1 : q i - q j ≠ 0 := sub_ne_zero_of_injective hq hij
  have h2 : q j - q i ≠ 0 := sub_ne_zero_of_injective hq hji
  field_simp [hz, h1, h2]
  ring

lemma fay_triple_sum_rat {K : Type*} [Field K] (q : Fin 3 → K) (z : K)
    (hq : Function.Injective q) (hz : z ≠ 0) :
    Φ_rat q z 0 1 * Φ_rat q z 1 2 * Φ_rat q z 2 0 +
      Φ_rat q z 0 2 * Φ_rat q z 2 1 * Φ_rat q z 1 0 =
      -(-2 * (z ^ 3)⁻¹) + 0 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  simp only [Φ_rat, if_neg h01, if_neg h12, if_neg h20,
    if_neg h02, if_neg h21, if_neg h10]
  have d01 : q 0 - q 1 ≠ 0 := sub_ne_zero_of_injective hq h01
  have d12 : q 1 - q 2 ≠ 0 := sub_ne_zero_of_injective hq h12
  have d20 : q 2 - q 0 ≠ 0 := sub_ne_zero_of_injective hq h20
  have d02 : q 0 - q 2 ≠ 0 := sub_ne_zero_of_injective hq h02
  have d21 : q 2 - q 1 ≠ 0 := sub_ne_zero_of_injective hq h21
  have d10 : q 1 - q 0 ≠ 0 := sub_ne_zero_of_injective hq h10
  field_simp [hz, d01, d12, d20, d02, d21, d10]
  ring

/-! ### 3. 实例化 FayEllipticKernel 与自动继承推论 -/

/-- 将任意域 `K` 上的 3 粒子有理 Calogero-Moser 构型实例化为 `FayEllipticKernel K`。 -/
def rationalCMKernel {K : Type*} [Field K]
    (γ : K) (p q : Fin 3 → K) (z : K)
    (hq : Function.Injective q) (hz : z ≠ 0) :
    FayEllipticKernel K where
  γ := γ
  p := p
  Φ := Φ_rat q z
  Φ' := Φ'_rat q
  wp := wp_rat q
  wp' := wp'_rat q
  wp_z := (z ^ 2)⁻¹
  wp'_z := -2 * (z ^ 3)⁻¹
  g2 := 0
  g3 := 0
  c_q := 0
  wp_symm := wp_rat_symm q
  fay_trisecant := fay_trisecant_rat q z hq hz
  fay_pair_prod := fay_pair_prod_rat q z hq hz
  fay_pair_wronskian := fay_pair_wronskian_rat q z hq hz
  fay_triple_sum := fay_triple_sum_rat q z hq hz
  weierstrass_z := by field_simp [hz]; ring

/-- 推论：有理 CM 核直接继承 3×3 Lax 方程与 ±108γ⁶z⁻⁶ 三次判别式高阶项抵消。 -/
theorem rationalCM_lax_and_discriminant {K : Type*} [Field K]
    (γ : K) (p q : Fin 3 → K) (z : K)
    (hq : Function.Injective q) (hz : z ≠ 0)
    (hcm : p 0 + p 1 + p 2 = 0) :
    let S := rationalCMKernel γ p q z hq hz
    S.L_dot = S.L * S.M - S.M * S.L ∧
    -4 * S.c2 ^ 3 - 27 * S.c3 ^ 2 =
      -108 * S.a0 * γ ^ 4 * (z ^ 2)⁻¹ ^ 2 +
      36 * S.a0 ^ 2 * γ ^ 2 * (z ^ 2)⁻¹ -
      54 * S.b0 * γ ^ 3 * (-2 * (z ^ 3)⁻¹) +
      (-4 * S.a0 ^ 3 - 27 * S.b0 ^ 2) := by
  intro S
  refine ⟨S.lax_equation, ?_⟩
  rw [S.cubic_discriminant_cancellation hcm]
  simp only [S, rationalCMKernel]
  ring

end STG

#print axioms STG.rationalCMKernel
#print axioms STG.rationalCM_lax_and_discriminant
