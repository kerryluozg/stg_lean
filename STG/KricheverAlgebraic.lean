import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

namespace STG

/-!
# STG Krichever Algebraic Core (Tier A — Module 3)

在抽象 `FayEllipticKernel` 接口下完成三项零 `sorry` 机械证明：
1. 3×3 椭圆 Calogero-Moser Lax 方程 `L_dot = L * M - M * L`；
2. 三个谱守恒量 `tr(L), tr(L^2), tr(L^3)` 的导数约化为零；
3. 质心系谱曲线三次判别式 `-4 c2^3 - 27 c3^2` 中 `±108 γ^6 ℘(z)^3` 项的精确抵消。
-/

structure FayEllipticKernel (K : Type*) [CommRing K] where
  γ : K
  p : Fin 3 → K
  Φ : Fin 3 → Fin 3 → K
  Φ' : Fin 3 → Fin 3 → K
  wp : Fin 3 → Fin 3 → K
  wp' : Fin 3 → Fin 3 → K
  wp_z : K
  wp'_z : K
  g2 : K
  g3 : K
  c_q : K
  wp_symm : ∀ i j : Fin 3, wp i j = wp j i
  fay_trisecant : ∀ i j k : Fin 3, i ≠ j → j ≠ k → k ≠ i →
    Φ i k * Φ' k j - Φ' i k * Φ k j = Φ i j * (wp i k - wp k j)
  fay_pair_prod : ∀ i j : Fin 3, i ≠ j →
    Φ i j * Φ j i = wp_z - wp i j
  fay_pair_wronskian : ∀ i j : Fin 3, i ≠ j →
    Φ i j * Φ' j i - Φ' i j * Φ j i = wp' i j
  fay_triple_sum :
    Φ 0 1 * Φ 1 2 * Φ 2 0 + Φ 0 2 * Φ 2 1 * Φ 1 0 = -wp'_z + c_q
  weierstrass_z :
    wp'_z ^ 2 = 4 * wp_z ^ 3 - g2 * wp_z - g3

namespace FayEllipticKernel

variable {K : Type*} [CommRing K] (S : FayEllipticKernel K)

/-! ### Part 1: 3×3 椭圆 Calogero-Moser Lax 对与 Lax 方程 -/

def L : Matrix (Fin 3) (Fin 3) K :=
  fun i j => if i = j then S.p i else S.γ * S.Φ i j

def M : Matrix (Fin 3) (Fin 3) K :=
  fun i j =>
    if i = j then S.γ * (∑ k : Fin 3, if k = i then 0 else S.wp i k)
    else S.γ * S.Φ' i j

def L_dot : Matrix (Fin 3) (Fin 3) K :=
  fun i j =>
    if i = j then S.γ ^ 2 * (∑ k : Fin 3, if k = i then 0 else S.wp' i k)
    else S.γ * (S.p i - S.p j) * S.Φ' i j

theorem lax_equation : S.L_dot = S.L * S.M - S.M * S.L := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [L_dot, L, M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three]
  · have h01 := S.fay_pair_wronskian 0 1 (by decide)
    have h02 := S.fay_pair_wronskian 0 2 (by decide)
    rw [← h01, ← h02]; ring
  · have ht := S.fay_trisecant 0 1 2 (by decide) (by decide) (by decide)
    rw [S.wp_symm 1 0, S.wp_symm 1 2]
    linear_combination -S.γ ^ 2 * ht
  · have ht := S.fay_trisecant 0 2 1 (by decide) (by decide) (by decide)
    rw [S.wp_symm 2 0, S.wp_symm 2 1]
    linear_combination -S.γ ^ 2 * ht
  · have ht := S.fay_trisecant 1 0 2 (by decide) (by decide) (by decide)
    rw [S.wp_symm 0 1, S.wp_symm 0 2]
    linear_combination -S.γ ^ 2 * ht
  · have h10 := S.fay_pair_wronskian 1 0 (by decide)
    have h12 := S.fay_pair_wronskian 1 2 (by decide)
    rw [← h10, ← h12]; ring
  · have ht := S.fay_trisecant 1 2 0 (by decide) (by decide) (by decide)
    rw [S.wp_symm 2 0, S.wp_symm 2 1]
    linear_combination -S.γ ^ 2 * ht
  · have ht := S.fay_trisecant 2 0 1 (by decide) (by decide) (by decide)
    rw [S.wp_symm 0 1, S.wp_symm 0 2]
    linear_combination -S.γ ^ 2 * ht
  · have ht := S.fay_trisecant 2 1 0 (by decide) (by decide) (by decide)
    rw [S.wp_symm 1 0, S.wp_symm 1 2]
    linear_combination -S.γ ^ 2 * ht
  · have h20 := S.fay_pair_wronskian 2 0 (by decide)
    have h21 := S.fay_pair_wronskian 2 1 (by decide)
    rw [← h20, ← h21]; ring

/-! ### Part 2: 三守恒量导数约化 -/

theorem isospectral_trace_deriv_zero {n : ℕ}
    (L M L_dot : Matrix (Fin n) (Fin n) K) (hLax : L_dot = L * M - M * L) :
    Matrix.trace L_dot = 0 ∧
    Matrix.trace (L_dot * L + L * L_dot) = 0 ∧
    Matrix.trace (L_dot * L * L + L * L_dot * L + L * L * L_dot) = 0 := by
  subst hLax
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm L M, sub_self]
  · have h2 : (L * M - M * L) * L + L * (L * M - M * L) = (L * L) * M - M * (L * L) := by
      noncomm_ring
    rw [h2, Matrix.trace_sub, Matrix.trace_mul_comm (L * L) M, sub_self]
  · have h3 : (L * M - M * L) * L * L + L * (L * M - M * L) * L + L * L * (L * M - M * L) =
        (L * L * L) * M - M * (L * L * L) := by
      noncomm_ring
    rw [h3, Matrix.trace_sub, Matrix.trace_mul_comm (L * L * L) M, sub_self]

theorem conserved_quantities_deriv_zero :
    Matrix.trace S.L_dot = 0 ∧
    Matrix.trace (S.L_dot * S.L + S.L * S.L_dot) = 0 ∧
    Matrix.trace (S.L_dot * S.L * S.L + S.L * S.L_dot * S.L + S.L * S.L * S.L_dot) = 0 :=
  isospectral_trace_deriv_zero S.L S.M S.L_dot S.lax_equation

/-! ### Part 3: 谱曲线系数与三次判别式 ±108 γ^6 ℘(z)^3 精确抵消 -/

def c1 : K := S.p 0 + S.p 1 + S.p 2

def c2 : K :=
  S.p 0 * S.p 1 + S.p 1 * S.p 2 + S.p 2 * S.p 0 -
    S.γ ^ 2 * (S.Φ 0 1 * S.Φ 1 0 + S.Φ 1 2 * S.Φ 2 1 + S.Φ 2 0 * S.Φ 0 2)

def c3 : K :=
  S.p 0 * S.p 1 * S.p 2 +
    S.γ ^ 3 * (S.Φ 0 1 * S.Φ 1 2 * S.Φ 2 0 + S.Φ 0 2 * S.Φ 2 1 * S.Φ 1 0) -
    S.γ ^ 2 * (S.p 0 * (S.Φ 1 2 * S.Φ 2 1) + S.p 1 * (S.Φ 2 0 * S.Φ 0 2) + S.p 2 * (S.Φ 0 1 * S.Φ 1 0))

def a0 : K :=
  S.p 0 * S.p 1 + S.p 1 * S.p 2 + S.p 2 * S.p 0 +
    S.γ ^ 2 * (S.wp 0 1 + S.wp 1 2 + S.wp 2 0)

def b0 : K :=
  -(S.p 0 * S.p 1 * S.p 2 + S.γ ^ 3 * S.c_q +
    S.γ ^ 2 * (S.p 0 * S.wp 1 2 + S.p 1 * S.wp 2 0 + S.p 2 * S.wp 0 1))

theorem c2_eq : S.c2 = -3 * S.γ ^ 2 * S.wp_z + S.a0 := by
  unfold c2 a0
  rw [S.fay_pair_prod 0 1 (by decide), S.fay_pair_prod 1 2 (by decide), S.fay_pair_prod 2 0 (by decide)]
  ring

theorem c3_eq (hcm : S.c1 = 0) : S.c3 = -(S.γ ^ 3 * S.wp'_z + S.b0) := by
  unfold c3 b0
  rw [S.fay_pair_prod 1 2 (by decide), S.fay_pair_prod 2 0 (by decide), S.fay_pair_prod 0 1 (by decide),
    S.fay_triple_sum]
  unfold c1 at hcm
  linear_combination -S.γ ^ 2 * S.wp_z * hcm

theorem cubic_discriminant_cancellation (hcm : S.c1 = 0) :
    -4 * S.c2 ^ 3 - 27 * S.c3 ^ 2 =
      -108 * S.a0 * S.γ ^ 4 * S.wp_z ^ 2 +
      (36 * S.a0 ^ 2 * S.γ ^ 2 + 27 * S.g2 * S.γ ^ 6) * S.wp_z -
      54 * S.b0 * S.γ ^ 3 * S.wp'_z +
      (27 * S.g3 * S.γ ^ 6 - 4 * S.a0 ^ 3 - 27 * S.b0 ^ 2) := by
  rw [S.c2_eq, S.c3_eq hcm]
  linear_combination -27 * S.γ ^ 6 * S.weierstrass_z

end FayEllipticKernel
end STG

#print axioms STG.FayEllipticKernel.lax_equation
#print axioms STG.FayEllipticKernel.isospectral_trace_deriv_zero
#print axioms STG.FayEllipticKernel.conserved_quantities_deriv_zero
#print axioms STG.FayEllipticKernel.c2_eq
#print axioms STG.FayEllipticKernel.c3_eq
#print axioms STG.FayEllipticKernel.cubic_discriminant_cancellation
