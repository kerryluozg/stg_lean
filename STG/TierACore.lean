import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace STG
open Matrix

/-! ### Part 1: 全奇数维中心反馈投影代数闭环 -/

theorem feedback_projection_algebra {m : ℕ}
    (J : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (hJ2 : J * J = -1) (hJT : Jᵀ = -J) (hu : dotProduct u u = 2) :
    let F  : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec u u
    let Fp : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (F - J * F * J)
    let Fm : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (F + J * F * J)
    Fp * Fp = Fp ∧ Fm * Fm = Fp ∧ Fp * Fm = Fm ∧ Fp * J = J * Fp ∧ Fm * J = -(J * Fm) := by
  intro F Fp Fm
  have hFF : F * F = (2 : ℝ) • F := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, F, Matrix.vecMulVec_apply]
    have hsum : ∑ k : Fin m, u i * u k * (u k * u j) = (∑ k : Fin m, u k * u k) * (u i * u j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    rw [hsum]; have hu' : ∑ k : Fin m, u k * u k = 2 := hu; rw [hu']
  have hJ_skew : ∀ k l : Fin m, J l k = -J k l := fun k l => by
    simpa [Matrix.transpose_apply] using congr_arg (fun M : Matrix (Fin m) (Fin m) ℝ => M k l) hJT
  have h_quad : ∑ k : Fin m, ∑ l : Fin m, u k * J k l * u l = 0 := by
    have hneg : ∑ k : Fin m, ∑ l : Fin m, u k * J k l * u l =
        -(∑ k : Fin m, ∑ l : Fin m, u k * J k l * u l) := by
      calc ∑ k : Fin m, ∑ l : Fin m, u k * J k l * u l
          = ∑ l : Fin m, ∑ k : Fin m, u k * J k l * u l := Finset.sum_comm
        _ = ∑ l : Fin m, ∑ k : Fin m, -(u l * J l k * u k) := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
              rw [hJ_skew k l]; ring
        _ = -(∑ l : Fin m, ∑ k : Fin m, u l * J l k * u k) := by simp only [Finset.sum_neg_distrib]
    linarith
  have hFJF : F * J * F = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.zero_apply, F, Matrix.vecMulVec_apply]
    have h1 : ∑ l : Fin m, (∑ k : Fin m, u i * u k * J k l) * (u l * u j) =
        (u i * u j) * ∑ k : Fin m, ∑ l : Fin m, u k * J k l * u l := by
      rw [Finset.mul_sum]
      trans ∑ l : Fin m, ∑ k : Fin m, (u i * u j) * (u k * J k l * u l)
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.mul_sum]
    rw [h1, h_quad, mul_zero]
  let B : Matrix (Fin m) (Fin m) ℝ := J * F * J
  have hAB : F * B = 0 := by dsimp only [B]; rw [← mul_assoc, ← mul_assoc, hFJF, zero_mul]
  have hBA : B * F = 0 := by dsimp only [B]; rw [mul_assoc, mul_assoc, ← mul_assoc F J F, hFJF, mul_zero]
  have hBB : B * B = -((2 : ℝ) • B) := by
    dsimp only [B]
    calc J * F * J * (J * F * J) = J * F * (J * J) * F * J := by simp only [mul_assoc]
      _ = J * F * (-1) * F * J := by rw [hJ2]
      _ = -(J * (F * F) * J) := by simp only [mul_neg, neg_mul, mul_one, mul_assoc]
      _ = -(J * ((2 : ℝ) • F) * J) := by rw [hFF]
      _ = -((2 : ℝ) • (J * F * J)) := by simp only [mul_smul_comm, smul_mul_assoc]
  have hBJ : B * J = -(J * F) := by dsimp only [B]; rw [mul_assoc, hJ2, mul_neg, mul_one]
  have hJB : J * B = -(F * J) := by dsimp only [B]; rw [← mul_assoc, ← mul_assoc, hJ2, neg_mul, one_mul, neg_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Fp]; change ((1 / 2 : ℝ) • (F - B)) * ((1 / 2 : ℝ) • (F - B)) = (1 / 2 : ℝ) • (F - B)
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hFF, hAB, hBA, hBB]; module
  · dsimp only [Fm, Fp]; change ((1 / 2 : ℝ) • (F + B)) * ((1 / 2 : ℝ) • (F + B)) = (1 / 2 : ℝ) • (F - B)
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hFF, hAB, hBA, hBB]; module
  · dsimp only [Fp, Fm]; change ((1 / 2 : ℝ) • (F - B)) * ((1 / 2 : ℝ) • (F + B)) = (1 / 2 : ℝ) • (F + B)
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hFF, hAB, hBA, hBB]; module
  · dsimp only [Fp]; change ((1 / 2 : ℝ) • (F - B)) * J = J * ((1 / 2 : ℝ) • (F - B))
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hBJ, hJB]; module
  · dsimp only [Fm]; change ((1 / 2 : ℝ) • (F + B)) * J = -(J * ((1 / 2 : ℝ) • (F + B)))
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hBJ, hJB]; module

theorem feedback_Fm_mul_Fp {m : ℕ}
    (J : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (hJ2 : J * J = -1) (hJT : Jᵀ = -J) (hu : dotProduct u u = 2) :
    let F  : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec u u
    let Fp : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (F - J * F * J)
    let Fm : Matrix (Fin m) (Fin m) ℝ := (1 / 2 : ℝ) • (F + J * F * J)
    Fm * Fp = Fm := by
  intro F Fp Fm
  obtain ⟨_, hFm2, hFpFm, _, _⟩ := feedback_projection_algebra J u hJ2 hJT hu
  calc Fm * Fp = Fm * (Fm * Fm) := by rw [hFm2]
    _ = (Fm * Fm) * Fm := (mul_assoc _ _ _).symm
    _ = Fp * Fm := by rw [hFm2]
    _ = Fm := hFpFm

/-! ### Part 2: STG-EL-01B M₂(K) 矩阵 Weierstrass 方程等谱刚性定理 -/

private lemma trace_fin2 {K : Type*} [AddCommMonoid K] (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix.trace A = A 0 0 + A 1 1 := by
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

private lemma trace_zero_sq_scalar {K : Type*} [CommRing K]
    (A : Matrix (Fin 2) (Fin 2) K) (hA : Matrix.trace A = 0) :
    ∃ d : K, A * A = d • (1 : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨A 0 0 * A 0 0 + A 0 1 * A 1 0, ?_⟩
  have h11 : A 1 1 = -A 0 0 := by rw [trace_fin2] at hA; linear_combination hA
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h11] <;> ring

private lemma trace_zero_anticomm_scalar {K : Type*} [CommRing K]
    (A B : Matrix (Fin 2) (Fin 2) K) (hA : Matrix.trace A = 0) (hB : Matrix.trace B = 0) :
    ∃ s : K, A * B + B * A = s • (1 : Matrix (Fin 2) (Fin 2) K) := by
  refine ⟨2 * A 0 0 * B 0 0 + A 0 1 * B 1 0 + A 1 0 * B 0 1, ?_⟩
  have hA11 : A 1 1 = -A 0 0 := by rw [trace_fin2] at hA; linear_combination hA
  have hB11 : B 1 1 = -B 0 0 := by rw [trace_fin2] at hB; linear_combination hB
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA11, hB11] <;> ring

theorem weierstrass_m2_isospectral_rigidity {K : Type*} [Field K] [CharZero K]
    (Y Y' : Matrix (Fin 2) (Fin 2) K) (g2 g3 : K)
    (hEq : Y' * Y' = (4 : K) • (Y * Y * Y) - g2 • Y - g3 • (1 : Matrix (Fin 2) (Fin 2) K))
    (hNonComm : Y * Y' ≠ Y' * Y) :
    let c : K := (1 / 2 : K) * Matrix.trace Y
    Matrix.trace Y' = 0 ∧
    (Y - c • 1) * (Y - c • 1) = (g2 / 4 - 3 * c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) K) ∧
    Y' * Y' = (-32 * c ^ 3 + 2 * g2 * c - g3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro c
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hCommSq : Y * (Y' * Y') = (Y' * Y') * Y := by
    rw [hEq]; simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, mul_assoc]
  let C : Matrix (Fin 2) (Fin 2) K := Y * Y' - Y' * Y
  have hC_ne : C ≠ 0 := sub_ne_zero.mpr hNonComm
  have htrC : Matrix.trace C = 0 := by
    simp only [C, trace_fin2, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hAnti : C * Y' + Y' * C = 0 := by
    dsimp only [C]
    calc (Y * Y' - Y' * Y) * Y' + Y' * (Y * Y' - Y' * Y) = Y * (Y' * Y') - (Y' * Y') * Y := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr hCommSq
  let μ : K := (1 / 2 : K) * Matrix.trace Y'
  let W : Matrix (Fin 2) (Fin 2) K := Y' - μ • (1 : Matrix (Fin 2) (Fin 2) K)
  have htrW : Matrix.trace W = 0 := by
    simp only [W, μ, trace_fin2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]; ring
  have hY'_decomp : Y' = μ • (1 : Matrix (Fin 2) (Fin 2) K) + W := by dsimp only [W]; abel
  obtain ⟨s, hs⟩ := trace_zero_anticomm_scalar C W htrC htrW
  have hAnti2 : (2 * μ) • C + s • (1 : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have h1 : C * Y' + Y' * C = (2 * μ) • C + (C * W + W * C) := by
      rw [hY'_decomp]; simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]; module
    rw [← hs, ← h1]; exact hAnti
  have hs0 : s = 0 := by
    have htr := congr_arg Matrix.trace hAnti2
    simp only [trace_fin2, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.one_apply_eq, smul_eq_mul] at htr
    rw [trace_fin2] at htrC
    linear_combination (1 / 2 : K) * htr - μ * htrC
  have hμ0 : μ = 0 := by
    rw [hs0, zero_smul, add_zero] at hAnti2
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hAnti2).resolve_right hC_ne)).resolve_left h2
  have htrY' : Matrix.trace Y' = 0 := by dsimp only [μ] at hμ0; linear_combination (2 : K) * hμ0
  let X : Matrix (Fin 2) (Fin 2) K := Y - c • (1 : Matrix (Fin 2) (Fin 2) K)
  have htrX : Matrix.trace X = 0 := by
    simp only [X, c, trace_fin2, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq]; ring
  have hY : Y = c • (1 : Matrix (Fin 2) (Fin 2) K) + X := by dsimp only [X]; abel
  have hX_ne : X ≠ 0 := by
    intro hX0; apply hNonComm
    have hYc : Y = c • (1 : Matrix (Fin 2) (Fin 2) K) := sub_eq_zero.mp hX0
    rw [hYc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  obtain ⟨d, hX2⟩ := trace_zero_sq_scalar X htrX
  obtain ⟨δ, hY'2⟩ := trace_zero_sq_scalar Y' htrY'
  have hY2 : Y * Y = (c ^ 2 + d) • (1 : Matrix (Fin 2) (Fin 2) K) + (2 * c) • X := by
    rw [hY]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hX2]; module
  have hY3 : Y * Y * Y = (c ^ 3 + 3 * c * d) • (1 : Matrix (Fin 2) (Fin 2) K) + (3 * c ^ 2 + d) • X := by
    rw [hY2, hY]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hX2]; module
  have hEq' : δ • (1 : Matrix (Fin 2) (Fin 2) K) =
      (4 * c ^ 3 + 12 * c * d - g2 * c - g3) • (1 : Matrix (Fin 2) (Fin 2) K) + (12 * c ^ 2 + 4 * d - g2) • X := by
    rw [← hY'2, hEq, hY3, hY]; module
  have hLin : (12 * c ^ 2 + 4 * d - g2) • X =
      (δ - (4 * c ^ 3 + 12 * c * d - g2 * c - g3)) • (1 : Matrix (Fin 2) (Fin 2) K) := by
    symm; rw [sub_smul, hEq']; module
  have hδ_eq : δ = 4 * c ^ 3 + 12 * c * d - g2 * c - g3 := by
    have htr := congr_arg Matrix.trace hLin
    simp only [trace_fin2, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at htr
    rw [trace_fin2] at htrX
    linear_combination -(1 / 2 : K) * htr + ((12 * c ^ 2 + 4 * d - g2) / 2) * htrX
  have hd_eq : d = g2 / 4 - 3 * c ^ 2 := by
    rw [hδ_eq, sub_self, zero_smul] at hLin
    have hcoeff := (smul_eq_zero.mp hLin).resolve_right hX_ne
    linear_combination (1 / 4 : K) * hcoeff
  have hδ_final : δ = -32 * c ^ 3 + 2 * g2 * c - g3 := by rw [hδ_eq, hd_eq]; ring
  refine ⟨htrY', ?_, ?_⟩
  · simpa only [X, hd_eq] using hX2
  · simpa only [hδ_final] using hY'2

end STG

#print axioms STG.feedback_projection_algebra
#print axioms STG.feedback_Fm_mul_Fp
#print axioms STG.weierstrass_m2_isospectral_rigidity
