import STG.Extensions.SpectralInterface
import Mathlib.Tactic

namespace STG.Extensions

open Matrix

private lemma diagonal_mul_diagonal {n : ℕ} {K : Type*} [CommRing K]
    (d₁ d₂ : Fin n → K) :
    diagonal d₁ * diagonal d₂ = diagonal (fun i => d₁ i * d₂ i) := by
  ext i j
  rw [Matrix.mul_apply]
  have hterm : ∀ k : Fin n, diagonal d₁ i k * diagonal d₂ k j =
      if k = i then (if i = j then d₁ i * d₂ i else 0) else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij; simp [diagonal_apply]
      · simp [diagonal_apply, hij]
    · simp [diagonal_apply, hki, Ne.symm hki]
  simp [hterm]

private lemma diagonal_pow {n : ℕ} {K : Type*} [CommRing K]
    (d : Fin n → K) (k : ℕ) :
    diagonal d ^ k = diagonal (fun i => (d i) ^ k) := by
  induction k with
  | zero =>
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply, diagonal_apply]
  | succ k ih =>
    rw [pow_succ, ih, diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [hij, diagonal_apply, pow_succ]

/-- Scalar multiplication preserves bilateral diagonalization in the same basis. -/
theorem BilateralDiagonalizable.smul {n : ℕ} {K : Type*} [CommRing K]
    {A P P_inv : Matrix (Fin n) (Fin n) K} {ev : Fin n → K}
    (h : BilateralDiagonalizable A P P_inv ev) (c : K) :
    BilateralDiagonalizable (c • A) P P_inv (fun i => c * ev i) where
  left_inv := h.left_inv
  right_inv := h.right_inv
  diag_eq := by
    have hsmul : c • diagonal ev = diagonal (fun i => c * ev i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, diagonal_apply]
    calc
      P_inv * (c • A) * P = c • (P_inv * A * P) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = c • diagonal ev := by rw [h.diag_eq]
      _ = diagonal (fun i => c * ev i) := hsmul

/-- Operator addition preserves bilateral diagonalization with summed eigenvalues. -/
theorem BilateralDiagonalizable.add {n : ℕ} {K : Type*} [CommRing K]
    {A B P P_inv : Matrix (Fin n) (Fin n) K} {evA evB : Fin n → K}
    (hA : BilateralDiagonalizable A P P_inv evA)
    (hB : BilateralDiagonalizable B P P_inv evB) :
    BilateralDiagonalizable (A + B) P P_inv (fun i => evA i + evB i) where
  left_inv := hA.left_inv
  right_inv := hA.right_inv
  diag_eq := by
    have hadd : diagonal evA + diagonal evB = diagonal (fun i => evA i + evB i) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, diagonal_apply]
    calc
      P_inv * (A + B) * P = P_inv * A * P + P_inv * B * P := by
        simp only [Matrix.mul_add, Matrix.add_mul]
      _ = diagonal evA + diagonal evB := by rw [hA.diag_eq, hB.diag_eq]
      _ = diagonal (fun i => evA i + evB i) := hadd

/-- Operator multiplication preserves bilateral diagonalization with pointwise product eigenvalues. -/
theorem BilateralDiagonalizable.mul {n : ℕ} {K : Type*} [CommRing K]
    {A B P P_inv : Matrix (Fin n) (Fin n) K} {evA evB : Fin n → K}
    (hA : BilateralDiagonalizable A P P_inv evA)
    (hB : BilateralDiagonalizable B P P_inv evB) :
    BilateralDiagonalizable (A * B) P P_inv (fun i => evA i * evB i) where
  left_inv := hA.left_inv
  right_inv := hA.right_inv
  diag_eq := by
    calc
      P_inv * (A * B) * P
          = P_inv * (A * 1 * B) * P := by simp only [Matrix.mul_one]
      _ = P_inv * (A * (P * P_inv) * B) * P := by rw [hA.right_inv]
      _ = (P_inv * A * P) * (P_inv * B * P) := by simp only [Matrix.mul_assoc]
      _ = diagonal evA * diagonal evB := by rw [hA.diag_eq, hB.diag_eq]
      _ = diagonal (fun i => evA i * evB i) := diagonal_mul_diagonal evA evB

/-- Any natural power $A^k$ inherits bilateral diagonalization with eigenvalues $\lambda_i^k$. -/
theorem BilateralDiagonalizable.pow_cert {n : ℕ} {K : Type*} [CommRing K]
    {A P P_inv : Matrix (Fin n) (Fin n) K} {ev : Fin n → K}
    (h : BilateralDiagonalizable A P P_inv ev) (k : ℕ) :
    BilateralDiagonalizable (A ^ k) P P_inv (fun i => (ev i) ^ k) where
  left_inv := h.left_inv
  right_inv := h.right_inv
  diag_eq := by
    rw [h.pow_diag k, diagonal_pow]

/-- Certificate bridging a $C_n$ cyclic generator $S$ ($S^n = I$) to its bilateral eigenbasis. -/
structure CyclicShiftDiagonalizable {n : ℕ} {K : Type*} [CommRing K]
    (S P P_inv : Matrix (Fin n) (Fin n) K) (ω : Fin n → K) : Prop where
  base : BilateralDiagonalizable S P P_inv ω
  cyclic_period : S ^ n = 1

/-- Every character eigenvalue $\omega_j$ of a $C_n$ cyclic generator satisfies $\omega_j^n = 1$. -/
theorem CyclicShiftDiagonalizable.character_root_of_unity {n : ℕ} {K : Type*} [CommRing K]
    {S P P_inv : Matrix (Fin n) (Fin n) K} {ω : Fin n → K}
    (h : CyclicShiftDiagonalizable S P P_inv ω) (j : Fin n) :
    (ω j) ^ n = 1 := by
  have hdiag : diagonal (fun i => (ω i) ^ n) = (1 : Matrix (Fin n) (Fin n) K) := by
    calc
      diagonal (fun i => (ω i) ^ n) = diagonal ω ^ n := (diagonal_pow ω n).symm
      _ = P_inv * S ^ n * P := (h.base.pow_diag n).symm
      _ = P_inv * 1 * P := by rw [h.cyclic_period]
      _ = 1 := by simp [h.base.left_inv]
  have hentry := congrFun (congrFun hdiag j) j
  simpa [diagonal_apply, Matrix.one_apply] using hentry

/-- Any circulant operator polynomial $\sum_{k \in s} c_k S^k$ is bilaterally diagonalized
with spectral transfer function $\lambda_j = \sum_{k \in s} c_k \omega_j^k$. -/
theorem CyclicShiftDiagonalizable.circulant_poly_diagonalizable {n : ℕ} {K : Type*} [CommRing K]
    {S P P_inv : Matrix (Fin n) (Fin n) K} {ω : Fin n → K}
    (h : CyclicShiftDiagonalizable S P P_inv ω) (s : Finset ℕ) (c : ℕ → K) :
    BilateralDiagonalizable (∑ k ∈ s, c k • S ^ k) P P_inv
      (fun j => ∑ k ∈ s, c k * (ω j) ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨h.base.left_inv, h.base.right_inv, ?_⟩
    simp
  | @insert a s ha ih =>
    have hsum : (fun j => c a * (ω j) ^ a + ∑ k ∈ s, c k * (ω j) ^ k) =
        (fun j => ∑ k ∈ insert a s, c k * (ω j) ^ k) := by
      ext j
      rw [Finset.sum_insert ha]
    rw [Finset.sum_insert ha, ← hsum]
    exact ((h.base.pow_cert a).smul (c a)).add ih

/-- Any two circulant polynomial operators generated by the same $C_n$ shift commute. -/
theorem CyclicShiftDiagonalizable.circulant_poly_comm {n : ℕ} {K : Type*} [CommRing K]
    {S P P_inv : Matrix (Fin n) (Fin n) K} {ω : Fin n → K}
    (h : CyclicShiftDiagonalizable S P P_inv ω)
    (s₁ s₂ : Finset ℕ) (c₁ c₂ : ℕ → K) :
    (∑ k ∈ s₁, c₁ k • S ^ k) * (∑ k ∈ s₂, c₂ k • S ^ k) =
    (∑ k ∈ s₂, c₂ k • S ^ k) * (∑ k ∈ s₁, c₁ k • S ^ k) :=
  (h.circulant_poly_diagonalizable s₁ c₁).comm_of_same_basis
    (h.circulant_poly_diagonalizable s₂ c₂)

end STG.Extensions
