import STG.JordanTripleKKT
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

namespace STG
open Matrix

/-!
# STG Block-Matrix 3-Graded Lie Realization of KKT Jordan Triple (Tier A — Module 23)

承接 `STG.JordanTripleKKT`，在任意交换环 `K` 上的 `2n × 2n` 分块矩阵空间
`Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K` 中构造 `ThreeGradedLieData` 的非空存在性见证：
1. 分块反转对合 `S = [[0, 1], [1, 0]]` 满足 `S * S = 1`；
2. 构造完整实例 `blockMatrixKKT n K : ThreeGradedLieData (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)`；
3. 精确还原经典矩阵约当三元积：`{upRight X, upRight Y, upRight Z} = upRight (X*Y*Z + Z*Y*X)`；
4. 自动继承任意交换环上 `n × n` 矩阵的约当三元基本恒等式（KKT 导子律）。
-/

/-- 分块反转对合矩阵：`S = [[0, 1], [1, 0]]`。 -/
def blockSwap (n : ℕ) (K : Type*) [CommRing K] :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 1 1 0

/-- 分块反转对合平方律：`S * S = 1`。 -/
theorem blockSwap_sq (n : ℕ) (K : Type*) [CommRing K] :
    blockSwap n K * blockSwap n K = 1 := by
  unfold blockSwap
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- 上右分块嵌入：`upRight X = [[0, X], [0, 0]]`。 -/
def upRight {n : ℕ} {K : Type*} [CommRing K] (X : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  Matrix.fromBlocks 0 X 0 0

lemma upRight_injective {n : ℕ} {K : Type*} [CommRing K]
    {X Y : Matrix (Fin n) (Fin n) K} (h : upRight X = upRight Y) : X = Y := by
  ext i j
  have hij := congrFun (congrFun h (Sum.inl i)) (Sum.inr j)
  simpa [upRight, Matrix.fromBlocks] using hij

lemma upRight_add {n : ℕ} {K : Type*} [CommRing K]
    (X Y : Matrix (Fin n) (Fin n) K) :
    upRight X + upRight Y = upRight (X + Y) := by
  ext i j
  cases i <;> cases j <;> simp [upRight, Matrix.fromBlocks]

lemma upRight_sub {n : ℕ} {K : Type*} [CommRing K]
    (X Y : Matrix (Fin n) (Fin n) K) :
    upRight X - upRight Y = upRight (X - Y) := by
  ext i j
  cases i <;> cases j <;> simp [upRight, Matrix.fromBlocks]

lemma upRight_mul_upRight {n : ℕ} {K : Type*} [CommRing K]
    (X Y : Matrix (Fin n) (Fin n) K) :
    upRight X * upRight Y = 0 := by
  unfold upRight
  rw [Matrix.fromBlocks_multiply]
  simp

lemma theta_upRight {n : ℕ} {K : Type*} [CommRing K]
    (X : Matrix (Fin n) (Fin n) K) :
    blockSwap n K * upRight X * blockSwap n K = Matrix.fromBlocks 0 0 X 0 := by
  unfold blockSwap upRight
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

lemma blockMatrix_jTriple_raw (n : ℕ) (K : Type*) [CommRing K]
    (X Y Z : Matrix (Fin n) (Fin n) K) :
    ((upRight X * (blockSwap n K * upRight Y * blockSwap n K) -
      (blockSwap n K * upRight Y * blockSwap n K) * upRight X) * upRight Z -
     upRight Z * (upRight X * (blockSwap n K * upRight Y * blockSwap n K) -
      (blockSwap n K * upRight Y * blockSwap n K) * upRight X)) =
      upRight (X * Y * Z + Z * Y * X) := by
  rw [theta_upRight]
  unfold upRight
  simp only [sub_mul, mul_sub, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add]
  ext i j
  cases i <;> cases j
  · simp [Matrix.fromBlocks]
  · simp only [Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.add_apply,
      Matrix.zero_apply, Matrix.mul_assoc]
    abel
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]

/-- 分块矩阵三分次李代数实例：为 `ThreeGradedLieData` 提供非空存在性见证。 -/
def blockMatrixKKT (n : ℕ) (K : Type*) [CommRing K] :
    ThreeGradedLieData (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) where
  br A B := A * B - B * A
  θ A := blockSwap n K * A * blockSwap n K
  isG1 M := ∃ X : Matrix (Fin n) (Fin n) K, M = upRight X
  br_add_left A B C := by
    rw [add_mul, mul_add]
    abel
  br_add_right A B C := by
    rw [mul_add, add_mul]
    abel
  br_self A := sub_self _
  jacobi A B C := by
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    abel
  theta_add A B := by
    rw [mul_add, add_mul]
  theta_br A B := by
    have hS : blockSwap n K * blockSwap n K = 1 := blockSwap_sq n K
    simp only [mul_sub, sub_mul, Matrix.mul_assoc]
    have h1 : blockSwap n K * (A * (blockSwap n K * (blockSwap n K * (B * blockSwap n K)))) =
        blockSwap n K * (A * (B * blockSwap n K)) := by
      rw [← Matrix.mul_assoc (blockSwap n K) (blockSwap n K), hS, Matrix.one_mul]
    have h2 : blockSwap n K * (B * (blockSwap n K * (blockSwap n K * (A * blockSwap n K)))) =
        blockSwap n K * (B * (A * blockSwap n K)) := by
      rw [← Matrix.mul_assoc (blockSwap n K) (blockSwap n K), hS, Matrix.one_mul]
    rw [h1, h2]
  theta_invol A := by
    have hS : blockSwap n K * blockSwap n K = 1 := blockSwap_sq n K
    calc blockSwap n K * (blockSwap n K * A * blockSwap n K) * blockSwap n K
        = (blockSwap n K * blockSwap n K) * A * (blockSwap n K * blockSwap n K) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * A * 1 := by rw [hS]
      _ = A := by rw [Matrix.one_mul, Matrix.mul_one]
  g1_comm := by
    rintro _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩
    rw [upRight_mul_upRight, upRight_mul_upRight, sub_self]
  g1_closed := by
    rintro _ _ _ ⟨X, rfl⟩ ⟨Y, rfl⟩ ⟨Z, rfl⟩
    exact ⟨X * Y * Z + Z * Y * X, blockMatrix_jTriple_raw n K X Y Z⟩

/-- 精确还原经典矩阵约当三元积：`{upRight X, upRight Y, upRight Z} = upRight (X*Y*Z + Z*Y*X)`。 -/
theorem blockMatrixKKT_jTriple_eq (n : ℕ) (K : Type*) [CommRing K]
    (X Y Z : Matrix (Fin n) (Fin n) K) :
    (blockMatrixKKT n K).jTriple (upRight X) (upRight Y) (upRight Z) =
      upRight (X * Y * Z + Z * Y * X) :=
  blockMatrix_jTriple_raw n K X Y Z

/-- 自动继承任意交换环上 `n × n` 矩阵的约当三元基本恒等式（KKT 导子律）。 -/
theorem matrix_jordan_triple_fundamental (n : ℕ) (K : Type*) [CommRing K]
    (X Y U V W : Matrix (Fin n) (Fin n) K) :
    let J (A B C : Matrix (Fin n) (Fin n) K) := A * B * C + C * B * A
    J X Y (J U V W) = J (J X Y U) V W - J U (J Y X V) W + J U V (J X Y W) := by
  dsimp only
  have h := (blockMatrixKKT n K).jTriple_fundamental_identity
    (upRight X) (upRight Y) (upRight U) (upRight V) (upRight W)
  simp only [blockMatrixKKT_jTriple_eq] at h
  rw [upRight_sub, upRight_add] at h
  exact upRight_injective h

end STG

#print axioms STG.blockSwap_sq
#print axioms STG.blockMatrixKKT_jTriple_eq
#print axioms STG.matrix_jordan_triple_fundamental
