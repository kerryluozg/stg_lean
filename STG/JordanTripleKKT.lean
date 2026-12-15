import Mathlib.Tactic

namespace STG

/-!
# STG Three-Graded Lie Algebra (KKT) & Jordan Triple System (Tier A — Module 21)

完全脱离具体矩阵乘法，仅从抽象三分次李代数（反对称性、雅可比恒等式、分次反转对合 `θ`
与 `g₁` 交换/闭合条件）出发，形式化 Kantor–Koecher–Tits (KKT) 约当三元积及其核心恒等式：
1. 约当三元积外指标对称性：`{x, y, z} = {z, y, x}`；
2. 约当三元基本恒等式（KKT 导子律）：
   `{x, y, {u, v, w}} = {{x, y, u}, v, w} - {u, {y, x, v}, w} + {u, v, {x, y, w}}`；
3. 纯雅可比换位子消零律：`3 • [D(x, e), D(x ∘ x, e)] = 0`；
4. 诱导约当乘法 `x ∘ y = {x, e, y}` 的经典约当恒等式：
   `(x ∘ y) ∘ (x ∘ x) = x ∘ (y ∘ (x ∘ x))`。
-/

/-- 抽象三分次李代数（KKT 接口）：配备双加性、反对称、满足雅可比恒等式的括号 `br`，
    分次反转对合自同构 `θ`，以及 `+1` 分次子空间谓词 `isG1`。 -/
structure ThreeGradedLieData (V : Type*) [AddCommGroup V] where
  br : V → V → V
  θ : V → V
  isG1 : V → Prop
  br_add_left : ∀ a b c, br (a + b) c = br a c + br b c
  br_add_right : ∀ a b c, br a (b + c) = br a b + br a c
  br_self : ∀ a, br a a = 0
  jacobi : ∀ a b c, br a (br b c) + br b (br c a) + br c (br a b) = 0
  theta_add : ∀ a b, θ (a + b) = θ a + θ b
  theta_br : ∀ a b, θ (br a b) = br (θ a) (θ b)
  theta_invol : ∀ a, θ (θ a) = a
  g1_comm : ∀ {x y}, isG1 x → isG1 y → br x y = 0
  g1_closed : ∀ {x y z}, isG1 x → isG1 y → isG1 z → isG1 (br (br x (θ y)) z)

namespace ThreeGradedLieData

variable {V : Type*} [AddCommGroup V] (L : ThreeGradedLieData V)

lemma br_zero_left (a : V) : L.br 0 a = 0 := by
  have h : L.br 0 a + L.br 0 a = L.br 0 a := by
    rw [← L.br_add_left, zero_add]
  simpa using add_right_cancel (h.trans (zero_add _).symm)

lemma br_zero_right (a : V) : L.br a 0 = 0 := by
  have h : L.br a 0 + L.br a 0 = L.br a 0 := by
    rw [← L.br_add_right, zero_add]
  simpa using add_right_cancel (h.trans (zero_add _).symm)

lemma br_neg_left (a b : V) : L.br (-a) b = -L.br a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← L.br_add_left, neg_add_cancel, L.br_zero_left]

lemma br_neg_right (a b : V) : L.br a (-b) = -L.br a b := by
  apply eq_neg_of_add_eq_zero_left
  rw [← L.br_add_right, neg_add_cancel, L.br_zero_right]

lemma br_antisymm (a b : V) : L.br a b = -L.br b a := by
  have h : L.br a b + L.br b a = 0 := by
    have h0 := L.br_self (a + b)
    rw [L.br_add_left, L.br_add_right, L.br_add_right, L.br_self, L.br_self,
      zero_add, add_zero] at h0
    exact h0
  exact eq_neg_of_add_eq_zero_left h

lemma br_deriv (a b c : V) : L.br a (L.br b c) = L.br (L.br a b) c + L.br b (L.br a c) := by
  have hj := L.jacobi a b c
  have h1 : L.br b (L.br c a) = -L.br b (L.br a c) := by
    rw [L.br_antisymm c a, L.br_neg_right]
  have h2 : L.br c (L.br a b) = -L.br (L.br a b) c := L.br_antisymm c (L.br a b)
  rw [h1, h2] at hj
  calc L.br a (L.br b c)
      = (L.br a (L.br b c) + -L.br b (L.br a c) + -L.br (L.br a b) c) +
          (L.br (L.br a b) c + L.br b (L.br a c)) := by abel
    _ = 0 + (L.br (L.br a b) c + L.br b (L.br a c)) := by rw [hj]
    _ = L.br (L.br a b) c + L.br b (L.br a c) := zero_add _

lemma theta_zero : L.θ 0 = 0 := by
  have h : L.θ 0 + L.θ 0 = L.θ 0 := by
    rw [← L.theta_add, zero_add]
  simpa using add_right_cancel (h.trans (zero_add _).symm)

lemma theta_neg (a : V) : L.θ (-a) = -L.θ a := by
  apply eq_neg_of_add_eq_zero_left
  rw [← L.theta_add, neg_add_cancel, L.theta_zero]

/-- KKT 约当三元积：`{x, y, z} = [[x, θ(y)], z]`。 -/
def jTriple (x y z : V) : V :=
  L.br (L.br x (L.θ y)) z

/-- 约当三元积外指标对称性：`{x, y, z} = {z, y, x}`（对 `x, z ∈ g₁`）。 -/
theorem jTriple_symm {x y z : V} (hx : L.isG1 x) (hz : L.isG1 z) :
    L.jTriple x y z = L.jTriple z y x := by
  unfold jTriple
  have hj := L.jacobi x (L.θ y) z
  rw [L.g1_comm hz hx, L.br_zero_right, add_zero] at hj
  have h1 : L.br x (L.br (L.θ y) z) = L.br (L.br z (L.θ y)) x := by
    rw [L.br_antisymm (L.θ y) z, L.br_neg_right, L.br_antisymm x (L.br z (L.θ y)), neg_neg]
  have h2 : L.br z (L.br x (L.θ y)) = -L.br (L.br x (L.θ y)) z :=
    L.br_antisymm z (L.br x (L.θ y))
  rw [h1, h2] at hj
  calc L.br (L.br x (L.θ y)) z
      = L.br (L.br z (L.θ y)) x -
          (L.br (L.br z (L.θ y)) x + -L.br (L.br x (L.θ y)) z) := by abel
    _ = L.br (L.br z (L.θ y)) x - 0 := by rw [hj]
    _ = L.br (L.br z (L.θ y)) x := sub_zero _

/-- 约当三元基本恒等式（KKT 导子律）：
    `{x, y, {u, v, w}} = {{x, y, u}, v, w} - {u, {y, x, v}, w} + {u, v, {x, y, w}}`。 -/
theorem jTriple_fundamental_identity (x y u v w : V) :
    L.jTriple x y (L.jTriple u v w) =
      L.jTriple (L.jTriple x y u) v w -
      L.jTriple u (L.jTriple y x v) w +
      L.jTriple u v (L.jTriple x y w) := by
  unfold jTriple
  set d := L.br x (L.θ y)
  have hd_tv : L.br d (L.θ v) = -L.θ (L.br (L.br y (L.θ x)) v) := by
    have hth : L.θ (L.br d (L.θ v)) = -L.br (L.br y (L.θ x)) v := by
      rw [L.theta_br, L.theta_invol]
      change L.br (L.θ (L.br x (L.θ y))) v = -L.br (L.br y (L.θ x)) v
      rw [L.theta_br, L.theta_invol, L.br_antisymm (L.θ x) y, L.br_neg_left]
    calc L.br d (L.θ v)
        = L.θ (L.θ (L.br d (L.θ v))) := (L.theta_invol _).symm
      _ = L.θ (-L.br (L.br y (L.θ x)) v) := by rw [hth]
      _ = -L.θ (L.br (L.br y (L.θ x)) v) := L.theta_neg _
  rw [L.br_deriv d (L.br u (L.θ v)) w, L.br_deriv d u (L.θ v), hd_tv,
    L.br_neg_right, L.br_add_left, L.br_neg_left]
  abel

/-- 纯雅可比换位子消零律：`3 • [D(x, e), D(x ∘ x, e)] = 0`（对 `x, e ∈ g₁`）。 -/
theorem three_smul_commutator_zero {x e : V} (hx : L.isG1 x) (he : L.isG1 e) :
    (3 : ℕ) • L.br (L.br x (L.θ e)) (L.br (L.jTriple x e x) (L.θ e)) = 0 := by
  set a := L.θ e
  set d := L.br x a
  have hxx : L.jTriple x e x = L.br d x := rfl
  have hg1_dx : L.isG1 (L.br d x) := L.g1_closed hx he hx
  have hcomm_x : L.br x (L.br d x) = 0 := L.g1_comm hx hg1_dx
  have hcomm_a : L.br a (L.br d a) = 0 := by
    have hth : L.θ (L.br d a) = -L.jTriple e x e := by
      unfold jTriple
      change L.θ (L.br (L.br x (L.θ e)) (L.θ e)) = -L.br (L.br e (L.θ x)) e
      rw [L.theta_br, L.theta_br, L.theta_invol, L.br_antisymm (L.θ x) e, L.br_neg_left]
    have hg1_exe : L.isG1 (L.jTriple e x e) := L.g1_closed he hx he
    have h0 : L.θ (L.br a (L.br d a)) = 0 := by
      rw [L.theta_br, L.theta_invol, hth, L.br_neg_right, L.g1_comm he hg1_exe, neg_zero]
    calc L.br a (L.br d a)
        = L.θ (L.θ (L.br a (L.br d a))) := (L.theta_invol _).symm
      _ = L.θ 0 := by rw [h0]
      _ = 0 := L.theta_zero
  -- Step 1: br (br d x) a = - br x (br d a)
  have hstep1 : L.br (L.br d x) a = -L.br x (L.br d a) := by
    have h0 : L.br d (L.br x a) = 0 := L.br_self d
    rw [L.br_deriv d x a] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hstep1' : L.br a (L.br d x) = L.br x (L.br d a) := by
    rw [L.br_antisymm a (L.br d x), hstep1, neg_neg]
  -- Step 2: br d (br d a) = - br a (br x (br d a))
  have hstep2 : L.br d (L.br d a) = -L.br a (L.br x (L.br d a)) := by
    have h0 : L.br x (L.br a (L.br d a)) = 0 := by rw [hcomm_a, L.br_zero_right]
    rw [L.br_deriv x a (L.br d a)] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- Step 3: br x (br x (br d a)) = br d (br d x)
  have hstep3 : L.br x (L.br x (L.br d a)) = L.br d (L.br d x) := by
    have h0 : L.br a (L.br x (L.br d x)) = 0 := by rw [hcomm_x, L.br_zero_right]
    rw [L.br_deriv a x (L.br d x), L.br_antisymm a x, L.br_neg_left, hstep1'] at h0
    calc L.br x (L.br x (L.br d a))
        = (-L.br d (L.br d x) + L.br x (L.br x (L.br d a))) + L.br d (L.br d x) := by abel
      _ = 0 + L.br d (L.br d x) := by rw [h0]
      _ = L.br d (L.br d x) := zero_add _
  -- Step 4: br a (br d (br d x)) = br (br d x) (br d a) + br d (br x (br d a))
  have hstep4 : L.br a (L.br d (L.br d x)) =
      L.br (L.br d x) (L.br d a) + L.br d (L.br x (L.br d a)) := by
    rw [L.br_deriv a d (L.br d x), L.br_antisymm a d, L.br_neg_left,
      L.br_antisymm (L.br d a) (L.br d x), neg_neg, hstep1']
  -- Step 5: 3 • X = 0 where X = br d (br x (br d a))
  set X := L.br d (L.br x (L.br d a))
  have hX : X = -(X + X) := by
    have h5 : X = L.br (L.br d x) (L.br d a) + L.br x (L.br d (L.br d a)) :=
      L.br_deriv d x (L.br d a)
    rw [hstep2, L.br_neg_right, L.br_deriv x a (L.br x (L.br d a)), hstep3, hstep4] at h5
    calc X
        = L.br (L.br d x) (L.br d a) + -(X + (L.br (L.br d x) (L.br d a) + X)) := h5
      _ = -(X + X) := by abel
  have h3X : (3 : ℕ) • X = 0 := by
    have hsum : X + X + X = 0 := by
      calc X + X + X
          = -(X + X) + (X + X) := by rw [← hX]; abel
        _ = 0 := neg_add_cancel _
    simpa [succ_nsmul, zero_nsmul, add_assoc] using hsum
  rw [hxx, hstep1, L.br_neg_right, smul_neg, h3X, neg_zero]

/-- 诱导约当乘法 `x ∘ y = {x, e, y}` 满足经典约当恒等式：
    `(x ∘ y) ∘ (x ∘ x) = x ∘ (y ∘ (x ∘ x))`（在无 3-挠条件下）。 -/
theorem jordan_identity {e x y : V} (he : L.isG1 e) (hx : L.isG1 x) (hy : L.isG1 y)
    (h3 : ∀ v : V, (3 : ℕ) • v = 0 → v = 0) :
    L.jTriple (L.jTriple x e y) e (L.jTriple x e x) =
      L.jTriple x e (L.jTriple y e (L.jTriple x e x)) := by
  have hcomm0 : L.br (L.br x (L.θ e)) (L.br (L.jTriple x e x) (L.θ e)) = 0 :=
    h3 _ (L.three_smul_commutator_zero hx he)
  have hact : L.jTriple x e (L.jTriple (L.jTriple x e x) e y) =
      L.jTriple (L.jTriple x e x) e (L.jTriple x e y) := by
    change L.br (L.br x (L.θ e)) (L.br (L.br (L.jTriple x e x) (L.θ e)) y) =
      L.br (L.br (L.jTriple x e x) (L.θ e)) (L.br (L.br x (L.θ e)) y)
    rw [L.br_deriv (L.br x (L.θ e)) (L.br (L.jTriple x e x) (L.θ e)) y,
      hcomm0, L.br_zero_left, zero_add]
  have hg1_xx : L.isG1 (L.jTriple x e x) := L.g1_closed hx he hx
  have hg1_xy : L.isG1 (L.jTriple x e y) := L.g1_closed hx he hy
  rw [L.jTriple_symm hg1_xy hg1_xx, ← hact, L.jTriple_symm hg1_xx hy]

end ThreeGradedLieData
end STG

#print axioms STG.ThreeGradedLieData.jTriple_symm
#print axioms STG.ThreeGradedLieData.jTriple_fundamental_identity
#print axioms STG.ThreeGradedLieData.three_smul_commutator_zero
#print axioms STG.ThreeGradedLieData.jordan_identity
