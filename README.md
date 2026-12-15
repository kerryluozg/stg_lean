# STG — Lean 4 Formalization / 稀疏 τ 几何（STG）Lean 4 形式化库

[![Lean CI](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-blue)
![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only%20(Zero%20sorryAx)-brightgreen)

Machine-verified Lean 4 / Mathlib 4 formalization of core algebraic, integrable-system, parity-dichotomy, almost-contact, Sasakian/Kähler-cone, 3-graded Lie / Jordan-triple (KKT) and block-matrix realization, shift-defect, periodic-suture, discrete/circulant-Laplacian and algebraic Fourier spectrum, Hermitian & non-Hermitian Green-inverse, gauge-obstruction, GBZ isospectrality, concrete realization, and explicit-inverse theorems in **Sparse Tau Geometry (STG)**. All 24 modules are continuously checked by GitHub Actions (`leanprover/lean-action@v1`) with strict `axiom-audit` enforcement.

本项目为 **稀疏 τ 几何（Sparse Tau Geometry, STG）** 核心代数闭环、椭圆与三角可积系统、奇偶维数充要刻画、奇数维几乎切触度量结构与 Sasakian/Kähler 锥复化、三分次李代数 KKT 约当三元积与分块矩阵存在性见证、支撑移位与边界缺陷代数、周期边界缝合、离散/周期拉普拉斯因式分解与纯代数傅里叶谱、厄米与非厄米 Hatano–Nelson 格林函数显式逆、GBZ 扭曲边界等谱与趋肤局域化本征模、具体存在性构造及显式矩阵逆的 Lean 4 / Mathlib 4 机器证明库。全部 24 个模块均通过 GitHub Actions 云端真内核编译，并由 `leanprover-community/axiom-audit` 强制执行零 `sorryAx` 公理白名单审计。

---

## Verified Modules & Theorem Inventory / 已验证模块与定理清单

Root entry / 根目录入口：`STG.lean`

### 1. `STG.TierACore`
Central feedback projection algebra and $M_2(K)$ Weierstrass isospectral rigidity / 中心反馈投影代数闭环与 $M_2(K)$ Weierstrass 方程等谱刚性：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.feedback_projection_algebra` | Closed algebra for $F_+, F_-$ under $J^2 = -1$, $J^\top = -J$, $\langle u, u \rangle = 2$ / 中心反馈投影代数闭环（幂等性、平方关系与 $J$-交换/反交换律） |
| `STG.feedback_Fm_mul_Fp` | Right-absorption identity $F_- F_+ = F_-$ / 右吸收恒等式 $F_- F_+ = F_-$ |
| `STG.weierstrass_m2_isospectral_rigidity` | Non-commuting $M_2(K)$ solutions to $(Y')^2 = 4Y^3 - g_2 Y - g_3 I$ force $\operatorname{tr}(Y')=0$ and scalar squares / 非交换 $2\times 2$ 矩阵 Weierstrass 方程的零迹与标量平方等谱刚性 |

### 2. `STG.AlgebraClosure`
Abstract `SpectralPackage K A q` over an arbitrary field $K$ and associative $K$-algebra $A$ / 任意域 $K$ 与结合代数 $A$ 上抽象 `SpectralPackage` 的无根式代数闭环：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.SpectralPackage.E_tilde_mul` | Radical-free $M_q(K)$ matrix-unit multiplication $\tilde{E}_{m\ell}\tilde{E}_{ab} = \delta_{\ell a}\tilde{E}_{mb}$ / 无根式单边去权矩阵单位的完整 $M_q(K)$ 乘法表 |
| `STG.SpectralPackage.E_minus_mul_E_minus` | Anti-holomorphic channel closure $\tilde{E}^-_{m\ell}\tilde{E}^-_{ab} = \delta_{\ell a}\tilde{E}_{mb}$ / 反全纯通道乘法闭环 |
| `STG.SpectralPackage.matrixRep_mul` | Multiplicative algebra homomorphism embedding $M_q(K) \hookrightarrow A$ / $M_q(K)$ 矩阵表示的代数同态嵌入 |
| `STG.SpectralPackage.dark_channel_zero_leakage` | Left/right annihilation with dark-sector projector $P_{\mathrm{dark}} = 1 - \sum_m P_m$ / 暗通道投影的左右零泄漏 |
| `STG.SpectralPackage.dark_sector_decoupling` | Complete decoupling of any dark-sector operator $X = P_{\mathrm{dark}} X P_{\mathrm{dark}}$ / 暗区任意算子与亮区代数的完全解耦 |
| `STG.SpectralPackage.E_tilde_intertwine_J_mode` | Intertwining law $\tilde{E}_{m\ell} J_\ell = J_m \tilde{E}_{m\ell}$ / 跨频复结构交织律 |
| `STG.SpectralPackage.complex_structure_teleportation` | Cross-frequency complex structure teleportation & orientation flip under $\tilde{E}^-$ / 跨频复结构瞬移定理（含平方为 $-\tilde{E}_{mm}$ 及反全纯定向翻转） |
| `STG.SpectralPackage.complex_structure_teleportation_simple` | Exact recovery of $J_m$ on simple modes ($\tilde{E}_{mm} = P_m$) / 单重频下精确恢复目标频局部复结构 $J_m$ |

### 3. `STG.KricheverAlgebraic`
Abstract `FayEllipticKernel K` interface over any commutative ring $K$ / 任意交换环 $K$ 上抽象 `FayEllipticKernel` 接口下的 $3\times 3$ 椭圆可积结构：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.FayEllipticKernel.lax_equation` | Entrywise verification of the $3\times 3$ elliptic Calogero-Moser Lax equation $\dot{L} = [L, M]$ / $3\times 3$ 椭圆 Calogero-Moser Lax 方程逐元验证 |
| `STG.FayEllipticKernel.isospectral_trace_deriv_zero` | General $n\times n$ commutator trace reduction for $\operatorname{tr}(L^k)$ ($k=1,2,3$) / 一般 $n\times n$ 等谱流前三个幂次迹导数约化为零 |
| `STG.FayEllipticKernel.conserved_quantities_deriv_zero` | Conservation of $I_1, I_2, I_3$ for the $3\times 3$ elliptic CM Lax pair / 三守恒量导数约化为零 |
| `STG.FayEllipticKernel.c2_eq` / `c3_eq` | Spectral curve coefficient reductions under Fay pair/triple identities / 谱曲线系数 $c_2, c_3$ 的 Fay 恒等式约化 |
| `STG.FayEllipticKernel.cubic_discriminant_cancellation` | Exact cancellation of $\pm 108\gamma^6\wp(z)^3$ in $\Delta = -4c_2^3 - 27c_3^2$ (center-of-mass frame $c_1 = 0$) / 质心系三次判别式中 $\pm 108\gamma^6\wp(z)^3$ 最高阶项精确抵消 |

### 4. `STG.SpectralRealization`
Concrete $q=2$ realization in $M_5(\mathbb{R})$ ($\mathbb{R}^2 \oplus \mathbb{R}^2 \oplus \mathbb{R}^1_{\mathrm{dark}}$) / 5 维实矩阵空间上的 $q=2$ 具体构造与暗通道非平凡性见证：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.realMatrixPackage_q2` | Concrete $q=2$ `SpectralPackage` instance in $M_5(\mathbb{R})$ with rank-1 feedback $F = u u^\top$ / 5 维实矩阵空间上带秩-1 反馈的 $q=2$ 无根式 `SpectralPackage` 实例 |
| `STG.realMatrixPackage_q2_dark_nontrivial` | Non-vacuity witness proving $P_{\mathrm{dark}} \neq 0$ and global $J_5^2 \neq -1$ / 非平凡性见证：证明暗通道投影非零且全局 $J_5^2 \neq -1$ |
| `STG.realMatrixPackage_q2_simple_mode` | Verification of simple-mode condition $\tilde{E}_{mm} = P_m$ in $M_5(\mathbb{R})$ / 验证具体实矩阵实例满足单重频条件 $\tilde{E}_{mm} = P_m$ |
| `STG.realMatrixPackage_q2_teleportation` | Concrete $5\times 5$ real-matrix cross-frequency complex-structure teleportation & orientation flip / 具体 $5\times 5$ 实矩阵上的跨频复结构瞬移与反全纯定向翻转推论 |

### 5. `STG.InvolutionInverse`
Explicit inverse of $M = E - P$ over an arbitrary field $K$ / 任意域 $K$ 上 $M = E - P$（$P^2 = I$）的显式逆定理与对合置换推论：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.allOnes_mul_allOnes` | All-ones matrix square identity $E^2 = n \cdot E$ / 全 1 矩阵平方公式 $E^2 = n \cdot E$ |
| `STG.involution_sub_mul_right` / `left` | Direct two-sided inverse verification for $(E - P)\left(\frac{1}{n-1}E - P\right) = I$ / 左右逆恒等式直接验证 |
| `STG.involution_sub_inv` / `inv_apply` | Explicit matrix and entrywise inverse $[(E - P)^{-1}]_{ij} = (n - 1)^{-1} - P_{ij}$ under $P^2=I, EP=PE=E$ / 矩阵与逐元显式逆主定理 |
| `STG.perm_involution_sub_inv_apply` | Unconditional corollary for any involutive permutation $\sigma \in S_n$ ($\sigma^2 = \mathrm{id}$) / 任意对合置换矩阵的无条件显式逆推论 |

### 6. `STG.ParityObstruction`
Odd-dimensional complex-structure obstruction and forced dark-sector necessity in $M_n(\mathbb{R})$ / 奇数维实矩阵空间的复结构障碍、反对称奇异性与暗区必然性定理：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.odd_dim_no_complex_structure` | No real $n\times n$ matrix satisfies $J^2 = -I_n$ when $n$ is odd / 奇数维实矩阵空间不存在全局复结构 $J^2 = -I_n$ |
| `STG.odd_dim_skew_det_zero` | Every odd-dimensional real skew-symmetric matrix has $\det J = 0$ / 奇数维实反对称矩阵行列式必为零 |
| `STG.odd_dim_forced_dark_sector` | Any odd-dimensional real-matrix `SpectralPackage` necessarily has $P_{\mathrm{dark}} \neq 0$ / 任意奇数维实矩阵谱包必然具有非平凡暗通道 $P_{\mathrm{dark}} \neq 0$ |
| `STG.zero_dark_sector_forces_even_dim` | Dual form: $P_{\mathrm{dark}} = 0$ forces the ambient dimension $n$ to be even / 对偶形式：无暗通道强制空间维数为偶数 |
| `STG.odd_dim_spectral_J_sq_ne_neg_one` | Global $J^2 \neq -1$ for every odd-dimensional real-matrix `SpectralPackage` / 奇数维实矩阵谱包全局 $J^2 = -1$ 恒不成立 |

### 7. `STG.KricheverRealization`
Rational Calogero-Moser instantiation of `FayEllipticKernel K` over an arbitrary field $K$ / 任意域 $K$ 上 3 粒子有理 Calogero-Moser 核的 `FayEllipticKernel` 存在性见证：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.wp_rat_symm` / `fay_*_rat` | Purely algebraic verification of all 6 rational Fay / Weierstrass identities ($g_2 = g_3 = c_q = 0$) / 有理退化极限下全部 6 条 Fay 与 Weierstrass 恒等式的纯代数证明 |
| `STG.rationalCMKernel` | Non-vacuous `FayEllipticKernel K` instance for any injective 3-particle configuration $q$ and $z \neq 0$ / 任意单射三粒子构型与 $z \neq 0$ 下的 `FayEllipticKernel` 实例构造 |
| `STG.rationalCM_lax_and_discriminant` | Automatic inheritance of $\dot{L} = [L, M]$ and $\pm 108\gamma^6 z^{-6}$ cubic discriminant cancellation / 自动继承 $3\times 3$ Lax 方程与三次判别式最高阶项精确抵消 |

### 8. `STG.ParityDichotomy`
Even-dimensional symplectic construction and exact iff characterization of global complex structures in $M_n(\mathbb{R})$ / 偶数维标准反对称辛矩阵构造与实矩阵全局复结构存在性的精确充要刻画：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.stdSymplecticJ` / `_sq` / `_skew` | Explicit block-diagonal symplectic matrix $J_{2k}$ via involutive `pairIdx` satisfying $J_{2k}^2 = -I_{2k}$ and $J_{2k}^\top = -J_{2k}$ / 基于对合配对 `pairIdx` 构造 $2k\times 2k$ 标准反对称辛矩阵并证明 $J_{2k}^2 = -I_{2k}, J_{2k}^\top = -J_{2k}$ |
| `STG.exists_skew_complex_structure_iff_even` | Strengthened iff characterization: $(\exists J \in M_n(\mathbb{R}), J^2 = -I_n \land J^\top = -J) \iff \operatorname{Even}(n)$ / 强化版充要刻画：存在反对称全局复结构当且仅当维数 $n$ 为偶数 |
| `STG.exists_complex_structure_iff_even` | Main iff characterization: $(\exists J \in M_n(\mathbb{R}), J^2 = -I_n) \iff \operatorname{Even}(n)$ / 主充要刻画：存在全局复结构当且仅当维数 $n$ 为偶数 |

### 9. `STG.TauShiftDefect`
Support-shift operators $\tau_+, \tau_-$ and rank-1 boundary defect algebra over any commutative ring $K$ / 任意交换环 $K$ 上 $n\times n$ 矩阵空间中的 $\tau_+$（截断/前移）与 $\tau_-$（缝合/后移）秩-1 边界缺陷代数：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.tauPlus` / `tauMinus` / `tauPlus_transpose` | Upper/lower shift matrices $\tau_+, \tau_-$ and transpose duality $\tau_+^\top = \tau_-$ / 上下移位算子定义及转置对偶律 $\tau_+^\top = \tau_-$ |
| `STG.tauPlus_mul_tauMinus` | Cut-suture defect law $\tau_+ \tau_- = I - E_{n-1, n-1}$ (terminal rank-1 boundary defect) / 截断-缝合缺陷律（末位秩-1 边界缺陷） |
| `STG.tauMinus_mul_tauPlus` | Suture-cut defect law $\tau_- \tau_+ = I - E_{0, 0}$ (initial rank-1 boundary defect) / 缝合-截断缺陷律（首位秩-1 边界缺陷） |
| `STG.tau_commutator_boundary_defect` | Boundary commutator law $[\tau_+, \tau_-] = E_{0,0} - E_{n-1, n-1}$ (bulk commutativity, defects localized on boundaries) / 交换子边界缺陷定理：内部完全对易、缺陷仅驻留两端边界 |

### 10. `STG.TrigCMRealization`
Non-degenerate ($g_2 = 4/3 \neq 0, g_3 = -8/27 \neq 0$) trigonometric/hyperbolic CM instantiation of `FayEllipticKernel K` in multiplicative coordinates / 任意特征非 2、非 3 域上乘法坐标下的非退化三角/双曲 3 粒子 CM 核存在性见证：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.wp_trig_symm` / `fay_*_trig` / `weierstrass_z_trig` | Purely algebraic verification of all 6 multiplicative-coordinate Fay / Weierstrass identities without transcendental functions / 无需超越函数，纯代数证明全部 6 条乘法坐标 Fay 与 Weierstrass 恒等式 |
| `STG.trigCMKernel` | Non-vacuous `FayEllipticKernel K` instance with non-zero modular invariants $g_2 = 4/3, g_3 = -8/27$ / 具有非零模不变量 $g_2 = 4/3, g_3 = -8/27$ 的非空 `FayEllipticKernel` 实例 |
| `STG.trigCM_lax_and_nondegenerate` | Explicit proof of $g_2 \neq 0, g_3 \neq 0$ and automatic inheritance of the $3\times 3$ Lax equation $\dot{L} = [L, M]$ / 显式证明模不变量非退化并自动继承 $3\times 3$ Lax 方程 |

### 11. `STG.TauNilpotency`
Power laws, exact nilpotency index, and finite-dimensional Toeplitz zero-trace index for $\tau_\pm$ / $\tau_\pm$ 移位算子的幂次逐元公式、精确幂零指数与有限维 Toeplitz 零迹律：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.tauPlus_pow_apply` / `tauMinus_pow_apply` | Entrywise $k$-step shift formulas $[(\tau_+)^k]_{ij} = \delta_{i+k,j}$ and $[(\tau_-)^k]_{ij} = \delta_{j+k,i}$ / $k$ 步上下移位的精确逐元公式 |
| `STG.tauPlus_pow_n_eq_zero` / `tauMinus_pow_n_eq_zero` | Exact nilpotency $(\tau_+)^n = 0$ and $(\tau_-)^n = 0$ / 上下移位算子的 $n$ 次精确幂零性 |
| `STG.tauPlus_pow_pred_ne_zero` | Sharpness of nilpotency index: $(\tau_+)^{n-1} \neq 0$ over any nontrivial commutative ring ($n > 0$) / 幂零指数不可再降：非平凡环上 $(\tau_+)^{n-1} \neq 0$ |
| `STG.tau_commutator_trace_zero` | Finite-dimensional Toeplitz zero-trace law $\operatorname{tr}([\tau_+, \tau_-]) = 0$ / 有限维 Toeplitz 零迹律（首末位边界缺陷在迹下精确抵消） |

### 12. `STG.AlmostContactAlgebra`
Algebraic almost contact metric structures $(\phi, \xi, \eta)$ unifying odd-dimensional dark sectors with Reeb geometry / 奇数维几乎切触度量结构 $(\phi, \xi, \eta)$ 与 Reeb 暗通道统一：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.AlmostContactStructure` | Abstract structure $(\phi, \xi, \eta)$ over any commutative ring $K$ satisfying $\phi^2 = -I + \xi\otimes\eta$, $\eta(\xi)=1$, $\phi\xi=0$, $\eta\phi=0$ / 任意交换环上的代数几乎切触结构定义 |
| `STG.stdAlmostContact` / `_skew` | Explicit skew-symmetric construction on $\mathbb{R}^{2k+1}$ with Reeb dark channel at index $2k$ / 在 $\mathbb{R}^{2k+1}$ 上显式构造反对称标准几乎切触结构 |
| `STG.stdAlmostContact_metric_compat` | Metric-compatible projection law $\phi^\top \phi = I - \xi\otimes\eta$ / 度量相容正交投影律 $\phi^\top \phi = I - \xi\otimes\eta$ |
| `STG.exists_almost_contact_of_odd` | Existence theorem: every odd-dimensional real space admits a skew-symmetric almost contact metric structure / 主定理：任意奇数维实空间必存在反对称几乎切触度量结构 |

### 13. `STG.DiscreteLaplacianDefect`
Discrete Dirichlet/Neumann Laplacians, symmetric difference factorization, and boundary leakage laws / 离散 Dirichlet/Neumann 拉普拉斯算子、对称差分因式分解与常向量边界漏流定理：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.one_sub_tauPlus_mul_one_sub_tauMinus` | One-sided shift factorization $(I - \tau_+)(I - \tau_-) = -\Delta_D - E_{n-1,n-1}$ / 单边移位因式分解 |
| `STG.neumannLaplacian_eq_factor_sub` | Exact defect relation $-\Delta_N = (I - \tau_+)(I - \tau_-) - E_{0,0}$ / Neumann 拉普拉斯与单边因式分解的精确关系 |
| `STG.diffOp_transpose_mul_diffOp` | Exact symmetric factorization $D^\top D = -\Delta_N$ for $D = \tau_+ - I + E_{n-1,n-1}$ / 前向差分算子的精确对称因式分解 $D^\top D = -\Delta_N$ |
| `STG.dirichletLaplacian_mulVec_const` / `neumannLaplacian_mulVec_const` | Boundary leakage laws: $\Delta_D \mathbf{1} = -(e_0 + e_{n-1})$ and $\Delta_N \mathbf{1} = 0$ / 常向量漏流定理：Dirichlet 漏流严格驻留两端，Neumann 零漏流 |

### 14. `STG.DiscreteGreenInverse`
Explicit 1D discrete Green's function inverse for $-\Delta_D$ and strict positivity / 一维离散格林函数矩阵、Dirichlet 负拉普拉斯显式逆与严格正性：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.discreteGreen` / `discreteGreen_transpose` | Symmetric 1D discrete Green's matrix $G_{ij} = \frac{(\min(i,j)+1)(n-\max(i,j))}{n+1}$ with $G^\top = G$ / 对称一维离散格林函数矩阵定义与转置不变性 |
| `STG.neg_dirichletLaplacian_mul_green` / `green_mul_neg_dirichletLaplacian` | Two-sided inverse identities $(-\Delta_D)G = I$ and $G(-\Delta_D) = I$ when $(n+1 : K) \neq 0$ / 左右逆直接验证 |
| `STG.neg_dirichletLaplacian_inv` | Explicit matrix inverse $(-\Delta_D)^{-1} = G$ over any field with $(n+1 : K) \neq 0$ / 显式矩阵逆主定理 |
| `STG.discreteGreen_pos` | Strict entrywise positivity $\forall i, j,\; G_{ij} > 0$ over $\mathbb{R}$ (discrete maximum principle kernel) / 实数域上的严格正性（离散极值原理内核） |

### 15. `STG.ContactConeLift`
Almost-contact horizontal/vertical projection decomposition, Yano $f$-structure identity, and Sasakian/Kähler cone lift / 几乎切触投影分解、Yano $f$-结构三次恒等式与 Sasakian/Kähler 锥复化：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.AlmostContactStructure.proj_decomp` | Orthogonal idempotent decomposition for $P_V = \xi\otimes\eta$ and $P_H = I - \xi\otimes\eta$ / Reeb 垂直与水平切触分布的正交幂等分解 |
| `STG.AlmostContactStructure.phi_cube_add_phi` | Yano $f$-structure cubic identity $\phi^3 + \phi = 0$ / Yano $f$-结构三次特征恒等式 |
| `STG.AlmostContactStructure.coneJ` / `coneJ_sq` | Canonical $(n+1)$-dimensional cone complexification $J_{\mathrm{cone}}^2 = -I_{n+1}$ / 典范 $n+1$ 维锥复化算子及全局复结构主定理 |
| `STG.AlmostContactStructure.coneJ_skew` | Skew-symmetry preservation $J_{\mathrm{cone}}^\top = -J_{\mathrm{cone}}$ when $\phi^\top = -\phi$ and $\xi = \eta$ / 代数 Kähler 锥反对称保持律 |

### 16. `STG.PeriodicShiftClosure`
Periodic boundary suture $C = \tau_+ + E_{n-1,0}$, orthogonality, zero commutator, and cyclic group order / 周期边界单秩-1 缝合、正交循环移位、零交换子与精确阶数 $C^n = I$：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.cyclicShift` / `cyclicShift_apply` | Cyclic shift $C = \tau_+ + E_{n-1,0}$ and entrywise characterization $C_{ij} = \delta_{\mathrm{next}(i), j}$ / 周期边界循环移位算子定义与逐元刻画 |
| `STG.cyclicShift_mul_transpose` / `cyclicShift_transpose_mul` | Exact orthogonality $CC^\top = I$ and $C^\top C = I$ (all boundary defects eliminated) / 精确左右正交性（首末位边界缺陷完全消除） |
| `STG.cyclicShift_commutator_zero` | Zero commutator $[C, C^\top] = 0$ / 周期缝合零交换子定理 |
| `STG.cyclicShift_pow_apply` / `cyclicShift_pow_n_eq_one` | Entrywise $k$-step cyclic shift $[C^k]_{ij} = \delta_{(i+k)\bmod n, j}$ and exact order $C^n = I$ / $k$ 步循环移位逐元公式与精确阶数 $C^n = I$ |

### 17. `STG.PeriodicLaplacian`
Periodic (circulant) discrete Laplacian $\Delta_P = C + C^\top - 2I$, symmetric factorization, translation invariance, and rank-2 suture difference / 周期离散拉普拉斯、对称因式分解、平移不变对易律与秩-2 边界缝合差：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.periodicLaplacian` / `periodicLaplacian_transpose` | Circulant Laplacian $\Delta_P = C + C^\top - 2I$ and symmetry $\Delta_P^\top = \Delta_P$ / 周期拉普拉斯算子定义与对称性 |
| `STG.periodicLaplacian_factorization` | Symmetric difference factorization $(I - C)^\top(I - C) = -\Delta_P$ / 对称差分因式分解 |
| `STG.cyclicShift_comm_periodicLaplacian` | Translation-invariance commutativity $C \Delta_P = \Delta_P C$ / 与循环移位算子的精确对易律 |
| `STG.periodicLaplacian_mulVec_const` | Periodic zero boundary leakage $\Delta_P \mathbf{1} = 0$ / 周期边界常向量零漏流定理 |
| `STG.periodicLaplacian_sub_dirichlet` | Exact rank-2 suture difference $\Delta_P - \Delta_D = E_{n-1,0} + E_{n-1,0}^\top$ / 与 Dirichlet 拉普拉斯的精确秩-2 边界缝合差 |

### 18. `STG.AsymmetricShiftGauge`
Exponential gauge transformation $S(r) = \operatorname{diag}(r^0, \dots, r^{n-1})$, Hatano–Nelson OBC symmetrization, and PBC gauge obstruction / 指数对角规范变换、开放边界 Hatano–Nelson 对称化定理与周期边界规范障碍：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.gaugeDiag` / `gaugeDiag_mul_inv` / `gaugeDiag_inv_mul` | Exponential gauge matrix $S(r) = \operatorname{diag}(r^0, \dots, r^{n-1})$ and two-sided inverse $S(r)^{-1} = S(r^{-1})$ ($r \neq 0$) / 指数对角规范矩阵定义与左右逆 |
| `STG.gauge_conj_tauPlus` / `gauge_conj_tauMinus` | Open-boundary shift conjugation $S(r)^{-1} \tau_+ S(r) = r \tau_+$ and $S(r)^{-1} \tau_- S(r) = r^{-1} \tau_-$ / 开放边界移位算子规范变换律 |
| `STG.obc_hatano_nelson_symmetrization` | OBC Hatano–Nelson symmetrization $S(r)^{-1}(\tau_+ + r^2 \tau_-)S(r) = r(\tau_+ + \tau_-)$ / 开放边界 Hatano–Nelson 相似对称化定理 |
| `STG.pbc_cyclicShift_gauge_obstruction` | PBC gauge obstruction $S(r)^{-1} C S(r) = r \tau_+ + r^{-(n-1)} E_{n-1,0}$ / 周期边界跨缝合规范障碍定理 |
| `STG.pbc_cyclicShift_gauge_compatible_iff` | Exact compatibility equivalence: $S(r)^{-1} C S(r) = r C \iff r^n = 1$ / 周期规范相容精确充要刻画 |

### 19. `STG.NonHermitianIsoSpectral`
GBZ twisted-boundary gauge recovery, OBC/PBC characteristic-polynomial isospectrality, and non-Hermitian skin eigenmodes / 广义布里渊区扭曲边界规范消除、特征多项式等谱定理与非厄米趋肤局域化本征模构造：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.twistedCyclicShift` / `twistedCyclicShift_gauge_recovery` | Twisted cyclic shift $C_{\mathrm{twist}}(r) = \tau_+ + r^n E_{n-1,0}$ and exact recovery $S(r)^{-1} C_{\mathrm{twist}}(r) S(r) = r C$ / 扭曲循环移位算子与边界规范消除定理 |
| `STG.twistedCyclicShift_transpose_gauge_recovery` | Transpose conjugation $S(r)^{-1} C_{\mathrm{twist}}(r^{-1})^\top S(r) = r^{-1} C^\top$ / 扭曲循环移位转置共轭律 |
| `STG.obc_hatano_nelson_charpoly` | OBC real-spectrum reduction $\operatorname{charpoly}(\tau_+ + r^2\tau_-) = \operatorname{charpoly}(r(\tau_+ + \tau_-))$ / 开放边界 Hatano–Nelson 特征多项式实谱还原定理 |
| `STG.gbz_twisted_pbc_charpoly` | GBZ twisted-PBC isospectrality $\operatorname{charpoly}(C_{\mathrm{twist}}(r) + r^2 C_{\mathrm{twist}}(r^{-1})^\top) = \operatorname{charpoly}(r(C + C^\top))$ / 扭曲周期边界 (GBZ) 特征多项式等谱定理 |
| `STG.obc_skin_eigenmode_localization` | Exponential skin eigenmode construction: $(\tau_+ + \tau_-)v = \lambda v \implies (\tau_+ + r^2\tau_-)(S(r)v) = (r\lambda)(S(r)v)$ / 非厄米趋肤局域化本征模构造 |

### 20. `STG.SasakianStructure`
Transverse complex structure on the horizontal contact distribution, Reeb kernel degeneracy, and Kähler cone symplectic invariance / 水平切触子空间横截复结构、Reeb 核退化性与 Kähler 锥辛不变性：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.AlmostContactStructure.phi_mul_projH` / `projH_mul_phi` / `phi_comm_projH` | Absorption and commutativity $\phi P_H = P_H \phi = \phi$ on the horizontal contact distribution / 水平切触投影吸收与对易律 |
| `STG.AlmostContactStructure.phi_projH_sq` | Transverse complex structure restriction $(\phi P_H)^2 = -P_H$ / 水平切触子空间上的严格复结构限制 |
| `STG.AlmostContactStructure.fundamentalForm_mulVec_xi` | Reeb kernel degeneracy $(-\phi)\xi = 0$ for the fundamental 2-form $\Phi = -\phi$ / 切触基本 2-形式 Reeb 核退化性 |
| `STG.AlmostContactStructure.coneSymplectic_sq` / `coneSymplectic_invariance` | Non-degeneracy $(-J_{\mathrm{cone}})^2 = -I_{n+1}$ and $J_{\mathrm{cone}}^\top(-J_{\mathrm{cone}})J_{\mathrm{cone}} = -J_{\mathrm{cone}}$ / Kähler 锥辛形式非退化性与 $J_{\mathrm{cone}}$-辛不变性 |
| `STG.stdAlmostContact_sasakian_cone_compatible` | Concrete instantiation on $\mathbb{R}^{2k+1}$ for `stdAlmostContact k` / 奇数维标准结构的 Sasakian 锥兼容性实例化 |

### 21. `STG.JordanTripleKKT`
Abstract 3-graded Lie algebra (KKT) interface, Jordan triple product $\{x,y,z\} = [[x,\theta(y)],z]$, and classical Jordan identity / 抽象三分次李代数 KKT 约当三元积、基本恒等式与经典约当恒等式：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.ThreeGradedLieData.jTriple_symm` | Outer symmetry $\{x, y, z\} = \{z, y, x\}$ for $x, z \in \mathfrak{g}_1$ / 约当三元积外指标对称性 |
| `STG.ThreeGradedLieData.jTriple_fundamental_identity` | KKT derivation identity $\{x,y,\{u,v,w\}\} = \{\{x,y,u\},v,w\} - \{u,\{y,x,v\},w\} + \{u,v,\{x,y,w\}\}$ / 约当三元基本恒等式（KKT 导子律） |
| `STG.ThreeGradedLieData.three_smul_commutator_zero` | Pure Jacobi commutator vanishing $3 \cdot [D(x,e), D(x\circ x, e)] = 0$ / 纯雅可比换位子消零律 |
| `STG.ThreeGradedLieData.jordan_identity` | Classical Jordan identity $(x \circ y) \circ (x \circ x) = x \circ (y \circ (x \circ x))$ under 3-torsion-freeness / 无 3-挠条件下的经典约当恒等式 |

### 22. `STG.NonHermitianGreenInverse`
Explicit inverse of $-\Delta_{\mathrm{NH}}(r) = 2rI - (\tau_+ + r^2\tau_-)$, directional exponential amplification, and positivity / 非厄米 Hatano–Nelson 负离散拉普拉斯显式格林函数逆、定向放大律与实数域严格正性：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.nonHermitianGreen_apply` | Entrywise formula $[G_{\mathrm{NH}}(r)]_{ij} = r^{-1} r^i G_{ij} (r^{-1})^j$ / 非厄米格林函数逐元显式公式 |
| `STG.negNonHermitianLaplacian_mul_green` / `green_mul_negNonHermitianLaplacian` | Two-sided inverse $(-\Delta_{\mathrm{NH}}(r))G_{\mathrm{NH}}(r) = G_{\mathrm{NH}}(r)(-\Delta_{\mathrm{NH}}(r)) = I$ ($r \neq 0, (n+1:K) \neq 0$) / 双边逆恒等式 |
| `STG.negNonHermitianLaplacian_inv` | Explicit matrix inverse $(-\Delta_{\mathrm{NH}}(r))^{-1} = G_{\mathrm{NH}}(r)$ / 显式矩阵逆主定理 |
| `STG.nonHermitianGreen_asymmetry_law` | Directional amplification law $r^{2j}[G_{\mathrm{NH}}(r)]_{ij} = r^{2i}[G_{\mathrm{NH}}(r)]_{ji}$ / 非厄米定向不对称放大律 |
| `STG.nonHermitianGreen_pos` | Strict positivity $\forall i, j,\; [G_{\mathrm{NH}}(r)]_{ij} > 0$ over $\mathbb{R}$ for $r > 0$ / 实数域严格正性 |

### 23. `STG.JordanTripleRealization`
Block-matrix 3-graded Lie realization of `ThreeGradedLieData` and classical matrix Jordan triple identity / 分块矩阵三分次李代数存在性见证与矩阵约当三元基本恒等式：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.blockSwap` / `blockSwap_sq` | Block-swap involution $S = \begin{pmatrix} 0 & I \\ I & 0 \end{pmatrix}$ satisfying $S^2 = I$ / 分块反转对合矩阵及平方律 |
| `STG.blockMatrixKKT` | Concrete non-vacuous `ThreeGradedLieData` instance on `Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K` / 任意交换环上的分块矩阵三分次李代数实例 |
| `STG.blockMatrixKKT_jTriple_eq` | Exact recovery $\{\operatorname{upRight}(X), \operatorname{upRight}(Y), \operatorname{upRight}(Z)\} = \operatorname{upRight}(XYZ + ZYX)$ / 精确还原经典矩阵约当三元积 |
| `STG.matrix_jordan_triple_fundamental` | Inherited matrix Jordan triple fundamental identity (KKT derivation law) / 自动继承任意交换环上 $n\times n$ 矩阵的约当三元基本恒等式 |

### 24. `STG.CirculantSpectrum`
Circulant commutative algebra and purely algebraic discrete Fourier spectrum for $C$ and $\Delta_P$ / 循环矩阵交换代数与纯代数离散傅里叶本征谱：

| Declaration / 定理名称 | Description / 核心内容 |
| :--- | :--- |
| `STG.fourierVec` / `circulant` | Algebraic Fourier eigenmode $v_\omega(j) = \omega^j$ and circulant matrix $\operatorname{Circ}(c) = \sum_k c_k C^k$ / 代数傅里叶向量与循环矩阵构造 |
| `STG.cyclicShift_mulVec_fourierVec` / `cyclicShift_transpose_mulVec_fourierVec` | Exact shift eigen-equations $C v_\omega = \omega v_\omega$ and $C^\top v_\omega = \omega^{-1} v_\omega$ ($\omega^n = 1$) / 循环移位及其转置的精确傅里叶本征方程 |
| `STG.periodicLaplacian_mulVec_fourierVec` | Exact periodic Laplacian dispersion $\Delta_P v_\omega = (\omega + \omega^{-1} - 2) v_\omega$ / 周期拉普拉斯精确傅里叶色散关系 |
| `STG.circulant_mulVec_fourierVec` | Exact eigenvalue formula $\operatorname{Circ}(c) v_\omega = (\sum_k c_k \omega^k) v_\omega$ / 任意循环矩阵的精确傅里叶特征值定理 |
| `STG.circulant_mul_comm` | Commutativity $\operatorname{Circ}(c)\operatorname{Circ}(d) = \operatorname{Circ}(d)\operatorname{Circ}(c)$ / 循环矩阵交换律 |

---

## Axiom Audit & Reproduction / 零 `sorryAx` 公理审计与复现步骤

### Axiom Policy / 公理白名单
Every declaration under namespace `STG` is verified to depend **solely** on Lean 4's standard foundational axioms:
```text
[propext, Classical.choice, Quot.sound]
```
No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms are permitted. CI fails automatically if any unpermitted axiom is introduced.

### Local Verification / 本地复现
Requires [elan](https://github.com/leanprover/elan) (toolchain locked in `lean-toolchain` to `leanprover/lean4:v4.37.0-rc2` and dependencies locked in `lake-manifest.json`):

```bash
git clone --branch v0.9.0 [https://github.com/kerryluozg/stg_lean.git](https://github.com/kerryluozg/stg_lean.git)
cd stg_lean
lake exe cache get
lake build
```

Each module ends with `#print axioms` commands for all main theorems, printing their exact axiom dependencies during `lake build`.

### Cloud CI Verification / 云端自动化审计
Every push to `main` (excluding doc/metadata-only changes via `paths-ignore`) triggers `.github/workflows/lean_ci.yml`:
1. Restores precompiled Mathlib `.olean` cache (`use-mathlib-cache: true`).
2. Builds the full `STG` package via `lake build`.
3. Runs `leanprover-community/axiom-audit` against all declarations under `STG`.

---

## Repository Layout / 仓库结构

```text
stg_lean/
├── .github/workflows/lean_ci.yml      # GitHub Actions Lean 4 CI & axiom-audit
├── CITATION.cff                       # Academic citation metadata (CFF 1.2.0)
├── STG.lean                           # Root module entry
├── STG/
│   ├── TierACore.lean                 # Feedback projection & M_2 Weierstrass rigidity
│   ├── AlgebraClosure.lean            # SpectralPackage, M_q closure, dark decoupling, J-teleportation
│   ├── KricheverAlgebraic.lean        # 3x3 elliptic CM Lax pair & cubic discriminant cancellation
│   ├── SpectralRealization.lean       # 5D q=2 real-matrix SpectralPackage & dark-channel witness
│   ├── InvolutionInverse.lean         # Explicit inverse [(E - P)⁻¹]ᵢⱼ = (n - 1)⁻¹ - Pᵢⱼ & involution perms
│   ├── ParityObstruction.lean         # Odd-dim complex-structure obstruction & forced dark sector
│   ├── KricheverRealization.lean      # Rational 3-particle CM instantiation of FayEllipticKernel
│   ├── ParityDichotomy.lean           # Even-dim symplectic J_{2k} & exact iff characterization
│   ├── TauShiftDefect.lean            # Support-shift operators τ± & rank-1 boundary defect algebra
│   ├── TrigCMRealization.lean         # Non-degenerate trigonometric 3-particle CM kernel (g₂, g₃ ≠ 0)
│   ├── TauNilpotency.lean             # τ± power laws, exact nilpotency index, Toeplitz zero-trace
│   ├── AlmostContactAlgebra.lean      # Odd-dim almost contact metric structure (φ, ξ, η)
│   ├── DiscreteLaplacianDefect.lean   # Discrete Laplacians, DᵀD = -Δ_N factorization, boundary leakage
│   ├── DiscreteGreenInverse.lean      # Explicit 1D discrete Green's function inverse (-Δ_D)⁻¹ = G & positivity
│   ├── ContactConeLift.lean           # Projection decomposition, φ³ + φ = 0, Kähler cone lift J_cone² = -I
│   ├── PeriodicShiftClosure.lean      # Periodic suture C = τ₊ + E_{n-1,0}, orthogonality, C^n = I
│   ├── PeriodicLaplacian.lean         # Circulant Laplacian Δ_P, (I-C)ᵀ(I-C) = -Δ_P, rank-2 suture diff
│   ├── AsymmetricShiftGauge.lean      # Exponential gauge S(r), Hatano-Nelson OBC symmetrization, PBC obstruction
│   ├── NonHermitianIsoSpectral.lean   # GBZ twisted-boundary charpoly isospectrality & skin eigenmodes
│   ├── SasakianStructure.lean         # Transverse complex structure & Kähler cone symplectic invariance
│   ├── JordanTripleKKT.lean           # 3-graded Lie KKT Jordan triple system & classical Jordan identity
│   ├── NonHermitianGreenInverse.lean  # Hatano-Nelson explicit Green inverse & directional amplification
│   ├── JordanTripleRealization.lean   # Block-matrix 3-graded Lie witness & matrix Jordan triple identity
│   └── CirculantSpectrum.lean         # Circulant commutative algebra & algebraic discrete Fourier spectrum
├── lakefile.lean                      # Lake package configuration (package STG)
├── lake-manifest.json                 # Locked Mathlib & dependency revisions
└── lean-toolchain                     # leanprover/lean4:v4.37.0-rc2
```
