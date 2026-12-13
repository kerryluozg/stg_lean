# STG — Lean 4 Formalization / 稀疏 τ 几何（STG）Lean 4 形式化库

[![Lean CI](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-blue)
![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only%20(Zero%20sorryAx)-brightgreen)

Machine-verified Lean 4 / Mathlib 4 formalization of core algebraic, integrable-system, and concrete matrix-realization theorems in **Sparse Tau Geometry (STG)**. All modules are continuously checked by GitHub Actions (`leanprover/lean-action@v1`) with strict `axiom-audit` enforcement.

本项目为 **稀疏 τ 几何（Sparse Tau Geometry, STG）** 核心代数闭环、椭圆可积系统与有限维实矩阵构造的 Lean 4 / Mathlib 4 机器证明库。所有模块均通过 GitHub Actions 云端真内核编译，并由 `leanprover-community/axiom-audit` 强制执行零 `sorryAx` 公理白名单审计。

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

---

## Axiom Audit & Reproduction / 零 `sorryAx` 公理审计与复现步骤

### Axiom Policy / 公理白名单
Every declaration under namespace `STG` is verified to depend **solely** on Lean 4's standard foundational axioms:
```text
[propext, Classical.choice, Quot.sound]

下面的 Termux 命令会先将当前目录里原有的 README.md 完整备份为带时间戳的本地文件（README.md.bak.YYYYMMDD_HHMMSS，绝不删除），再写入涵盖全部 4 个已封板模块的完整中英双语 README.md，最后仅把 README.md 提交并推送到 origin main（本地备份文件不会被推上 GitHub）。
1. Termux 一键备份原文件、写入完整 README.md 并推送
整段复制到 Termux 运行（拉到底部确认看到 # === END === 再回车）：
cd ~/stg_lean

# 1) 保留原文件：若存在则带时间戳备份在本地，不删除
if [ -f README.md ]; then
  BAK="README.md.bak.$(date +%Y%m%d_%H%M%S)"
  cp -a README.md "$BAK"
  echo "原文件已安全备份至: $BAK"
fi

# 2) 写入涵盖四大模块的完整中英双语 README.md
cat << 'EOF' > README.md
# STG — Lean 4 Formalization / 稀疏 τ 几何（STG）Lean 4 形式化库

[![Lean CI](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.37.0--rc2-blue)
![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only%20(Zero%20sorryAx)-brightgreen)

Machine-verified Lean 4 / Mathlib 4 formalization of core algebraic, integrable-system, and concrete matrix-realization theorems in **Sparse Tau Geometry (STG)**. All modules are continuously checked by GitHub Actions (`leanprover/lean-action@v1`) with strict `axiom-audit` enforcement.

本项目为 **稀疏 τ 几何（Sparse Tau Geometry, STG）** 核心代数闭环、椭圆可积系统与有限维实矩阵构造的 Lean 4 / Mathlib 4 机器证明库。所有模块均通过 GitHub Actions 云端真内核编译，并由 `leanprover-community/axiom-audit` 强制执行零 `sorryAx` 公理白名单审计。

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

---

## Axiom Audit & Reproduction / 零 `sorryAx` 公理审计与复现步骤

### Axiom Policy / 公理白名单
Every declaration under namespace `STG` is verified to depend **solely** on Lean 4's standard foundational axioms:
```text
[propext, Classical.choice, Quot.sound]

No sorryAx, Lean.ofReduceBool, Lean.trustCompiler, or custom axioms are permitted. CI fails automatically if any unpermitted axiom is introduced.
Local Verification / 本地复现
Requires elan (toolchain locked in lean-toolchain to leanprover/lean4:v4.37.0-rc2 and dependencies locked in lake-manifest.json):
git clone [https://github.com/kerryluozg/stg_lean.git](https://github.com/kerryluozg/stg_lean.git)
cd stg_lean
lake exe cache get
lake build

Each module ends with #print axioms commands for all main theorems, printing their exact axiom dependencies during lake build.
Cloud CI Verification / 云端自动化审计
Every push to main triggers .github/workflows/lean_ci.yml:
 * Restores precompiled Mathlib .olean cache (use-mathlib-cache: true).
 * Builds the full STG package via lake build.
 * Runs leanprover-community/axiom-audit against all declarations under STG.
Repository Layout / 仓库结构
stg_lean/
├── .github/workflows/lean_ci.yml   # GitHub Actions Lean 4 CI & axiom-audit
├── STG.lean                        # Root module entry
├── STG/
│   ├── TierACore.lean              # Feedback projection & M_2 Weierstrass rigidity
│   ├── AlgebraClosure.lean         # SpectralPackage, M_q closure, dark decoupling, J-teleportation
│   ├── KricheverAlgebraic.lean     # 3x3 elliptic CM Lax pair & cubic discriminant cancellation
│   └── SpectralRealization.lean    # 5D q=2 real-matrix SpectralPackage & dark-channel witness
├── lakefile.lean                   # Lake package configuration (package STG)
├── lake-manifest.json              # Locked Mathlib & dependency revisions
└── lean-toolchain                  # leanprover/lean4:v4.37.0-rc2

