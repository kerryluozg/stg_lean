# Sparse Tau Geometry (`stg_lean`)

[![Lean 4 CI](https://github.com/kerryluozg/stg_lean/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/kerryluozg/stg_lean/actions)
[![Release](https://img.shields.io/badge/release-v1.0.0-blue.svg)](https://github.com/kerryluozg/stg_lean/releases/tag/v1.0.0)
[![Modules](https://img.shields.io/badge/modules-27%20sealed-informational.svg)](#module-architecture)
[![Sorry](https://img.shields.io/badge/sorry-0-brightgreen.svg)](#zero-sorry--axiom-audit)
[![Axioms](https://img.shields.io/badge/axioms-standard%20only-brightgreen.svg)](#zero-sorry--axiom-audit)
[![Lean](https://img.shields.io/badge/Lean-v4.37.0--rc2-purple.svg)](https://lean-lang.org/)

Machine-checked Lean 4 formalization of **Sparse Tau Geometry (STG)** — **27 sealed zero-sorry modules** (80 definitions, 235 theorems/lemmas).

## Architectural Pillars

1. **Parity & Kähler–Sasakian Dichotomy:** Mutually exclusive split for d ≥ 2 into even Kähler complex structures (J² = -I) and odd Sasakian / almost-contact structures (φ² = -I + ξ ⊗ η, η(ξ) = 1, φ(ξ) = 0, φᵀ(η) = 0).
2. **Non-Hermitian & Lie Operators:** Non-Hermitian spectral relations and explicit sl(2, ℝ) ≅ so(2, 1) Cartan–Weyl bracket realizations.
3. **Circulant Algebra & Algebraic DFT Unitarity:** Analytic-free DFT over fields with primitive n-th root ω (n ≠ 0), proving CᵀC = I, circulant commutativity, F F⁻¹ = F⁻¹ F = I, and diagonalization of circulants and periodic Laplacian Δ_P.
4. **Capstone Synthesis (`STG.MasterSynthesis`):** Unified theorems `stg_parity_sasakian_dichotomy`, `stg_operator_chain_synthesis`, and constructive non-vacuity certificate `stg_nonvacuity_master_certificate` over ℝ and ℚ.

## Module Architecture

| # | Module | Description | Defs | Thms |
|---:|---|---|---:|---:|
| 01 | [`STG.TierACore`](STG/TierACore.lean) | Part 1: 全奇数维中心反馈投影代数闭环 | 0 | 6 |
| 02 | [`STG.AlgebraClosure`](STG/AlgebraClosure.lean) | STG Algebra Closure (Tier A — Module 2) | 9 | 40 |
| 03 | [`STG.KricheverAlgebraic`](STG/KricheverAlgebraic.lean) | STG Krichever Algebraic Core (Tier A — Module 3) | 9 | 6 |
| 04 | [`STG.SpectralRealization`](STG/SpectralRealization.lean) | STG Spectral Realization (Tier A — Module 4) | 4 | 10 |
| 05 | [`STG.InvolutionInverse`](STG/InvolutionInverse.lean) | STG Involution Inverse (Tier A — Module 5) | 1 | 6 |
| 06 | [`STG.ParityObstruction`](STG/ParityObstruction.lean) | STG Parity Obstruction (Tier A — Module 6) | 0 | 5 |
| 07 | [`STG.KricheverRealization`](STG/KricheverRealization.lean) | STG Krichever Realization (Tier A — Module 7) | 5 | 7 |
| 08 | [`STG.ParityDichotomy`](STG/ParityDichotomy.lean) | STG Parity Dichotomy (Tier A — Module 8) | 2 | 7 |
| 09 | [`STG.TauShiftDefect`](STG/TauShiftDefect.lean) | STG Tau Shift & Rank-1 Boundary Defect (Tier A — Module 9) | 3 | 4 |
| 10 | [`STG.TrigCMRealization`](STG/TrigCMRealization.lean) | STG Trigonometric / Hyperbolic CM Realization (Tier A — Module 10) | 5 | 8 |
| 11 | [`STG.TauNilpotency`](STG/TauNilpotency.lean) | STG Tau Nilpotency & Finite-Dimensional Trace Index (Tier A — Module 11) | 0 | 7 |
| 12 | [`STG.AlmostContactAlgebra`](STG/AlmostContactAlgebra.lean) | STG Almost Contact Metric Algebra (Tier A — Module 12) | 6 | 7 |
| 13 | [`STG.DiscreteLaplacianDefect`](STG/DiscreteLaplacianDefect.lean) | STG Discrete Laplacian & Boundary Defect Factorization (Tier A — Module 13) | 3 | 12 |
| 14 | [`STG.DiscreteGreenInverse`](STG/DiscreteGreenInverse.lean) | STG Discrete Green's Function & Explicit Inverse of `-Δ_D` (Tier A — Module 14) | 2 | 10 |
| 15 | [`STG.ContactConeLift`](STG/ContactConeLift.lean) | STG Almost Contact Projection Decomposition & Kähler Cone Lift (Tier A — Module 15) | 3 | 6 |
| 16 | [`STG.PeriodicShiftClosure`](STG/PeriodicShiftClosure.lean) | STG Periodic Boundary Suture & Cyclic Shift Closure (Tier A — Module 16) | 4 | 10 |
| 17 | [`STG.PeriodicLaplacian`](STG/PeriodicLaplacian.lean) | STG Periodic (Circulant) Discrete Laplacian (Tier A — Module 17) | 1 | 7 |
| 18 | [`STG.AsymmetricShiftGauge`](STG/AsymmetricShiftGauge.lean) | STG Asymmetric Shift Gauge Transformation & OBC/PBC Obstruction (Tier A — Module 18) | 1 | 9 |
| 19 | [`STG.NonHermitianIsoSpectral`](STG/NonHermitianIsoSpectral.lean) | STG Non-Hermitian Twisted-Boundary Isospectrality & Skin Eigenmodes (Tier A — Module 19) | 1 | 6 |
| 20 | [`STG.SasakianStructure`](STG/SasakianStructure.lean) | STG Sasakian Transverse Complex Structure & Kähler Cone Symplectic Invariance (Tier A — Module 20) | 0 | 9 |
| 21 | [`STG.JordanTripleKKT`](STG/JordanTripleKKT.lean) | STG Three-Graded Lie Algebra (KKT) & Jordan Triple System (Tier A — Module 21) | 2 | 12 |
| 22 | [`STG.NonHermitianGreenInverse`](STG/NonHermitianGreenInverse.lean) | STG Non-Hermitian Hatano–Nelson Discrete Green's Function Inverse (Tier A — Module 22) | 2 | 7 |
| 23 | [`STG.JordanTripleRealization`](STG/JordanTripleRealization.lean) | STG Block-Matrix 3-Graded Lie Realization of KKT Jordan Triple (Tier A — Module 23) | 3 | 9 |
| 24 | [`STG.CirculantSpectrum`](STG/CirculantSpectrum.lean) | STG Circulant Commutative Algebra & Algebraic Discrete Fourier Spectrum (Tier A — Module 24) | 2 | 6 |
| 25 | [`STG.DiscreteFourierUnitarity`](STG/DiscreteFourierUnitarity.lean) | STG Algebraic Discrete Fourier Unitarity & Diagonalization (Tier A — Module 25) | 4 | 7 |
| 26 | [`STG.MasterSynthesis`](STG/MasterSynthesis.lean) | STG Master Synthesis & Non-Vacuity Certificate (v1.0.0 Capstone — Module 26) | 8 | 10 |
| 27 | [`STG.Basic`](STG/Basic.lean) | Basic | 0 | 2 |

## Zero-sorry & Axiom Audit

- **Sealed Release:** [v1.0.0](https://github.com/kerryluozg/stg_lean/releases/tag/v1.0.0) (commit `6e28ddde520700d45a210fdbbc4d987417e51aa4`)
- **Zero `sorryAx` & Custom Axioms:** All 27 modules compile cleanly under GitHub Actions CI.
- **Standard Axioms Only:** `[propext, Classical.choice, Quot.sound]`

## Local Reproduction

```bash
lake exe cache get && lake build
grep -rnw "sorry" STG/ STG.lean || echo "PASS: zero sorry"
```

## Citation

```bibtex
@software{stg_lean_v1_0_0,
  author  = {Luo, Zong},
  title   = {Sparse Tau Geometry (stg\_lean): Formal Lean 4 Verification Archive},
  version = {v1.0.0},
  year    = {2026},
  url     = {https://github.com/kerryluozg/stg_lean/releases/tag/v1.0.0},
  note    = {27 sealed zero-sorry Lean 4 modules; commit 6e28ddde5207}
}
```
