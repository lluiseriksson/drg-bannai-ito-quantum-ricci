# The Arbitrary-Diameter Distance-Regular Graph Quantum Ricci Master Equation

**AIRR Persistent Identifier:** `ARR-2026-75DC6J4B258428GV` v1  
**Author:** Lluis Eriksson (`Independent Researcher, Östersund, Sweden`, `editor@airr.science`)  
**Landing Page:** https://airr.science/papers/ARR-2026-75DC6J4B258428GV/

## Overview

This repository contains the manuscript (`paper/paper.tex`, `paper/ARR-2026-75DC6J4B258428GV-v1.pdf`) and dual zero-float verification artifacts proving the **Arbitrary-Diameter Distance-Regular Graph (DRG) Quantum Ricci Master Equation**, the **sharp $c_2 = 2$ arbitrary-diameter curvature phase transition**, the **Feit–Higman curvature sign dichotomy**, the **complete Bannai–Ito classical $P$- and $Q$-polynomial association-scheme classification**, and **complete cospectral quantum BSM separation** of the infinite Doob–Hamming family $D(m, n)$ and van Dam–Koolen's $155$-vertex twisted Grassmann graph $\widetilde{J}_2(5, 2)$ vs. $J_2(5, 2)$.

## Dual Verification (CI Green)

1. **Layer 1 — Standalone `Init`-Only Lean 4.36.0 (`lean/DrgBannaiItoQuantumRicci.lean`):**
   ```bash
   lean -DwarningAsError=true lean/DrgBannaiItoQuantumRicci.lean
   ```
   20 substantive all-parameter theorems, zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`.
2. **Layer 2 — AST-Audited Zero-Float Exact $\mathbb{Q}$ Verifier (`verify/verify_zero_float.py`):**
   ```bash
   python3 verify/verify_zero_float.py
   ```
   `ZERO_FLOAT_AST_CLEAN`, pure standard library (`fractions.Fraction` + Faddeev–LeVerrier integer characteristic polynomials + Bunch–Kaufman Sylvester $LDL^T$ inertia), 6/6 suites (`master_sha256: f0212776ee533ebcd2d898f6f2b49a624392655b35f8b1c2824180aafacb3161`).
