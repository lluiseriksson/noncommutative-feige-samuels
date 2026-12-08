# Noncommutative and Multidimensional Feige–Samuels Small-Deviation Theory

Companion repository for:

> **Lluis Eriksson**, *Noncommutative and Multidimensional Feige–Samuels Small-Deviation Theory: Exact Collapse Thresholds, Quantum–Classical Separation, and Matrix Small-Ball Bounds* (2026).

## Main Results

Let $X_1, \dots, X_n \in M_d(\mathbb{C})_+$ be independent Borel random positive semidefinite matrices with $\mathbb{E}[X_i] \preceq \mu_i I_d$. We study the small-deviation collapse threshold $\lambda_{\mathrm{crit}}$ below which $\inf \mathbb{P}(\lambda_{\max}(\sum_{i=1}^n X_i) < \lambda) = 0$:

1. **Universal $n$-Matrix Block-Frobenius Law (Theorem 1):** For all $n \ge 2$, $d \ge 1$, $\mu_1,\dots,\mu_n > 0$, and $\lambda > \max_k d\mu_k$ with $\frac{n-1}{n} d \sum_{i \ne j} \frac{\mu_i\mu_j}{(\lambda-d\mu_i)(\lambda-d\mu_j)} < 1$,
   $$\mathbb{P}\!\left(\lambda_{\max}\!\left(\sum_{i=1}^n X_i\right) < \lambda\right) \;\ge\; \left(\prod_{k=1}^n \frac{\lambda - d\mu_k}{\lambda}\right)\left(1 - \frac{n-1}{n} d \sum_{i \ne j} \frac{\mu_i\mu_j}{(\lambda-d\mu_i)(\lambda-d\mu_j)}\right) > 0,$$
   yielding $\lambda_{\mathrm{crit}}^{\mathrm{mat}}(n, d) \le d + (n-1)\sqrt{d}$ (strictly improving the trace bound $nd$ for all $n, d \ge 2$).
2. **Exact Two-Matrix Noncommutative Collapse Threshold (Theorem 2):** Unconditionally for every $d \ge 1$ and $\mu_1, \mu_2 > 0$,
   $$\lambda_{\mathrm{crit}}^{\mathrm{mat}}(2, d; \mu_1, \mu_2) = \frac{d(\mu_1+\mu_2) + \sqrt{d^2(\mu_1-\mu_2)^2 + 4d\mu_1\mu_2}}{2}, \qquad \lambda_{\mathrm{crit}}^{\mathrm{mat}}(2, d) = d + \sqrt{d},$$
   attained by independent rank-$1$ projections onto the computational and discrete Fourier bases, strictly surpassing SIC-POVM constructions $d(1 + (d+1)^{-1/2})$ for every $d \ge 2$.
3. **Exact Vectorial Threshold $\lambda_{\mathrm{crit}}^{\mathrm{vec}}(2, 2) = 3$ & Strict Quantum–Classical Separation (Theorem 3):** For all independent Borel vectors $X_1, X_2 \in \mathbb{R}_+^2$ with $\mathbb{E}[X_i] \le (1, 1)$ and every $\lambda > 3$,
   $$\mathbb{P}(\|X_1 + X_2\|_\infty < \lambda) \ge \left(\frac{\lambda - 3}{3\lambda}\right)^2 > 0,$$
   proving $\lambda_{\mathrm{crit}}^{\mathrm{vec}}(2, 2) = 3 < 2 + \sqrt{2} = \lambda_{\mathrm{crit}}^{\mathrm{mat}}(2, 2)$ via continuous Abel–Helly duality with $\delta$-Pareto frontiers.
4. **Constant-Trace Carathéodory Selection, Exact All-$n$ Qubit Law, Clifford Chains & $3$-MUBs (Theorem 4):** $\lambda_{\mathrm{crit}}^{\mathrm{mat},\,\mathrm{tr}=d}(n, d) \le n + (d-1)\sqrt{\min(n, d^2-1)}$ for all $n \ge 1, d \ge 2$, exact all-$n$ qubit law $\lambda_{\mathrm{crit}}^{\mathrm{mat},\,\mathrm{tr}=2}(n, 2) = n + \sqrt{\min(n, 3)}$, Clifford algebra lower bounds $n + \sqrt{\min(n, 2k+1)}$ in $M_{2^k}(\mathbb{C})_+$, and Wootters–Fields $3$-MUBs in $\mathbb{C}^3$ with exact minimum eigenvalue $6 > 5$.
5. **Collapse of Scalar Feige $\lambda = n+1$ in $d \ge 2$ (Theorem 5):** $\inf \mathbb{P}(\lambda_{\max}(\sum X_i) < n+1) = 0$ for all $d \ge 2, n \ge 1$ (and non-strict $\le n+1$ collapses in $\mathbb{R}_+^d$ for $d \ge 3$ and in $M_d(\mathbb{C})_+$ for all $d \ge 2, n \ge 2$).

## Verification

### 1. Standalone Lean 4.36.0 (`Init`-only, zero `sorry`, zero `native_decide`)

```bash
cd lean
lake build
```

Audits all `18` theorems in `lean/FeigeMatrix.lean` via `lean/AuditAxioms.lean` (`-DwarningAsError=true`, zero Mathlib dependencies):
- `1` axiom-free theorem (`multi_matrix_quantum_separation_witnesses`)
- `2` `[propext]`-only theorems
- `10` `[propext, Quot.sound]` theorems
- `5` `[propext, Classical.choice, Quot.sound]` theorems

### 2. Zero-Float SymPy Suite (AST-audited)

```bash
pytest -v tests/test_feige_matrix.py
```

Enforces zero floating-point literals, zero `float()` calls, and zero `ast.Div` nodes across `scripts/verify_zero_float.py`, running `6/6` exact symbolic tests covering Theorems 1–5.

## License

- Manuscript (`paper/paper.tex`, `paper/paper.pdf`): **CC-BY-4.0**
- Lean 4 formalization, Python verification scripts, and tests: **MIT License** (see `LICENSE`)
