# Noncommutative and Multidimensional Feige–Samuels Small-Deviation Theory

Companion repository for:

> **Lluis Eriksson**, *Noncommutative and Multidimensional Feige–Samuels Small-Deviation Theory: Exact Collapse Thresholds, Unbounded Quantum–Classical Separation, and Matrix Small-Ball Bounds* (2026).

## Main Results

Let $X_1, \dots, X_n \in M_d(\mathbb{C})_+$ be independent Borel random positive semidefinite matrices with $\mathbb{E}[X_i] \preceq \mu_i I_d$. We study the small-deviation collapse threshold $\lambda_{\mathrm{crit}}$ below which $\inf \mathbb{P}(\lambda_{\max}(\sum_{i=1}^n X_i) < \lambda) = 0$:

1. **Universal $n$-Matrix Block-Frobenius Law (Theorem 2.2):** For all $n \ge 2$, $d \ge 1$, $\mu_1,\dots,\mu_n > 0$, and $\lambda > \max_k d\mu_k$ with $\frac{n-1}{n} d \sum_{i \ne j} \frac{\mu_i\mu_j}{(\lambda-d\mu_i)(\lambda-d\mu_j)} < 1$,
   $$\mathbb{P}\!\left(\lambda_{\max}\!\left(\sum_{i=1}^n X_i\right) < \lambda\right) \;\ge\; \left(\prod_{k=1}^n \frac{\lambda - d\mu_k}{\lambda}\right)\left(1 - \frac{n-1}{n} d \sum_{i \ne j} \frac{\mu_i\mu_j}{(\lambda-d\mu_i)(\lambda-d\mu_j)}\right) > 0,$$
   yielding $\lambda_{\mathrm{crit}}^{\mathrm{mat}}(n, d) \le d + (n-1)\sqrt{d}$ (strictly improving the trace bound $nd$ for all $n, d \ge 2$).
2. **Exact Two-Matrix Noncommutative Collapse Threshold (Theorem 3.1):** Unconditionally for every $d \ge 1$ and $\mu_1, \mu_2 > 0$,
   $$\lambda_{\mathrm{crit}}^{\mathrm{mat}}(2, d; \mu_1, \mu_2) = \frac{d(\mu_1+\mu_2) + \sqrt{d^2(\mu_1-\mu_2)^2 + 4d\mu_1\mu_2}}{2}, \qquad \lambda_{\mathrm{crit}}^{\mathrm{mat}}(2, d) = d + \sqrt{d},$$
   attained by independent rank-$1$ projections onto the computational and discrete Fourier bases, strictly surpassing SIC-POVM constructions $d(1 + (d+1)^{-1/2})$ for every $d \ge 2$.
3. **Exact Two-Vector Threshold $\lambda_{\mathrm{crit}}^{\mathrm{vec}}(2, d) = d + 1$ for All $d \ge 1$ & Unbounded Quantum–Classical Separation (Theorem 4.2 & Corollary 4.3):** For every dimension $d \ge 1$, all independent Borel vectors $X_1, X_2 \in \mathbb{R}_+^d$ with $\mathbb{E}[X_i] \le (1,\dots,1)$, and every $\lambda > d + 1$,
   $$\mathbb{P}(\|X_1 + X_2\|_\infty < \lambda) \ge \left(\frac{\lambda - (d + 1)}{\lambda}\right)^2 > 0,$$
   proving $\lambda_{\mathrm{crit}}^{\mathrm{vec}}(2, d) = d + 1$ and unconditional, unbounded quantum–classical separation $\lambda_{\mathrm{crit}}^{\mathrm{mat}}(2, d) - \lambda_{\mathrm{crit}}^{\mathrm{vec}}(2, d) = \sqrt{d} - 1 \to \infty$ as $d \to \infty$.
4. **Constant-Trace Selection Law, Exact All-$n$ Qubit Law, Clifford Chains & $3$-MUBs (Theorem 5.3):** $\lambda_{\mathrm{crit}}^{\mathrm{mat},\,\mathrm{tr}=d}(n, d) \le n + (d-1)\sqrt{\min(n, d^2-1)}$ for all $n \ge 1, d \ge 2$ via Shapley–Folkman–Starr selection and Prokhorov compactness, exact all-$n$ qubit law $\lambda_{\mathrm{crit}}^{\mathrm{mat},\,\mathrm{tr}=2}(n, 2) = n + \sqrt{\min(n, 3)}$, Clifford algebra lower bounds $n + \sqrt{\min(n, 2k+1)}$ in $M_{2^k}(\mathbb{C})_+$, and Wootters–Fields $3$-MUBs in $\mathbb{C}^3$ with exact minimum eigenvalue $6 > 4 + \sqrt{3} > 5$.
5. **Collapse of Scalar Feige $\lambda = n+1$ in $d \ge 2$ (Proposition 5.5):** $\inf \mathbb{P}(\lambda_{\max}(\sum X_i) < n+1) = 0$ for all $d \ge 2, n \ge 1$ (and non-strict $\le n+1$ collapses in $\mathbb{R}_+^d$ for $d \ge 3$ and in $M_d(\mathbb{C})_+$ for all $d \ge 2, n \ge 2$).

## Verification

### 1. Standalone Lean 4.36.0 Algebraic/Discrete Cores (`Init`-only, zero `sorry`, zero `native_decide`)

```bash
cd lean
lake build
```

Audits all `20` integer/list lemmas in `lean/FeigeMatrix.lean` via `lean/AuditAxioms.lean` (`-DwarningAsError=true`, zero Mathlib dependencies):
- `1` axiom-free theorem (`multi_matrix_quantum_separation_witnesses`)
- `2` `[propext]`-only theorems
- `12` `[propext, Quot.sound]` theorems
- `5` `[propext, Classical.choice, Quot.sound]` theorems

*Scope note:* Lean 4 certifies the discrete/integer algebraic cores; the continuous spectral, convex-separation, and measure-theoretic proofs are carried out analytically in the manuscript.

### 2. AST-Audited Zero-Float SymPy Suite

```bash
pytest -v tests/test_feige_matrix.py
```

Enforces zero floating-point literals, zero `float()` calls, and zero `ast.Div` operators across `scripts/verify_zero_float.py`, running `6/6` exact symbolic tests covering Theorems 2.2–5.3 and Proposition 5.5 (including exact counts `{0: 9, 9: 18}` for all 27 triples of Wootters–Fields $3$-MUBs in $\mathbb{C}^3$).

## License

- Manuscript (`paper/paper.tex`, `paper/paper.pdf`): **CC-BY-4.0**
- Lean 4 formalization, Python verification scripts, and tests: **MIT License** (see `LICENSE`)
