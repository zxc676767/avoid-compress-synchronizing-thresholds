# Tight Avoid-or-Compress Thresholds in Finite and Synchronizing Automata

This repository contains the `amsart` LaTeX manuscript (`main.tex`), complete **Lean 4 (`v4.37.1`) + Mathlib4 (`v4.37.1`)** formalization (`lean/`), and standalone **Rust** computational verification suite (`scripts/verify_avoid_compress.rs`) resolving **Open Problem 4** of Marek Szykuła (*"Synchronizing Automata: Open Problems"*, *EPTCS* **451** (2026), 33–47; `arXiv:2608.24245`) across all bounded-corank and bounded-gap regimes, together with a complete exact classification for all $2 \le n \le 7$.

## Mathematical Summary

Let $\mathcal{A} = (Q, \Sigma, \delta)$ be an $n$-state deterministic finite complete semiautomaton and let $\varnothing \neq A \subsetneq S \subseteq Q$ with $|S| = s$ and $|A| = a$. The **avoid-or-compress threshold** $\tau_{\mathcal{A}}(S, A)$ is the minimum length $|w|$ of a word $w \in \Sigma^*$ such that either $A \nsubseteq \delta(S, w)$ (*avoid*) or $|\delta(S, w)| < |S|$ (*compress*). Let $f_{\mathrm{gen}}(n, s, a)$, $f_{\mathrm{sync}}(n, s, a)$, and $f_{\mathrm{sc},2}(n, s, a)$ denote the worst-case values of $\tau_{\mathcal{A}}(S, A)$ over general automata (having at least one avoidable state in $A$), synchronizing automata, and strongly connected binary ($|\Sigma| = 2$) synchronizing automata, respectively.

1. **Theorem 1 (Dual Universal Upper Bounds & Pin–Frankl Corollary)**:
   - $f_{\mathrm{gen}}(n, s, a) \le n - a$ and $f_{\mathrm{sync}}(n, s, a) \le n - a$ (via row-pushforward subspace dimension stabilization in $\mathbb{Q}^Q$ and simple-path loop pruning for universal sinks).
   - Every compressible $s$-subset compresses in length at most $\binom{n - s + 2}{2}$ (proved via an elementary upper-triangular bivariate-polynomial formalization of Frankl's 1982 skew set-pair theorem), yielding
     $$f_{\mathrm{sc},2}(n, s, a) \le f_{\mathrm{sync}}(n, s, a) \le \min\!\left(n - a,\ \binom{n - s + 2}{2}\right)$$
     and recovering the classical Pin–Frankl cubic reset bound $\mathrm{rt}(\mathcal{A}) \le \binom{n + 1}{3} = \frac{n^3 - n}{6}$.
2. **Theorem 2 (Exact Corank-0 and Corank-1 Thresholds Without Synchronizability)**:
   - For all $n \ge 2$ and $1 \le a \le n - 1$, $f_{\mathrm{sc},2}(n, n, a) = f_{\mathrm{sync}}(n, n, a) = f_{\mathrm{gen}}(n, n, a) = 1$.
   - For all $n \ge 3$ and $1 \le a \le n - 2$, $f_{\mathrm{sc},2}(n, n - 1, a) = f_{\mathrm{sync}}(n, n - 1, a) = f_{\mathrm{gen}}(n, n - 1, a) = \min(n - a, 3)$, attained by Černý's binary automata $\mathcal{C}_n$.
3. **Theorem 3 (Exact Corank-2 Thresholds)**:
   - For all $n \ge 4$ and $1 \le a \le n - 3$, $f_{\mathrm{sc},2}(n, n - 2, a) = f_{\mathrm{sync}}(n, n - 2, a) = \min(n - a, 6)$, established via a universal cycle-splicing theorem lifting $6$-state and $7$-state binary base witnesses.
4. **Theorem 4 (Sharpness of $n - |A|$ in Binary Strongly Connected Synchronizing Automata)**:
   - Expanding Szykuła's sole known tight case $(s, a) = (2, 1)$ to three infinite two-parameter families (the *Cycle-Latch* family $\mathcal{E}_{n, a}$ and the *Funnel* family $\mathcal{F}_{n, s, a}$):
     - $f_{\mathrm{sc},2}(n, a + 1, a) = n - a$ for all $n \ge 3, 1 \le a \le n - 2$;
     - $f_{\mathrm{sc},2}(n, a + 2, a) = n - a$ for all $n \ge 4, 1 \le a \le n - 3$;
     - $f_{\mathrm{sc},2}(n, a + 3, a) = n - a$ for all $n \ge 6, 1 \le a \le n - 5$.
5. **Theorem 5 (Complete Exact Classification for $2 \le n \le 7$)**:
   - Across all $56$ valid parameter triples $(n, s, a)$ with $2 \le n \le 7$ and $1 \le a < s \le n$,
     $$f_{\mathrm{sc},2}(n, s, a) = f_{\mathrm{sync}}(n, s, a) = \min\!\left(n - a,\ \binom{n - s + 2}{2}\right).$$

## Repository Structure

```text
.
├── main.tex                                         # Publication-ready amsart LaTeX manuscript
├── lean/
│   ├── lakefile.toml                                # Lake package configuration (Mathlib v4.37.1)
│   ├── lean-toolchain                               # leanprover/lean4:v4.37.1
│   ├── lake-manifest.json                           # Locked Mathlib4 dependency manifest
│   ├── AvoidCompress.lean                           # Root library import
│   └── AvoidCompress/
│       ├── Basic.lean                               # Semiautomata, subset action, Cerny pair criterion
│       ├── SubspaceBound.lean                       # Theorem 1(i): linear-algebraic subspace bound n - |A|
│       ├── FranklBound.lean                         # Theorem 1(ii)-(iii): Frankl set pairs & Pin-Frankl bound
│       ├── HighCorank.lean                          # Theorem 2 upper bounds without synchronizability
│       ├── ExtremalFamilies.lean                    # Cerny C_n & Cycle-Latch E_{n,a} families (Theorem 4(i))
│       ├── FunnelFamily.lean                        # Funnel family F_{n,s,a} (Theorem 4(ii)-(iii))
│       ├── CorankTwoAndClassification.lean          # Cycle-splicing, Theorems 2, 3, 4, and 5
│       └── AxiomAudit.lean                          # 16-theorem #guard_msgs in #print axioms audit
├── scripts/
│   └── verify_avoid_compress.rs                     # Zero-dependency Rust computational verification suite
└── .github/workflows/
    └── verify.yml                                   # CI workflow: Lean 4 build, Rust suite, pdflatex PDF
```

## Reproduction Commands

### 1. Lean 4 Formal Verification (`0` `sorry`, `0` custom axioms)

```bash
cd lean
lake exe cache get
lake build
```

### 2. Standalone Rust Computational Verification Suite

```bash
rustc --edition 2021 -O -D warnings scripts/verify_avoid_compress.rs -o verify_avoid_compress
./verify_avoid_compress
```

### 3. LaTeX Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

## License

Released under the [MIT License](LICENSE).
