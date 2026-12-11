# Positive Variation, Exponential Repulsion, and Sharp Aho–Sloane Phase Transitions for Erdős Problem #243

[![Palomar Registry](https://img.shields.io/badge/Palomar_Registry-PALOMAR--2026--12--11--000039-2ea44f.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039&version=1)

Machine-checked Lean 4 (`v4.35.0-rc2`) and Mathlib formalization registered in the [Palomar Registry (`PALOMAR-2026-12-11-000039`)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-11-000039&version=1), accompanying the manuscript *"Positive Variation, Exponential Repulsion, and Sharp Aho–Sloane Phase Transitions for Erdős Problem #243"* by **Edwin Jongsma** (`marvin@dionyziuz.com`).

## Mathematical Scope & Honest Limitations

**Erdős Problem #243** (Erdős–Graham 1980, p. 64; building on Erdős–Straus 1964) asks whether every strictly increasing sequence of positive integers $(a_n)_{n \ge 0}$ satisfying $\lim_{n \to \infty} a_n / a_{n-1}^2 = 1$ and $\sum_{n=0}^{\infty} 1/a_n \in \mathbb{Q}$ must eventually satisfy Sylvester's recurrence $a_n = a_{n-1}^2 - a_{n-1} + 1$.

**This project does NOT resolve Erdős Problem #243.** It proves twelve partial rigidity, dichotomy, collision-density, exponential-repulsion, and sharp floor-shifted series theorems using an elementary, CRT-free reduced-tail framework:

1. **Positive-Variation Rigidity, Coprimality Dichotomy, and Multi-Harmonic Overlap (Theorems 1.2(a)–(c)):**
   - `Erdos243.eventually_sylvester_of_sublinear_pos_var`: Sublinear positive variation ($\liminf_{n \to \infty} V_n^+ / n = 0$) of the inverse product ratio $R_j = \prod_{i < j} a_{N_0+i}^2 / a_{N_0+i+1}$ forces eventual Sylvester rigidity.
   - `Erdos243.eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var`: Linear positive variation ($\liminf_{n \to \infty} V_n^+ / n < \infty$) implies either eventual Sylvester rigidity or an eventually pairwise coprime tail.
   - `Erdos243.eventually_sylvester_of_multi_harmonic_rate_and_superpoly_lcm_overlap`: Irrationality criterion under a multi-harmonic one-sided rate $((k + 1) - c) a_{N_0+k}^2 \le (k + 1) a_{N_0+k+1}$ with super-$J^{c-1}$ prefix-LCM overlap (stated as an implication from rationality to eventual Sylvester rigidity, which is excluded by those hypotheses: for $c = 0$ the rate forces $a_{n+1} \ge a_n^2 > a_n^2 - a_n + 1$, while for $c \ge 1$ an eventual Sylvester tail is pairwise coprime so $O_J$ stabilizes and $\limsup O_J / J^{c-1} = \infty$ fails).
2. **Zero-Density Non-Coprime Collisions and Divisibility Irrationality (Theorems 1.3(a)–(b)):**
   - `Erdos243.zero_density_collisions_of_rational_sum`: For strictly increasing positive-integer sequences with $a_n / a_{n-1}^2 \to 1$ and rational reciprocal sum, non-coprime collisions $\{k : \exists i < k,\; \gcd(a_{N_0+i}, a_{N_0+k}) > 1\}$ have asymptotic density $0$ (also implied by Cook 2026, Proposition *"vanishing relative error makes strict gcd changes sparse"*; included for its self-contained prefix-LCM proof).
   - `Erdos243.irrational_of_pos_upper_density_dvd`: For strictly increasing positive-integer sequences with $a_n / a_{n-1}^2 \to 1$, if multiples of any fixed integer $d \ge 2$ have positive upper asymptotic density, then $\sum_{n=0}^{\infty} 1/a_n \notin \mathbb{Q}$ (requiring no further rate or variation assumption beyond the Erdős #243 growth limit).
3. **Exponential Repulsion and Infinitely-Often Lock-In (Theorems 1.4(a)–(c)):**
   - `Erdos243.eventually_sylvester_or_exp_repulsion`: Any non-Sylvester rational sequence with $a_n / a_{n-1}^2 \to 1$ must eventually satisfy $|a_{n+1}/a_n^2 - 1| > q^{-n}$ for every rational $q > 1$.
   - `Erdos243.irrational_of_exact_sq_io`: For strictly increasing positive-integer sequences with $a_n / a_{n-1}^2 \to 1$, hitting $a_{n+1} = a_n^2$ infinitely often forces irrationality.
   - `Erdos243.eventually_sylvester_iff_sylvester_step_io` and `Erdos243.eventually_sylvester_iff_linear_defect_io`: Under rationality, eventual Sylvester rigidity is equivalent to hitting $a_{n+1} = a_n^2 - a_n + 1$ infinitely often, and equivalent to $|a_{n+1} - a_n^2| \le C a_n$ infinitely often for some $C \in \mathbb{Q}$.
4. **Aho–Sloane Excess Divergence and Sharp $[1/2, 3/2)$ Floor-Shift Transition (Theorems 1.5(a)–(b)):**
   - `Erdos243.eventually_sylvester_or_aho_excess_sum_tendsto_atTop`: Reformulation of the classical Erdős–Straus product-ratio criterion showing existence of the Aho–Sloane base $\alpha > 1$ and divergence of $\sum_{k=0}^{j-1} \log(a_{N_0+k} / \alpha^{2^{N_0+k}}) \to +\infty$ for any non-Sylvester rational sequence.
   - `Erdos243.exists_rational_tail_intFloor_add_const_iff` and `Erdos243.exists_rational_intFloor_add_const_iff_nonneg`: Over positive-denominator tails $n \ge N_0$ (and from $n = 0$ for all $c \ge 0$), there exists $\alpha > 1$ with $\sum 1 / \lfloor \alpha^{2^n} + c \rfloor \in \mathbb{Q}$ if and only if $1/2 \le c < 3/2$.

**What remains open:** Ruling out sub-exponentially diverging ($R_j \to \infty$, $R_j = o((1+\varepsilon)^j)$), zero-collision-density, exponentially repelled Egyptian-fraction tails—including both the eventually pairwise-coprime linear-variation branch and oscillating trajectories with $V_n^+ / n \to \infty$.

## Relation to Prior Work

- **Classical foundations:** Sylvester (1880), Erdős–Straus (1964), Erdős (1975), Erdős–Graham (1980), Sándor (1984), Badea (1987, 1993), Aho–Sloane (1973), Vardi (1991), Kovač–Tao (2025).
- **Recent work (2025–2026):**
  - **Koizumi (2025/2026, *Integers* 26 #A28, arXiv:2504.05933):** proves single-step absorption (Lemma 13) and countability of exceptional bases $\alpha > 1$ for Type 2 irrationality of $\lfloor \alpha^{2^n} \rfloor$ (Theorem 4). Our Theorem 1.5(b) unconditionally proves irrationality for all $\alpha > 1$ at $c = 0$ and determines the exact rationalizable shift interval $[1/2, 3/2)$.
  - **Cook (2026, [`wcook04/plectis-erdos`](https://github.com/wcook04/plectis-erdos/tree/a501de956765730ba4e6c9ad284e6d65855d533a/paper/243)):** proves growth-rate rigidity, bounded negative defect, double-logarithmic defect bounds, and cancellation-GCD sparsity (which implies Theorem 1.3(a)).
  - **Çıracıoğlu (2026, [PALOMAR-2026-11-29-000052](https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-29-000052)):** formalizes one-sided iterated-logarithmic rates beyond $1/n$.

## Repository Structure & Verification

### Palomar Registry Formalization (Repository Root)
- `Challenge.lean`: Pure-Mathlib statement surface (zero custom definitions, `< 300` lines, Lean 4 `module` system, `Int.floor` positive-denominator guards, explicit `∀ n, 0 < a n`).
- `Solution.lean`: Self-contained, `sorry`-free Lean 4 `module` proving all twelve `Challenge.lean` theorems using only `[propext, Quot.sound, Classical.choice]`.
- `comparator.json`: Comparator configuration naming all twelve compared declarations and restricting permitted axioms to `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml`: Palomar `v0.4` structured metadata, provenance, bibliography, and theorem alignment.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Pinned build (`leanprover/lean4:v4.35.0-rc2`, Mathlib rev `065356127b1dc0016f66b7283ce0ce2c4055aa55`).
- `LICENSE`: MIT License.

### Accompanying arXiv Manuscript (`paper/`)
- `paper/main.tex` and `paper/main.pdf`: Complete 16-page LaTeX manuscript and compiled PDF with full human proofs for all results.
- `paper/erdos243_arxiv.tar.gz`: Ready-to-upload 6-file arXiv source bundle.
- `paper/anc/Erdos243Core.lean`, `paper/anc/StatementCheck.lean`, and pinned Lake files (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`): Summarized CRT-free Lean 4 `module` formalization (`225` declarations, `28` public theorems) matching Table 1 of the manuscript 1-to-1.

The full 74-cycle exploratory proving archive (`verified_proofs/Erdos243SylvesterBounds.lean`, `528` declarations) remains preserved in [`dionyziuz/proof_harness`](https://github.com/dionyziuz/proof_harness).

### Local Build

```bash
# Build Palomar Challenge & Solution (root)
lake exe cache get
lake build Challenge Solution

# Build arXiv ancillary Lean core & independent statement checker
cd paper/anc && lake exe cache get && lake build
```

## AI-Assistance Disclosure

Exploratory theorem discovery and initial Lean 4 proof synthesis used the author's human-in-the-loop Lean 4 proving harness (`https://github.com/dionyziuz/proof_harness`) powered by large language models. Every formal proof is machine-checked by the Lean 4 kernel (`v4.35.0-rc2` / Mathlib, zero errors and zero warnings, standard axioms only), and all mathematical statements, informal proofs, literature comparisons, and scope limits were independently audited by the human author.

## License

MIT License — see [LICENSE](LICENSE).
