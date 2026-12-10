module

public import Mathlib

public section

/-!
# Positive Variation, Exponential Repulsion, and Sharp Aho–Sloane Phase Transitions for Erdős Problem #243

This file states the twelve headline theorems of the manuscript
*"Positive Variation, Exponential Repulsion, and Sharp Aho–Sloane Phase Transitions
for Erdős Problem #243"* using **only standard Mathlib primitives** (zero custom definitions).

## Mathematical context and scope
Erdős Problem #243 (Erdős–Graham 1980, p. 64; building on Erdős–Straus 1964) asks whether every
strictly increasing sequence of positive integers `(a_n)_{n ≥ 0}` satisfying
`lim_{n → ∞} a_n / a_{n-1}^2 = 1` and `∑_{n=0}^∞ 1 / a_n ∈ ℚ` must eventually satisfy
Sylvester's recurrence `a_n = a_{n-1}^2 - a_{n-1} + 1`.

**This submission does NOT resolve Erdős Problem #243.** It establishes partial rigidity,
dichotomy, repulsion, collision-density, and sharp floor-shifted series results:
1. **Positive-variation rigidity & multi-harmonic overlap irrationality (Theorems 1.2(a)–(c)):**
   eventual Sylvester rigidity under sublinear positive variation of
   `R_j = ∏_{i < j} a_{N0+i}^2 / a_{N0+i+1}`, an eventually-Sylvester vs. eventually-pairwise-coprime
   dichotomy under linear positive variation, and an irrationality criterion under a multi-harmonic
   one-sided rate with super-`J^{c-1}` prefix-LCM overlap (stated as an implication to eventual
   Sylvester rigidity, which is excluded by those hypotheses: for `c = 0`, `a_{n+1} ≥ a_n^2`
   contradicts the Sylvester step `a_n^2 - a_n + 1 < a_n^2`, while for `c ≥ 1`, an eventual
   Sylvester tail is pairwise coprime so `O_J` eventually stabilizes and `O_J / J^{c-1}` cannot
   have infinite `limsup`).
2. **Zero-density collisions & divisibility irrationality (Theorems 1.3(a)–(b)):** for strictly
   increasing positive-integer sequences with `a_n / a_{n-1}^2 → 1`, asymptotic density zero for
   non-coprime collisions under any rational reciprocal sum, and (requiring no further rate or
   variation hypothesis beyond `a_n / a_{n-1}^2 → 1`) irrationality whenever multiples of a fixed
   integer `d ≥ 2` have positive upper asymptotic density.
3. **Exponential repulsion & infinitely-often lock-in (Theorems 1.4(a)–(c)):** any non-Sylvester
   rational sequence with `a_n / a_{n-1}^2 → 1` satisfies `|a_{n+1} / a_n^2 - 1| > 1 / q^n`
   eventually for every `q > 1`; consequently, within this `a_n / a_{n-1}^2 → 1` growth regime,
   `a_{n+1} = a_n^2` infinitely often forces irrationality, and eventual Sylvester rigidity is
   equivalent to hitting `a_{n+1} = a_n^2 - a_n + 1` or `|a_{n+1} - a_n^2| ≤ C a_n` infinitely
   often.
4. **Aho–Sloane divergence & sharp `[1/2, 3/2)` floor-shift transition (Theorems 1.5(a)–(b)):**
   divergence of the Aho–Sloane excess sum for non-Sylvester rational sequences, and an exact
   characterization showing that `1/2 ≤ c < 3/2` characterizes exactly those real shifts `c` for
   which there exist a doubly-exponential base `α > 1` and cutoff `N0 : ℕ` yielding a rational
   positive-denominator floor-shifted reciprocal tail `∑_{n ≥ N0} 1 / ⌊α^(2^n) + c⌋` (with
   `N0 = 0` automatic for all `c ≥ 0`).

Every sequence theorem includes explicit positivity `(hpos : ∀ n, 0 < a n)`, rationality is
stated directly via real series convergence `∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ)`
(avoiding any `ℚ`-topology ambiguity), and floor-shift theorems use classical `Int.floor` with
explicit `1 ≤ Int.floor (...)` guards (avoiding `Nat.floor` truncation and `1 / 0 = 0` artifacts).
-/

namespace Erdos243

/-- **Theorem 1.2(a) (Sublinear positive variation):**
If `(a_n)` is a strictly increasing sequence of positive integers with `a_n / a_{n-1}^2 → 1` and
rational reciprocal sum, and the inverse product ratio `R_j = ∏_{i < j} a_{N0+i}^2 / a_{N0+i+1}`
has `liminf_{n → ∞} V_n^+ / n = 0` (where `V_n^+ = ∑_{k < n} max(0, R_{k+1} - R_k)`), then
`a_n = a_{n-1}^2 - a_{n-1} + 1` for all sufficiently large `n`. -/
theorem eventually_sylvester_of_sublinear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ))
    (N0 : ℕ)
    (hvar : ∀ M : ℕ, ∃ n, M ≤ n ∧ 0 < n ∧
      (M : ℚ) * (∑ k ∈ Finset.range n,
        max 0 ((∏ i ∈ Finset.range (k + 1), ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))) -
               (∏ i ∈ Finset.range k, ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))))) ≤ (n : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

/-- **Theorem 1.2(b) (Linear positive-variation dichotomy):**
If `liminf_{n → ∞} V_n^+ / n < ∞` under the hypotheses of Erdős #243, then either
`a_n = a_{n-1}^2 - a_{n-1} + 1` for all sufficiently large `n`, or there exists `M` such that
the tail `(a_{N0 + j})_{j ≥ M}` is pairwise coprime. -/
theorem eventually_sylvester_or_eventually_pairwise_coprime_of_linear_pos_var
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ))
    (N0 : ℕ)
    (hlin : ∃ K : ℚ, ∀ M : ℕ, ∃ n ≥ M,
      ∑ k ∈ Finset.range n,
        max 0 ((∏ i ∈ Finset.range (k + 1), ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ))) -
               (∏ i ∈ Finset.range k, ((a (N0 + i) : ℚ) ^ 2 / (a (N0 + i + 1) : ℚ)))) ≤ K * (n : ℚ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∃ M : ℕ, ∀ j k : ℕ, M ≤ j → j < k → Nat.Coprime (a (N0 + j)) (a (N0 + k))) := by
  sorry

/-- **Theorem 1.2(c) (Multi-harmonic rate with super-`J^{c-1}` prefix-LCM overlap — irrationality criterion):**
For a strictly increasing positive-integer sequence with `a_n / a_{n-1}^2 → 1`, if
`((k + 1) - c) a_{N0+k}^2 ≤ (k + 1) a_{N0+k+1}` for all `k ≥ K0` and the cumulative prefix-LCM
overlap `O_J = ∏_{k < J} gcd(lcm_{i < k} a_{N0+i}, a_{N0+k})` satisfies
`limsup_{J → ∞} O_J / J^{c - 1} = ∞`, then assuming rationality forces eventual Sylvester rigidity.
Because those hypotheses exclude an eventual Sylvester tail (for `c = 0`, `a_{n+1} ≥ a_n^2`
strictly exceeds `a_n^2 - a_n + 1` once `a_n > 1`; for `c ≥ 1`, an eventual Sylvester tail is
pairwise coprime and the finitely many primes in the prefix before that tail can each contribute at
most once, so `O_J` stabilizes and `limsup O_J / J^{c-1} = ∞` fails), this implication functions as
an irrationality criterion ruling out `∑ 1 / a_n ∈ ℚ`. -/
theorem eventually_sylvester_of_multi_harmonic_rate_and_superpoly_lcm_overlap
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ))
    (N0 c K0 : ℕ)
    (hrate : ∀ k ≥ K0, ((k + 1 : ℤ) - (c : ℤ)) * (a (N0 + k) : ℤ) ^ 2 ≤
      (k + 1 : ℤ) * (a (N0 + k + 1) : ℤ))
    (hsuper : ∀ M : ℕ, ∃ J : ℕ, M ≤ J ∧ 0 < J ∧
      (M : ℚ) * (J : ℚ) ^ c ≤
        ((∏ k ∈ Finset.range J,
          Nat.gcd ((Finset.range k).lcm (fun i => a (N0 + i))) (a (N0 + k)) : ℕ) : ℚ) * (J : ℚ)) :
    ∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  sorry

/-- **Theorem 1.3(a) (Zero asymptotic density of non-coprime collisions within the `a_n / a_{n-1}^2 → 1` regime):**
For a strictly increasing sequence `(a_n)` of positive integers with `a_n / a_{n-1}^2 → 1` and
rational reciprocal sum, the set of collision indices
`{k : ∃ i < k, gcd(a_{N0+i}, a_{N0+k}) > 1}` has asymptotic density `0`
(for every `D ≥ 1`, eventually `D * |C ∩ [0, j)| < j`). -/
theorem zero_density_collisions_of_rational_sum
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ))
    (N0 D : ℕ) (hD : 1 ≤ D) :
    ∀ᶠ j in Filter.atTop,
      D * ((Finset.range j).filter
        (fun k => ∃ i < k, ¬ Nat.Coprime (a (N0 + i)) (a (N0 + k)))).card < j := by
  sorry

/-- **Theorem 1.3(b) (Divisibility irrationality within the `a_n / a_{n-1}^2 → 1` regime):**
For a strictly increasing sequence `(a_n)` of positive integers with `a_n / a_{n-1}^2 → 1`, if there
exists an integer `d ≥ 2` such that `{k : d ∣ a_k}` has positive upper asymptotic density (bounded
below by `1 / D`), then `∑_{n=0}^∞ 1 / a_n ∉ ℚ` (requiring no further rate or variation assumption
beyond the Erdős #243 growth limit). -/
theorem irrational_of_pos_upper_density_dvd
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (d D : ℕ) (hd : 2 ≤ d) (hD : 1 ≤ D)
    (hdens : ∀ M : ℕ, ∃ j ≥ M, j ≤ D * ((Finset.range j).filter (fun k => d ∣ a k)).card) :
    ¬ ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ) := by
  sorry

/-- **Theorem 1.4(a) (Exponential repulsion dichotomy):**
If `(a_n)` satisfies the hypotheses of Erdős #243, then either `a_n = a_{n-1}^2 - a_{n-1} + 1`
eventually, or for every rational `q > 1`, `|a_{n+1} / a_n^2 - 1| > 1 / q^n` eventually. -/
theorem eventually_sylvester_or_exp_repulsion
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
    (∀ q : ℚ, 1 < q → ∀ᶠ n in Filter.atTop,
      (1 : ℚ) / q ^ n < |(a (n + 1) : ℚ) / (a n : ℚ) ^ 2 - 1|) := by
  sorry

/-- **Theorem 1.4(b) (Exact-square irrationality within the `a_n / a_{n-1}^2 → 1` regime):**
For a strictly increasing sequence `(a_n)` of positive integers with `a_n / a_{n-1}^2 → 1`, if
`a_{n+1} = a_n^2` for infinitely many `n`, then `∑_{n=0}^∞ 1 / a_n ∉ ℚ`. -/
theorem irrational_of_exact_sq_io
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsq : ∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2) :
    ¬ ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ) := by
  sorry

/-- **Theorem 1.4(c), (1) ↔ (2) (Infinitely-often Sylvester step lock-in):**
Under the hypotheses of Erdős #243, eventual Sylvester rigidity is equivalent to hitting
`a_{n+1} = a_n^2 - a_n + 1` infinitely often. -/
theorem eventually_sylvester_iff_sylvester_step_io
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∀ N : ℕ, ∃ n ≥ N, a (n + 1) = a n ^ 2 - a n + 1) := by
  sorry

/-- **Theorem 1.4(c), (1) ↔ (3) (Infinitely-often linear-defect lock-in):**
Under the hypotheses of Erdős #243, eventual Sylvester rigidity is equivalent to staying within
a linear multiple `C * a_n` of `a_n^2` infinitely often. -/
theorem eventually_sylvester_iff_linear_defect_io
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ)) :
    (∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔
    (∃ C : ℚ, ∀ N : ℕ, ∃ n ≥ N, |(a (n + 1) : ℚ) - (a n : ℚ) ^ 2| ≤ C * (a n : ℚ)) := by
  sorry

/-- **Theorem 1.5(a) (Aho–Sloane excess divergence dichotomy):**
Under the hypotheses of Erdős #243, the Aho–Sloane base `α = exp(lim_{n → ∞} 2^{-n} log a_n) > 1`
exists (and is uniquely determined by the limit), and for every `N0 : ℕ`, either
`a_n = a_{n-1}^2 - a_{n-1} + 1` eventually or `∑_{k=0}^{j-1} log(a_{N0+k} / α^{2^{N0+k}}) → +∞`. -/
theorem eventually_sylvester_or_aho_excess_sum_tendsto_atTop
    (a : ℕ → ℕ) (ha : StrictMono a) (hpos : ∀ n, 0 < a n)
    (htend : Filter.Tendsto (fun n => (a n : ℝ) / (a (n - 1) : ℝ) ^ 2) Filter.atTop (nhds 1))
    (hsum : ∃ r : ℚ, HasSum (fun n => (1 : ℝ) / (a n : ℝ)) (r : ℝ))
    (N0 : ℕ) :
    ∃ α : ℝ, 1 < α ∧
      Filter.Tendsto (fun n => Real.log (a n : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds (Real.log α)) ∧
      ((∀ᶠ n in Filter.atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ∨
        Filter.Tendsto
          (fun j => ∑ k ∈ Finset.range j, Real.log ((a (N0 + k) : ℝ) / α ^ (2 ^ (N0 + k))))
          Filter.atTop Filter.atTop) := by
  sorry

/-- **Theorem 1.5(b) (Sharp `[1/2, 3/2)` floor-shift phase transition, positive-denominator tails):**
For any real constant `c : ℝ`, there exist `α > 1` and `N0 : ℕ` such that every denominator
`⌊α^(2^(N0 + k)) + c⌋ ≥ 1` and `∑_{k=0}^∞ 1 / ⌊α^(2^(N0 + k)) + c⌋ ∈ ℚ` if and only if
`1/2 ≤ c < 3/2`. -/
theorem exists_rational_tail_intFloor_add_const_iff (c : ℝ) :
    (∃ (α : ℝ) (N0 : ℕ), 1 < α ∧
      (∀ k : ℕ, (1 : ℤ) ≤ Int.floor (α ^ (2 ^ (N0 + k)) + c)) ∧
      ∃ r : ℚ, HasSum (fun k : ℕ =>
        (1 : ℝ) / ((Int.floor (α ^ (2 ^ (N0 + k)) + c) : ℤ) : ℝ)) (r : ℝ)) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  sorry

/-- **Theorem 1.5(b) (Sharp `[1/2, 3/2)` phase transition from `n = 0` for all `c ≥ 0`):**
For any `c ≥ 0` (where `⌊α^(2^n) + c⌋ ≥ 1` automatically for every `α > 1` and `n ≥ 0`), there
exists `α > 1` with `∑_{n=0}^∞ 1 / ⌊α^(2^n) + c⌋ ∈ ℚ` if and only if `1/2 ≤ c < 3/2`.
In particular, `∑_{n=0}^∞ 1 / ⌊α^(2^n)⌋ ∉ ℚ` for every `α > 1`. -/
theorem exists_rational_intFloor_add_const_iff_nonneg (c : ℝ) (hc0 : 0 ≤ c) :
    (∃ α : ℝ, 1 < α ∧
      ∃ r : ℚ, HasSum (fun n : ℕ =>
        (1 : ℝ) / ((Int.floor (α ^ (2 ^ n) + c) : ℤ) : ℝ)) (r : ℝ)) ↔
    1 / 2 ≤ c ∧ c < 3 / 2 := by
  sorry

end Erdos243
