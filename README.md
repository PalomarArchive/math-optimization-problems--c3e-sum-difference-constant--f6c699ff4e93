# Bounds on the Sum-Difference Constant $C_{3e}$

Lean 4.36.0 (`Mathlib v4.36.0`) formalizations of lower and upper bounds on
the unnormalized single-set sum-difference exponent $C_{3e}$
(`teorth/optimizationproblems` constant `3e`):

$$1.272558363897332140 < C_{3e} \le \frac{393}{295} = \frac{4}{3} - \frac{1}{885} \approx 1.33220339.$$

## Package Layout

- [`lower-bound-lean/`](lower-bound-lean/) — Lower bound
  $C_{3e} > 1.272558363897332140$ (`PALOMAR-2026-12-25-000094 v1`; finite set
  $A \subset \mathbb{Z}$ with $|A + A| \ge 2$ and
  $|A - A|^{10^{18}} > |A + A|^{1272558363897332140}$, adapting the projected
  numerical semigroup $\{71 s + 72 t : s, t \in \langle 4, 5 \rangle\}$ of
  Carson Olafson, `PALOMAR-2026-12-02-000008`, with an $L = 64$ resonant
  geometric-chain layer).
- [`upper-bound-lean/`](upper-bound-lean/) — Upper bound
  $|A - A| \le |A + A|^{393/295}$ for every finite set $A$ with $|A| \ge 2$ in
  an additive commutative group, and hence $1 \le C_{3e} \le 393/295 < 4/3$
  (`SumDiffExponent.sum_diff_upper_bound`, `SumDiffExponent.C_3e_bounds`,
  Comparator config `upper-bound-lean/comparator.json`).

See [lower-bound-lean/README.md](lower-bound-lean/README.md) and
[upper-bound-lean/README.md](upper-bound-lean/README.md) for proof
architectures, literature comparisons, build commands, and scope notes.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under CC-BY-NC-SA-4.0 (see [LICENSE](LICENSE)).
