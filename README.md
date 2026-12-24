# Lower Bound on the Sum-Difference Constant $C_{3e}$

Lean 4.36.0 formalization establishing the existence of a finite nonempty integer
set $A \subset \mathbb{Z}$ with $|A + A| \ge 2$ and

$$|A - A|^{10^{18}} > |A + A|^{1272558363897332140},$$

which implies $C_{3e} > 1.272558363897332140$ (`teorth/optimizationproblems`
constant `3e`). Adapts the base projected numerical semigroup
$\{71 s + 72 t : s, t \in \langle 4, 5 \rangle\}$ of Carson Olafson
(`PALOMAR-2026-12-02-000008`, $C_{3e} > 1.2725583638973$), extending it with an
$L = 64$ resonant geometric-chain layer; the certified value is higher than that
printed bound by $3.214 \times 10^{-14}$ (smaller than its printed precision of
$10^{-13}$).

## Package Layout

- `lower-bound-lean/` — Lean 4.36.0 + Mathlib v4.36.0 package (`Challenge.lean`,
  `Solution.lean`, `AxiomAudit.lean`, `C3eDual/`, `comparator.json`, and
  `formalization.yaml`).

See [lower-bound-lean/README.md](lower-bound-lean/README.md) for the proof
architecture, build commands, and scope notes.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under CC-BY-NC-SA-4.0 (see [LICENSE](LICENSE)).
