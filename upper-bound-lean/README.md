# An Upper Bound for the Sum-Difference Exponent (`C_3e`)

We prove in Lean 4 that for every finite set $A$ with $|A| \ge 2$ in an additive commutative group,

$$|A - A| \le |A + A|^{393/295},$$

and that the unnormalized single-set sum-difference exponent $C_{3e}$ ([`teorth/optimizationproblems` entry `3e`](https://teorth.github.io/optimizationproblems/constants/3e.html)) satisfies

$$1 \le C_{3e} \le \frac{393}{295} = \frac{4}{3} - \frac{1}{885} \approx 1.33220339 < \frac{4}{3}.$$

## Background and Prior Bounds

For a finite nonempty subset $A \subset \mathbb{Z}$, $C_{3e}$ is the least exponent $C$ such that $|A - A| \le |A + A|^C$ for all finite nonempty $A \subset \mathbb{Z}$.

Prior upper bounds on $C_{3e}$ (snapshot as of 2026-12-25):

- **G. A. Freiman & V. P. Pigarev (1973)** (*The relation between the invariants $R$ and $T$*, Kalinin. Gos. Univ., Moscow, 1973, pp. 172–174; also discussed in **K. Gyarmati, F. Hennecart & I. Z. Ruzsa (2007)**, [doi:10.7169/facm/1229618749](https://doi.org/10.7169/facm/1229618749)) established $|A - A| \le |A + A|^{4/3}$.
- **T. Hoogendijk (2026)** ([`PALOMAR-2026-12-24-000129`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000129&version=1), [`TomaszHoogendijk/palomar-proofs@ce8c811`](https://github.com/TomaszHoogendijk/palomar-proofs/tree/ce8c8119bfcea45edc41279cbd006ebbaaf65cf3/freiman-pigarev-palomar), Apache-2.0) improved the upper bound to $4/3 - 1/912 = 405/304 \approx 1.33223684$ using a single-collision difference-graph entropy argument combined with a symmetrized translated-square entropy inequality giving coefficient $13/6$ on $I(U, V; Z)$. This work improves on that bound by $1/885 - 1/912 = 27/807120 \approx 3.35 \times 10^{-5}$.

## Method: Asymmetric Translated-Square Entropy Bound

Following Hoogendijk's single-collision difference-graph framework, we select one ordered pair $(u, v) \in A \times A$ per difference in $A - A$ (so $u - v$ uniquely determines $(u, v)$), form the 6-tuple $(b, c, d, e, a, z)$ with $b + e = c + d$, and obtain a random sum $B = c + a$ and shift $p = b - c$ with $B + p \in A + A$, bounded mutual information $\eta = I(B; p)$, and a lower bound on $H(p)$.

Resampling $(U, V)$ from the uniform distribution on the difference graph given $U + V = B$ independently of $Z = p$, we construct the $2 \times 2$ conditionally independent square $(a, b, d, e, c)$ by duplicating $U$ given $(V, Z)$ and then duplicating $V$ given $(a, b, Z)$. Without symmetrizing the $(a, b) \leftrightarrow (d, e)$ roles, combining the two exact conditional-independence identities with 21 elementary Shannon submodularity inequalities yields

$$6\,H(U, V) + 3\,H(Z) \le 9\,H(U + V + Z) + 15\,I(U; V) + 19\,I(U, V; Z),$$

sharpening the $I(U, V; Z)$ coefficient from $13/6 = 19.5/9$ to $19/9$. Eliminating $\eta$ and $H(p)$ against the collision bounds gives $L \le 197\sigma + 65\theta$, hence $2s \le 590(4s - 3g)$ and $295g \le 393s$, i.e. $|A - A| \le |A + A|^{393/295}$. All steps use only abelian group addition and subtraction (no division by $2$).

## Proof Architecture

The package contains 8 `.lean` files; the proof uses 6 modules (excluding `Challenge.lean` and `AxiomAudit.lean`). `Solution.lean` proves `SumDiffExponent.sum_diff_upper_bound` and `SumDiffExponent.C_3e_bounds` without importing `Challenge.lean`:

- `SumDiffExponent/Entropy.lean`: lightweight finite-support probability distributions `FinDist`, Shannon entropy `H`, subadditivity, the common-function submodularity inequality `common_function_ineq`, and conditional-independence joins `condJoin`.
- `SumDiffExponent/AsymmetricSquare.lean`: constructs the asymmetric $2 \times 2$ conditional square and proves `asymmetric_translated_square`.
- `SumDiffExponent/Collision.lean`: constructs the difference-representative graph (`exists_diff_graph`) and the 6-tuple collision shift distribution (`collision_shift_exists`).
- `SumDiffExponent/Main.lean`: combines conditional resampling with `asymmetric_translated_square` and `collision_shift_exists` to prove `sum_diff_upper_bound_proof`, `isAdmissible_393_div_295`, and `one_le_of_isAdmissible`.
- `SumDiffExponent.lean`: library root re-exporting the 4 submodules.
- `Solution.lean`: proves `SumDiffExponent.sum_diff_upper_bound` and `SumDiffExponent.C_3e_bounds`.
- `AxiomAudit.lean`: prints the axioms of both main theorems (included in `defaultTargets`).

## Scope & Limitations

- `Solution.lean` and its transitively imported proof modules contain no `sorry` or `native_decide`. Both main theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` contains the two intentional Comparator `sorry` placeholders.
- The integer weights for the 21 submodularity inequalities in `AsymmetricSquare.lean` were identified by offline linear programming outside Lean (search scripts are not included); Lean verifies all entropy inequalities and algebraic steps directly.

## Building & Verification

Toolchain: Lean 4.36.0 with Mathlib v4.36.0.

```bash
sha256sum -c SHA256SUMS.txt
lake exe cache get
lake build
lake build AxiomAudit
```

`SHA256SUMS.txt` covers all 14 files in `upper-bound-lean/` other than itself. Comparator configuration is provided in `comparator.json`.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du.

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
