# Lower Bound $C_{3e} > 1.272558363897332140$

Lean 4.36.0 + Mathlib v4.36.0 formalization proving the finite integer-cardinality
inequality

$$\exists\, A \subset \mathbb{Z},\quad |A| \ge 1,\quad |A + A| \ge 2,\quad |A - A|^{10^{18}} > |A + A|^{1272558363897332140},$$

established by `PalomarC3e.c3e_world_record` in `Solution.lean`. Taking positive
real logarithms yields $C_{3e} > 1.272558363897332140$.

## Proof Architecture

1. **Geometric-chain alphabet (`C3eDual/Defs.lean`, `C3eDual/Alphabet.lean`, `C3eDual/Semigroup72.lean`)**:
   Starts from the truncated two-variable numerical semigroup projection
   $M_1 = \{71 s + 72 t : s, t \in \langle 4, 5 \rangle \cap [0, 250]\}$
   with digit cost $w(s, t) = 16081466450610438\, s + 16088727277398987\, t$,
   and chains $L = 64$ copies through the resonant coprime geometric projection
   $x \mapsto \sum_{i=0}^{63} A^{63-i} B^i x_i$ with $A = 14149$, $B = 14184$
   ($B = 197 \cdot 72$, $B - A = 35$, $\gcd(A, B) = 1$).
2. **Two-temperature partition functions and finite counting (`C3eDual/FreimanLattice.lean`, `C3eDual/FiniteCounting.lean`)**:
   Projects finite $N$-fold cost-bounded configurations in a carry-free base
   (Freiman $2$-isomorphism) and reduces the finite existence statement
   `C3eDual.exists_finset_diff_gt_sum_rpow` to the single-coordinate partition
   function inequality $(Z_{\mathrm{sum}}(\beta_S))^R < Z_{\mathrm{diff}}(\beta_D)$.
3. **Sumset partition upper bound (`C3eDual/ZSumBound.lean`)**:
   Certifies an upper bound on $Z_{\mathrm{sum}}(\beta_S)$ via two-term
   Bonferroni inclusion-exclusion (`bonferroni_two_term`) over the $63$
   overlapping adjacent-pair one-directional sum-saving shifts along the
   $64$-step chain, adding back the $\binom{63}{2} = 1953$ pairwise-overlap
   upper bounds.
4. **Difference partition lower bound (`C3eDual/DiffBuckets.lean`, `C3eDual/BucketCert.lean`, `C3eDual/PoincareTail.lean`, `C3eDual/MasterDiffBound.lean`, `C3eDual/Strip*.lean`)**:
   Uses exact residue-mod-72 cost tables, sharded interval strips (`StripCore`,
   `StripA0..A3`, `StripB0..B3`, `StripT0..T2`), pairwise collision bounds on
   length-$2$ to length-$5$ lattice vectors, and a Poincaré tail bound for
   higher-weight lattice vectors in $\ker(\mathrm{geomProj})$.
5. **Fixed-point kernel certification (`C3eDual/NumericHelpers.lean`, `C3eDual/NumericCert.lean`, `Solution.lean`)**:
   Certifies outward-rounded rational exponential, partition-sum, and logarithm
   enclosures in the Lean 4.36.0 kernel, proving `C3eDual.ZSum_rpow_lt_ZDiff_cert`,
   `C3eDual.c3e_finset_record`, `C3eDual.c3e_nat_record`, and bridging to the
   `Init`-only statement `PalomarC3e.c3e_world_record`.

## Verification

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

- `Challenge.lean` uses only Lean core (`Init`) with zero local or Mathlib
  imports and contains the target statement with a `sorry` placeholder for
  Palomar comparator.
- `Solution.lean` does not import `Challenge.lean` and proves
  `PalomarC3e.c3e_world_record` with zero `sorry`.
- `comparator.json` configures Palomar comparator checking between
  `Challenge.lean` and `Solution.lean`.

## Scope and Limitations

- The theorem proves existence of a finite witness set $A \subset \mathbb{Z}$
  satisfying $|A - A|^{10^{18}} > |A + A|^{1272558363897332140}$ rather than
  defining $C_{3e}$ via a real supremum `sSup`.
- The certified exponent is truncated to 18 decimal digits
  ($1272558363897332140 / 10^{18}$), below the unrounded partition-function
  ratio of the $L = 64$ chain.
- Compared with the printed value of `PALOMAR-2026-12-02-000008`
  (Carson Olafson, `carson-olaf/c3e-projected-semigroup-bound@b11c5e3fc54dce67422aff1229b50216c36111f0`,
  $C_{3e} > 1.2725583638973$, which introduces the base projected two-variable
  numerical semigroup $\{71 s + 72 t : s, t \in \langle 4, 5 \rangle\}$), this
  bound is higher by $3.214 \times 10^{-14}$, which is smaller than the prior
  entry's printed precision ($10^{-13}$). This formalization extends that base
  alphabet via an $L = 64$ resonant geometric-chain layer, two-temperature
  counting, sharded residue-mod-72 strip bounds, and a Poincaré tail bound.
  The theorem identifier `PalomarC3e.c3e_world_record` is retained to match
  `comparator.json` and does not by itself claim a record over the unprinted
  precision of earlier constructions.

## AI Assistance

Prepared with AI assistance.

---

## License

Copyright (c) 2026 G. Du. Licensed under CC-BY-NC-SA-4.0 (see [../LICENSE](../LICENSE)).
