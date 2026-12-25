module

/-
Copyright (c) 2026 G. Du. All rights reserved.
Released under CC-BY-NC-SA-4.0 as described in the file ../LICENSE.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Challenge Statement for `C_3e` (Unnormalized Sum-Difference Exponent `≤ 393 / 295`)

For any finite set `A` with `|A| ≥ 2` in an additive commutative group, `|A - A| ≤ |A + A| ^ (393 / 295)`,
where `393 / 295 = 4 / 3 - 1 / 885 < 405 / 304 < 4 / 3`.

Defines `IsAdmissible3e` and `C_3e = sInf {C : ℝ | IsAdmissible3e C}` over finite nonempty subsets
of `ℤ`, and states the upper bound `C_3e ≤ 393 / 295` together with `1 ≤ C_3e`.
-/

namespace SumDiffExponent

open scoped Pointwise

/-- `C` is admissible for `C_3e` if `|A - A| ≤ |A + A| ^ C` for every finite nonempty `A ⊆ ℤ`. -/
def IsAdmissible3e (C : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty → ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ C

/-- Constant `C_3e`: the least admissible exponent in the unnormalized sum-difference inequality. -/
noncomputable def C_3e : ℝ :=
  sInf {C : ℝ | IsAdmissible3e C}

/-- For every finite set `A` with `2 ≤ A.card` in an additive commutative group,
`|A - A| ≤ |A + A| ^ (393 / 295)`. -/
theorem sum_diff_upper_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : 2 ≤ A.card) :
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ ((393 : ℝ) / 295) := by
  sorry

/-- Constant `C_3e` satisfies `1 ≤ C_3e ≤ 393 / 295 < 4 / 3`. -/
theorem C_3e_bounds :
    (1 : ℝ) ≤ C_3e ∧ C_3e ≤ (393 : ℝ) / 295 ∧ C_3e < (4 : ℝ) / 3 := by
  sorry

end SumDiffExponent
