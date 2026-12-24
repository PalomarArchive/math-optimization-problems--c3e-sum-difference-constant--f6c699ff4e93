module

@[expose] public section

/-!
# A finite geometric-chain lower bound for the sum-difference constant `C₃ₑ`

For a finite nonempty set `A ⊂ ℤ`, the unnormalized single-set sum-difference
exponent `C₃ₑ` is the least constant such that `|A - A| ≤ |A + A| ^ C₃ₑ` for
all such `A`, equivalently `C₃ₑ = sup_A log |A - A| / log |A + A|`.

This file states the exact finite integer-cardinality inequality asserting the
existence of a finite nonempty set `A ⊂ ℤ` with `|A + A| ≥ 2` and

  `|A - A| ^ 1000000000000000000 > |A + A| ^ 1272558363897332140`,

which by taking positive real logarithms gives `C₃ₑ > 1.272558363897332140`.

The three concrete predicates (`HasCard`, `Sumset`, `Diffset`) are reproduced
verbatim in `Solution.lean`; no definition is left open for `Solution` to fill.
This file contains the single intentional `sorry` placeholder for Palomar
`comparator`; `Solution.lean` does not import `Challenge`.
-/

namespace C3eRecord

/-- `HasCard P n` states that `{ z : Int | P z }` has exact finite cardinality `n`,
    witnessed by an injective enumeration `f : Fin n → Int` with image `P`. -/
def HasCard (P : Int → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → Int, (∀ i j, f i = f j → i = j) ∧ (∀ z, P z ↔ ∃ i, f i = z)

/-- Sumset `A + A` of an integer predicate `A`. -/
def Sumset (A : Int → Prop) (z : Int) : Prop :=
  ∃ x y, A x ∧ A y ∧ x + y = z

/-- Difference set `A - A` of an integer predicate `A`. -/
def Diffset (A : Int → Prop) (z : Int) : Prop :=
  ∃ x y, A x ∧ A y ∧ x - y = z

end C3eRecord

namespace PalomarC3e

/-- Existence of a finite integer set `A ⊂ ℤ` with `|A| ≥ 1`, `|A + A| ≥ 2`, and
    `|A - A| ^ 10^18 > |A + A| ^ 1272558363897332140`
    (implying `C₃ₑ > 1.272558363897332140`). -/
theorem c3e_world_record :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      C3eRecord.HasCard A nA ∧ nA ≥ 1 ∧
      C3eRecord.HasCard (C3eRecord.Diffset A) nDiff ∧
      C3eRecord.HasCard (C3eRecord.Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 1000000000000000000 > nSum ^ 1272558363897332140 := by
  sorry

end PalomarC3e

end
