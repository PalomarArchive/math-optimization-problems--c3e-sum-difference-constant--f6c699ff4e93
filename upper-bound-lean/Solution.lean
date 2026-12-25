module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import SumDiffExponent
import Mathlib.Tactic.NormNum

@[expose] public section

namespace SumDiffExponent

open scoped Pointwise

def IsAdmissible3e (C : ℝ) : Prop :=
  ∀ A : Finset ℤ, A.Nonempty → ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ C

noncomputable def C_3e : ℝ :=
  sInf {C : ℝ | IsAdmissible3e C}

theorem sum_diff_upper_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : 2 ≤ A.card) :
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ ((393 : ℝ) / 295) :=
  sum_diff_upper_bound_proof A hA

theorem C_3e_bounds :
    (1 : ℝ) ≤ C_3e ∧ C_3e ≤ (393 : ℝ) / 295 ∧ C_3e < (4 : ℝ) / 3 := by
  have hmem : (393 : ℝ) / 295 ∈ {C : ℝ | IsAdmissible3e C} :=
    isAdmissible_393_div_295
  have hne : ({C : ℝ | IsAdmissible3e C} : Set ℝ).Nonempty := ⟨(393 : ℝ) / 295, hmem⟩
  have hbdd : BddBelow {C : ℝ | IsAdmissible3e C} :=
    ⟨1, fun C hC => one_le_of_isAdmissible hC⟩
  have hle : C_3e ≤ (393 : ℝ) / 295 := csInf_le hbdd hmem
  have hge : (1 : ℝ) ≤ C_3e := le_csInf hne (fun C hC => one_le_of_isAdmissible hC)
  have hlt : C_3e < (4 : ℝ) / 3 := lt_of_le_of_lt hle (by norm_num)
  exact ⟨hge, hle, hlt⟩

end SumDiffExponent
