module

import C3eDual.NumericCert
import Mathlib.Data.Fintype.EquivFin

open scoped Pointwise

@[expose] public section

namespace C3eRecord

def HasCard (P : Int → Prop) (n : Nat) : Prop :=
  ∃ f : Fin n → Int, (∀ i j, f i = f j → i = j) ∧ (∀ z, P z ↔ ∃ i, f i = z)

def Sumset (A : Int → Prop) (z : Int) : Prop :=
  ∃ x y, A x ∧ A y ∧ x + y = z

def Diffset (A : Int → Prop) (z : Int) : Prop :=
  ∃ x y, A x ∧ A y ∧ x - y = z

end C3eRecord

private theorem finset_hasCard (S : Finset ℤ) :
    C3eRecord.HasCard (fun z => z ∈ S) S.card := by
  classical
  let e := S.equivFin
  refine ⟨fun i => (e.symm i).val, ?_, ?_⟩
  · intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  · intro z
    constructor
    · intro hz
      exact ⟨e ⟨z, hz⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property

private theorem sumset_iff_mem_add (S : Finset ℤ) (z : ℤ) :
    C3eRecord.Sumset (fun x => x ∈ S) z ↔ z ∈ S + S := by
  simp [C3eRecord.Sumset, Finset.mem_add]

private theorem diffset_iff_mem_sub (S : Finset ℤ) (z : ℤ) :
    C3eRecord.Diffset (fun x => x ∈ S) z ↔ z ∈ S - S := by
  simp [C3eRecord.Diffset, Finset.mem_sub]

private theorem monoid_pow_eq_nat_pow (a b : Nat) :
    (a ^ b : Nat) =
    @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    change a ^ (k + 1) = Nat.pow a (k + 1)
    rw [pow_succ]
    exact congrArg (· * a) ih

private theorem gt_monoid_pow_to_nat_pow {a b e1 e2 : Nat}
    (h : (a ^ e1 : Nat) > (b ^ e2 : Nat)) :
    @GT.gt Nat instLTNat
      (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) a e1)
      (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat)) b e2) := by
  rw [← monoid_pow_eq_nat_pow a e1, ← monoid_pow_eq_nat_pow b e2]
  exact h

namespace PalomarC3e

theorem c3e_world_record :
    ∃ (A : Int → Prop) (nA nDiff nSum : Nat),
      C3eRecord.HasCard A nA ∧ nA ≥ 1 ∧
      C3eRecord.HasCard (C3eRecord.Diffset A) nDiff ∧
      C3eRecord.HasCard (C3eRecord.Sumset A) nSum ∧
      nSum ≥ 2 ∧
      nDiff ^ 1000000000000000000 > nSum ^ 1272558363897332140 := by
  rcases C3eDual.c3e_nat_record with ⟨S, hSne, hSsum2, hpow⟩
  have hpow' := gt_monoid_pow_to_nat_pow hpow
  rw [C3eDual.paramRNum_def, C3eDual.paramRDen_def] at hpow'
  have hA : C3eRecord.HasCard (fun z => z ∈ S) S.card := finset_hasCard S
  have hDiff : C3eRecord.HasCard (C3eRecord.Diffset (fun z => z ∈ S)) (S - S).card := by
    have h := finset_hasCard (S - S)
    have heq : C3eRecord.Diffset (fun z => z ∈ S) = (fun z => z ∈ S - S) :=
      funext fun z => propext (diffset_iff_mem_sub S z)
    rwa [heq]
  have hSum : C3eRecord.HasCard (C3eRecord.Sumset (fun z => z ∈ S)) (S + S).card := by
    have h := finset_hasCard (S + S)
    have heq : C3eRecord.Sumset (fun z => z ∈ S) = (fun z => z ∈ S + S) :=
      funext fun z => propext (sumset_iff_mem_add S z)
    rwa [heq]
  exact ⟨fun z => z ∈ S, S.card, (S - S).card, (S + S).card,
    hA, Finset.card_pos.mpr hSne, hDiff, hSum, hSsum2, hpow'⟩

end PalomarC3e

end
