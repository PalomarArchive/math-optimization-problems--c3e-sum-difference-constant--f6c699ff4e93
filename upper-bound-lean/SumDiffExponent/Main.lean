module

public import SumDiffExponent.AsymmetricSquare
public import SumDiffExponent.Collision
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum


namespace SumDiffExponent

open scoped Pointwise
open FinDist

private lemma card_graph_mul_le_sum_sq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (Γ : Finset (G × G))
    (hΓA : ∀ p ∈ Γ, p.1 ∈ A ∧ p.2 ∈ A)
    (hΓdec : ∀ p ∈ Γ, ∀ q ∈ Γ, p.1 - p.2 = q.1 - q.2 → p = q) :
    Γ.card * A.card ≤ (A + A).card * (A + A).card := by
  have hmaps : Set.MapsTo (fun x : (G × G) × G => (x.1.1 + x.2, x.1.2 + x.2))
      ((Γ ×ˢ A : Finset ((G × G) × G)) : Set ((G × G) × G))
      (((A + A) ×ˢ (A + A) : Finset (G × G)) : Set (G × G)) := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_product] at hx ⊢
    exact ⟨Finset.add_mem_add (hΓA x.1 hx.1).1 hx.2, Finset.add_mem_add (hΓA x.1 hx.1).2 hx.2⟩
  have hinj : Set.InjOn (fun x : (G × G) × G => (x.1.1 + x.2, x.1.2 + x.2))
      ((Γ ×ˢ A : Finset ((G × G) × G)) : Set ((G × G) × G)) := by
    intro x hx y hy heq
    simp only [Finset.mem_coe, Finset.mem_product] at hx hy
    have h1 : x.1.1 + x.2 = y.1.1 + y.2 := congrArg Prod.fst heq
    have h2 : x.1.2 + x.2 = y.1.2 + y.2 := congrArg Prod.snd heq
    have hdiff : x.1.1 - x.1.2 = y.1.1 - y.1.2 := by
      have := congrArg₂ (· - ·) h1 h2
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    have hp : x.1 = y.1 := hΓdec x.1 hx.1 y.1 hy.1 hdiff
    have hw : x.2 = y.2 := by rw [hp] at h1; exact add_left_cancel h1
    exact Prod.ext hp hw
  have hcard := Finset.card_le_card_of_injOn
    (fun x : (G × G) × G => (x.1.1 + x.2, x.1.2 + x.2)) hmaps hinj
  simpa only [Finset.card_product] using hcard

public theorem sum_diff_upper_bound_proof {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : 2 ≤ A.card) :
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ ((393 : ℝ) / 295) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨Γ, hΓne, hΓcard, hΓA, hΓdec⟩ := exists_diff_graph A hAne
  let μ_cd := FinDist.uniform Γ hΓne
  let L := Real.log (A.card : ℝ)
  let g := Real.log (Γ.card : ℝ)
  let s := Real.log ((A + A).card : ℝ)
  let Hc := (μ_cd.map Prod.fst).H
  let Hd := (μ_cd.map Prod.snd).H
  let u := L - Hc
  let v := L - Hd
  let i := Hc + Hd - g
  let σ := 2 * L - g
  let θ := 2 * s - L - g
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hΓpos : (0 : ℝ) < (Γ.card : ℝ) := Nat.cast_pos.mpr hΓne.card_pos
  have hAAne : (A + A).Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    exact ⟨x + x, Finset.add_mem_add hx hx⟩
  have hAApos : (0 : ℝ) < ((A + A).card : ℝ) := Nat.cast_pos.mpr hAAne.card_pos
  have hu : 0 ≤ u := by
    have : Hc ≤ L := entropy_map_le_log_card μ_cd Prod.fst (fun p hp => (hΓA p (by rwa [uniform_support] at hp)).1)
    linarith
  have hv : 0 ≤ v := by
    have : Hd ≤ L := entropy_map_le_log_card μ_cd Prod.snd (fun p hp => (hΓA p (by rwa [uniform_support] at hp)).2)
    linarith
  have hi : 0 ≤ i := by
    have hsub : μ_cd.H ≤ Hc + Hd := by
      have h := entropy_subadd μ_cd Prod.fst Prod.snd id (fun _ _ _ _ h1 h2 => Prod.ext h1 h2)
      rwa [map_id] at h
    have hH : μ_cd.H = g := entropy_uniform Γ hΓne
    linarith
  have hi_le_σ : i ≤ σ := by dsimp only [u, v, i, σ]; linarith
  have hσ : 0 ≤ σ := by linarith
  have hθ : 0 ≤ θ := by
    have hcard := card_graph_mul_le_sum_sq A Γ hΓA hΓdec
    have hcast : (Γ.card : ℝ) * (A.card : ℝ) ≤ ((A + A).card : ℝ) * ((A + A).card : ℝ) := by
      exact_mod_cast hcard
    have hlog := Real.log_le_log (mul_pos hΓpos hApos) hcast
    rw [Real.log_mul hΓpos.ne' hApos.ne', Real.log_mul hAApos.ne' hAApos.ne'] at hlog
    dsimp only [θ, L, g, s]; linarith
  obtain ⟨μ_Bp, hBp_fst, hBp_sum, hη_bound, hHp_bound⟩ :=
    collision_shift_exists A Γ hΓne hΓA hΓdec
  let J : FinDist ((G × G) × (G × G)) :=
    condJoin μ_cd μ_Bp (fun x => x.1 + x.2) Prod.fst hBp_fst.symm
  let proj : (G × G) × (G × G) → G × G × G := fun q => (q.1.1, q.1.2, q.2.2)
  let μ_UVZ : FinDist (G × G × G) := J.map proj
  have hJ_ent : J.H = μ_cd.H + μ_Bp.H - (μ_Bp.map Prod.fst).H := by
    have h := condJoin_entropy μ_cd μ_Bp (fun x => x.1 + x.2) Prod.fst hBp_fst.symm
    have hH : (μ_Bp.map Prod.fst).H = (μ_cd.map (fun x => x.1 + x.2)).H :=
      congrArg FinDist.H hBp_fst
    linarith only [h, hH]
  have hUVZ_ent : μ_UVZ.H = J.H := by
    have h := entropy_map_eq_of_equiv J proj id
      (fun p hp q hq heq => by
        rw [condJoin_mem_support] at hp hq
        rcases p with ⟨⟨u₁, v₁⟩, ⟨B₁, z₁⟩⟩; rcases q with ⟨⟨u₂, v₂⟩, ⟨B₂, z₂⟩⟩
        have hB1 : u₁ + v₁ = B₁ := hp.2.2; have hB2 : u₂ + v₂ = B₂ := hq.2.2
        simp only [proj, Prod.mk.injEq] at heq
        rcases heq with ⟨hu', hv', hz'⟩
        subst hu' hv' hz' hB1 hB2; rfl)
      (fun _ _ _ _ h => congrArg proj h)
    rwa [map_id] at h
  have hUVZ_UV : μ_UVZ.map (fun x => (x.1, x.2.1)) = μ_cd := by
    dsimp only [μ_UVZ]; rw [map_comp]
    have : J.map ((fun x : G × G × G => (x.1, x.2.1)) ∘ proj) = J.map Prod.fst := by
      apply FinDist.map_congr; intro q _; rfl
    rw [this, condJoin_fst]
  have hUVZ_U : μ_UVZ.map (fun x => x.1) = μ_cd.map Prod.fst := by
    have : (fun x : G × G × G => x.1) = Prod.fst ∘ (fun x : G × G × G => (x.1, x.2.1)) := rfl
    rw [this, ← map_comp, hUVZ_UV]
  have hUVZ_V : μ_UVZ.map (fun x => x.2.1) = μ_cd.map Prod.snd := by
    have : (fun x : G × G × G => x.2.1) = Prod.snd ∘ (fun x : G × G × G => (x.1, x.2.1)) := rfl
    rw [this, ← map_comp, hUVZ_UV]
  have hUVZ_Z : μ_UVZ.map (fun x => x.2.2) = μ_Bp.map Prod.snd := by
    dsimp only [μ_UVZ]; rw [map_comp]
    have : (fun x : G × G × G => x.2.2) ∘ proj = Prod.snd ∘ Prod.snd := rfl
    rw [this, ← map_comp, condJoin_snd]
  have hUVZ_dec : ∀ x ∈ μ_UVZ.support, ∀ y ∈ μ_UVZ.support,
      x.1 - x.2.1 = y.1 - y.2.1 → x.1 = y.1 ∧ x.2.1 = y.2.1 := by
    intro x hx y hy hdiff
    have hx' : (x.1, x.2.1) ∈ Γ := by
      have : (x.1, x.2.1) ∈ (μ_UVZ.map (fun t => (t.1, t.2.1))).support := by
        rw [map_support]; exact Finset.mem_image_of_mem _ hx
      rwa [hUVZ_UV, uniform_support] at this
    have hy' : (y.1, y.2.1) ∈ Γ := by
      have : (y.1, y.2.1) ∈ (μ_UVZ.map (fun t => (t.1, t.2.1))).support := by
        rw [map_support]; exact Finset.mem_image_of_mem _ hy
      rwa [hUVZ_UV, uniform_support] at this
    have := hΓdec _ hx' _ hy' hdiff
    exact Prod.mk.inj this
  have hUVZ_sum_le : (μ_UVZ.map (fun x => x.1 + x.2.1 + x.2.2)).H ≤ s := by
    apply entropy_map_le_log_card
    intro x hx
    rw [map_support, Finset.mem_image] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [condJoin_mem_support] at hq
    have hqeq : q.1.1 + q.1.2 = q.2.1 := hq.2.2
    dsimp only [proj]
    rw [hqeq]
    exact hBp_sum q.2 hq.2.1
  have hsq := asymmetric_translated_square μ_UVZ hUVZ_dec
  rw [hUVZ_UV, hUVZ_U, hUVZ_V, hUVZ_Z, hUVZ_ent, hJ_ent, entropy_uniform Γ hΓne] at hsq
  let η := (μ_Bp.map Prod.fst).H + (μ_Bp.map Prod.snd).H - μ_Bp.H
  have hsq' : 6 * g + 3 * (μ_Bp.map Prod.snd).H ≤ 9 * s + 15 * i + 19 * η := by
    dsimp only [η, i, Hc, Hd] at *
    linarith only [hsq, hUVZ_sum_le]
  have h2s_eq : 2 * s = 3 * L + θ - σ := by dsimp only [σ, θ]; ring
  have hg_eq : g = 2 * L - σ := by dsimp only [σ]; ring
  have h3L : 3 * L ≤ 279 * σ + 312 * i + 195 * θ - 64 * v - 26 * u := by
    linarith only [hsq', hη_bound, hHp_bound, h2s_eq, hg_eq]
  have hL_le : L ≤ 197 * σ + 65 * θ := by linarith only [h3L, hu, hv, hi_le_σ]
  have h2s_le : 2 * s ≤ 590 * (4 * s - 3 * g) := by
    have h43 : 4 * s - 3 * g = σ + 2 * θ := by dsimp only [σ, θ]; ring
    linarith only [hL_le, h2s_eq, h43, hθ]
  have hlog_bound : Real.log ((A - A).card : ℝ) ≤ ((393 : ℝ) / 295) * Real.log ((A + A).card : ℝ) := by
    have hgs : 295 * g ≤ 393 * s := by linarith only [h2s_le]
    dsimp only [g, s] at hgs
    rw [hΓcard] at hgs
    linarith only [hgs]
  have hAA_card_pos : (0 : ℝ) < ((A - A).card : ℝ) := by rw [← hΓcard]; exact hΓpos
  have hexp := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log hAA_card_pos] at hexp
  have hrpow : Real.exp (((393 : ℝ) / 295) * Real.log ((A + A).card : ℝ)) =
      ((A + A).card : ℝ) ^ ((393 : ℝ) / 295) := by
    rw [Real.rpow_def_of_pos hAApos, mul_comm]
  rwa [hrpow] at hexp

public theorem isAdmissible_393_div_295 (A : Finset ℤ) (hA : A.Nonempty) :
    ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ ((393 : ℝ) / 295) := by
  by_cases h2 : 2 ≤ A.card
  · exact sum_diff_upper_bound_proof A h2
  · have h1 : A.card = 1 := by
      have hpos : 0 < A.card := hA.card_pos
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    have hsub : (({a} : Finset ℤ) - {a}).card = 1 := by
      rw [Finset.singleton_sub_singleton, Finset.card_singleton]
    have hadd : (({a} : Finset ℤ) + {a}).card = 1 := by
      rw [Finset.singleton_add_singleton, Finset.card_singleton]
    rw [hsub, hadd, Nat.cast_one, Real.one_rpow]

public theorem one_le_of_isAdmissible {C : ℝ}
    (hC : ∀ A : Finset ℤ, A.Nonempty → ((A - A).card : ℝ) ≤ ((A + A).card : ℝ) ^ C) :
    (1 : ℝ) ≤ C := by
  let A : Finset ℤ := {0, 1}
  have hAne : A.Nonempty := ⟨0, by simp [A]⟩
  have h := hC A hAne
  have hsub : (A - A).card = 3 := by decide
  have hadd : (A + A).card = 3 := by decide
  rw [hsub, hadd] at h
  have h3 : (1 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  have h1 : ((3 : ℕ) : ℝ) ^ (1 : ℝ) ≤ ((3 : ℕ) : ℝ) ^ C := by simpa only [Real.rpow_one] using h
  exact (Real.rpow_le_rpow_left_iff h3).mp h1

end SumDiffExponent
