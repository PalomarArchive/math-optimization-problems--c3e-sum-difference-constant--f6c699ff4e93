module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp


namespace SumDiffExponent

open scoped BigOperators

public structure FinDist (α : Type*) [DecidableEq α] where
  support : Finset α
  prob : α → ℝ
  prob_pos : ∀ x ∈ support, 0 < prob x
  prob_zero : ∀ x ∉ support, prob x = 0
  sum_prob : ∑ x ∈ support, prob x = 1

namespace FinDist

variable {α β γ δ ε : Type*}
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq ε]

public theorem prob_nonneg (μ : FinDist α) (x : α) : 0 ≤ μ.prob x := by
  by_cases hx : x ∈ μ.support
  · exact (μ.prob_pos x hx).le
  · rw [μ.prob_zero x hx]

public theorem mem_support_iff (μ : FinDist α) (x : α) : x ∈ μ.support ↔ 0 < μ.prob x := by
  constructor
  · exact μ.prob_pos x
  · intro h
    by_contra hx
    rw [μ.prob_zero x hx] at h
    exact lt_irrefl 0 h

public theorem ext {μ ν : FinDist α} (h : ∀ x, μ.prob x = ν.prob x) : μ = ν := by
  have hsupp : μ.support = ν.support := by
    ext x
    rw [μ.mem_support_iff, ν.mem_support_iff, h x]
  cases μ
  cases ν
  simp only [mk.injEq]
  exact ⟨hsupp, funext h⟩

public theorem prob_le_one (μ : FinDist α) (x : α) : μ.prob x ≤ 1 := by
  by_cases hx : x ∈ μ.support
  · calc μ.prob x ≤ ∑ y ∈ μ.support, μ.prob y :=
          Finset.single_le_sum (fun y _ => μ.prob_nonneg y) hx
      _ = 1 := μ.sum_prob
  · rw [μ.prob_zero x hx]; norm_num

public theorem support_nonempty (μ : FinDist α) : μ.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hs := μ.sum_prob
  rw [h, Finset.sum_empty] at hs
  linarith

public noncomputable def uniform (S : Finset α) (hS : S.Nonempty) : FinDist α where
  support := S
  prob x := if x ∈ S then (S.card : ℝ)⁻¹ else 0
  prob_pos x hx := by
    simp only [hx, ↓reduceIte, inv_pos]
    exact Nat.cast_pos.mpr hS.card_pos
  prob_zero x hx := by simp only [hx, ↓reduceIte]
  sum_prob := by
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    calc ∑ x ∈ S, (if x ∈ S then (S.card : ℝ)⁻¹ else 0)
        = ∑ _x ∈ S, (S.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl (fun x hx => by simp [hx])
      _ = (S.card : ℝ) * (S.card : ℝ)⁻¹ := by simp
      _ = 1 := mul_inv_cancel₀ hcard

public theorem uniform_support (S : Finset α) (hS : S.Nonempty) :
    (uniform S hS).support = S := by rfl

public noncomputable def map (μ : FinDist α) (f : α → β) : FinDist β where
  support := μ.support.image f
  prob y := ∑ x ∈ μ.support.filter (fun x => f x = y), μ.prob x
  prob_pos y hy := by
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Finset.sum_pos' (fun z _ => μ.prob_nonneg z)
      ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, μ.prob_pos x hx⟩
  prob_zero y hy := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_filter] at hx
    exfalso
    exact hy (Finset.mem_image.mpr ⟨x, hx.1, hx.2⟩)
  sum_prob := by
    rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx)]
    exact μ.sum_prob

public theorem map_support (μ : FinDist α) (f : α → β) :
    (μ.map f).support = μ.support.image f := by rfl

public theorem map_prob (μ : FinDist α) (f : α → β) (y : β) :
    (μ.map f).prob y = ∑ x ∈ μ.support.filter (fun x => f x = y), μ.prob x := by rfl

public theorem map_id (μ : FinDist α) : μ.map id = μ := by
  apply FinDist.ext
  intro x
  rw [map_prob]
  by_cases hx : x ∈ μ.support
  · have hf : μ.support.filter (fun z => id z = x) = {x} := by
      ext z; simp only [Finset.mem_filter, id_eq, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
    rw [hf, Finset.sum_singleton]
  · have hf : μ.support.filter (fun z => id z = x) = ∅ := by
      ext z; simp only [Finset.mem_filter, id_eq, Finset.notMem_empty, iff_false]
      rintro ⟨hz, rfl⟩; exact hx hz
    rw [hf, Finset.sum_empty, μ.prob_zero x hx]

public theorem map_comp (μ : FinDist α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply FinDist.ext
  intro z
  rw [map_prob, map_prob, map_support]
  simp only [map_prob]
  have h1 : ∑ y ∈ (μ.support.image f).filter (fun y => g y = z),
      ∑ x ∈ μ.support.filter (fun x => f x = y), μ.prob x
      = ∑ x ∈ μ.support.filter (fun x => g (f x) = z), μ.prob x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := (μ.support.image f).filter (fun y => g y = z))
      (s := μ.support.filter (fun x => g (f x) = z))]
    · apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mem_filter] at hy
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact ⟨⟨h.1, by rw [h.2]; exact hy.2⟩, h.2⟩
      · intro h; exact ⟨h.1.1, h.2⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_image_of_mem f hx.1, hx.2⟩
  exact h1

public theorem map_congr {μ : FinDist α} {f g : α → β}
    (h : ∀ x ∈ μ.support, f x = g x) : μ.map f = μ.map g := by
  apply FinDist.ext
  intro y
  rw [map_prob, map_prob]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, rfl⟩; exact ⟨hx, (h x hx).symm⟩
  · rintro ⟨hx, rfl⟩; exact ⟨hx, h x hx⟩

public noncomputable def H (μ : FinDist α) : ℝ :=
  - ∑ x ∈ μ.support, μ.prob x * Real.log (μ.prob x)

public theorem entropy_nonneg (μ : FinDist α) : 0 ≤ μ.H := by
  unfold H
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro x hx
  have hp : 0 < μ.prob x := μ.prob_pos x hx
  have hle : μ.prob x ≤ 1 := μ.prob_le_one x
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le hle)

public theorem entropy_map_eq_sum (μ : FinDist α) (f : α → β) :
    (μ.map f).H = - ∑ x ∈ μ.support, μ.prob x * Real.log ((μ.map f).prob (f x)) := by
  unfold H
  congr 1
  rw [map_support, ← Finset.sum_fiberwise_of_maps_to (g := f)
    (fun x hx => Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y _
  have h1 : ∑ x ∈ μ.support.filter (fun x => f x = y),
      μ.prob x * Real.log ((μ.map f).prob (f x))
      = (∑ x ∈ μ.support.filter (fun x => f x = y), μ.prob x) *
        Real.log ((μ.map f).prob y) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [h1, map_prob]

public theorem entropy_le_log_card (μ : FinDist α) {S : Finset α} (hS : μ.support ⊆ S) :
    μ.H ≤ Real.log (S.card : ℝ) := by
  have hne : S.Nonempty := μ.support_nonempty.mono hS
  have hScard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have h1 : μ.H - Real.log (S.card : ℝ) =
      ∑ x ∈ μ.support, μ.prob x * Real.log (1 / ((S.card : ℝ) * μ.prob x)) := by
    unfold H
    calc - ∑ x ∈ μ.support, μ.prob x * Real.log (μ.prob x) - Real.log (S.card : ℝ)
        = - ∑ x ∈ μ.support, μ.prob x * Real.log (μ.prob x)
          - (∑ x ∈ μ.support, μ.prob x) * Real.log (S.card : ℝ) := by rw [μ.sum_prob, one_mul]
      _ = ∑ x ∈ μ.support, (-(μ.prob x * Real.log (μ.prob x)) -
            μ.prob x * Real.log (S.card : ℝ)) := by
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ x ∈ μ.support, μ.prob x * Real.log (1 / ((S.card : ℝ) * μ.prob x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hp : 0 < μ.prob x := μ.prob_pos x hx
          rw [one_div, Real.log_inv, Real.log_mul hScard_pos.ne' hp.ne']
          ring
  have h2 : ∑ x ∈ μ.support, μ.prob x * Real.log (1 / ((S.card : ℝ) * μ.prob x)) ≤
      ∑ x ∈ μ.support, μ.prob x * (1 / ((S.card : ℝ) * μ.prob x) - 1) := by
    apply Finset.sum_le_sum
    intro x hx
    have hp : 0 < μ.prob x := μ.prob_pos x hx
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by positivity)) hp.le
  have h3 : ∑ x ∈ μ.support, μ.prob x * (1 / ((S.card : ℝ) * μ.prob x) - 1) =
      (μ.support.card : ℝ) / (S.card : ℝ) - 1 := by
    calc ∑ x ∈ μ.support, μ.prob x * (1 / ((S.card : ℝ) * μ.prob x) - 1)
        = ∑ x ∈ μ.support, ((S.card : ℝ)⁻¹ - μ.prob x) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hp : μ.prob x ≠ 0 := (μ.prob_pos x hx).ne'
          field_simp [hp, hScard_pos.ne']
      _ = (∑ _x ∈ μ.support, (S.card : ℝ)⁻¹) - ∑ x ∈ μ.support, μ.prob x :=
          Finset.sum_sub_distrib _ _
      _ = (μ.support.card : ℝ) / (S.card : ℝ) - 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, μ.sum_prob, div_eq_mul_inv]
  have h4 : (μ.support.card : ℝ) / (S.card : ℝ) ≤ 1 := by
    rw [div_le_one hScard_pos]
    exact_mod_cast Finset.card_le_card hS
  linarith

public theorem entropy_map_le_log_card (μ : FinDist α) (f : α → β) {S : Finset β}
    (hS : ∀ x ∈ μ.support, f x ∈ S) : (μ.map f).H ≤ Real.log (S.card : ℝ) := by
  apply entropy_le_log_card
  intro y hy
  rw [map_support, Finset.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hS x hx

public theorem entropy_uniform (S : Finset α) (hS : S.Nonempty) :
    (uniform S hS).H = Real.log (S.card : ℝ) := by
  unfold H uniform
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  calc - ∑ x ∈ S, (if x ∈ S then (S.card : ℝ)⁻¹ else 0) *
          Real.log (if x ∈ S then (S.card : ℝ)⁻¹ else 0)
      = - ∑ _x ∈ S, (S.card : ℝ)⁻¹ * Real.log (S.card : ℝ)⁻¹ := by
        congr 1
        apply Finset.sum_congr rfl
        intro x hx; simp [hx]
    _ = - ((S.card : ℝ) * ((S.card : ℝ)⁻¹ * (- Real.log (S.card : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.log_inv]
    _ = Real.log (S.card : ℝ) := by field_simp [hcard]

public theorem entropy_map_le_of_factors (μ : FinDist α) (f : α → β) (k : α → γ)
    (hfk : ∀ x ∈ μ.support, ∀ y ∈ μ.support, f x = f y → k x = k y) :
    (μ.map k).H ≤ (μ.map f).H := by
  rw [entropy_map_eq_sum, entropy_map_eq_sum]
  rw [neg_le_neg_iff]
  apply Finset.sum_le_sum
  intro x hx
  have hpf : 0 < (μ.map f).prob (f x) :=
    (μ.map f).prob_pos (f x) (Finset.mem_image_of_mem f hx)
  have hle : (μ.map f).prob (f x) ≤ (μ.map k).prob (k x) := by
    rw [map_prob, map_prob]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hfk z hz.1 x hx hz.2⟩
    · intro z _ _; exact μ.prob_nonneg z
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hpf hle) (μ.prob_pos x hx).le

public theorem entropy_map_eq_of_equiv (μ : FinDist α) (f : α → β) (g : α → γ)
    (hfg : ∀ x ∈ μ.support, ∀ y ∈ μ.support, f x = f y → g x = g y)
    (hgf : ∀ x ∈ μ.support, ∀ y ∈ μ.support, g x = g y → f x = f y) :
    (μ.map f).H = (μ.map g).H :=
  le_antisymm (entropy_map_le_of_factors μ g f hgf) (entropy_map_le_of_factors μ f g hfg)

public theorem entropy_submod_common (μ : FinDist α) (f : α → β) (g : α → γ) (c : α → δ)
    (hcf : ∀ x ∈ μ.support, ∀ y ∈ μ.support, f x = f y → c x = c y)
    (hcg : ∀ x ∈ μ.support, ∀ y ∈ μ.support, g x = g y → c x = c y) :
    (μ.map c).H + (μ.map (fun x => (f x, g x))).H ≤ (μ.map f).H + (μ.map g).H := by
  let fg : α → β × γ := fun x => (f x, g x)
  have hdiff : ((μ.map c).H + (μ.map fg).H) - ((μ.map f).H + (μ.map g).H) =
      ∑ x ∈ μ.support, μ.prob x *
        Real.log (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
                  ((μ.map c).prob (c x) * (μ.map fg).prob (fg x))) := by
    rw [entropy_map_eq_sum μ c, entropy_map_eq_sum μ fg,
        entropy_map_eq_sum μ f, entropy_map_eq_sum μ g]
    have hsum :
        (- ∑ x ∈ μ.support, μ.prob x * Real.log ((μ.map c).prob (c x)) +
         - ∑ x ∈ μ.support, μ.prob x * Real.log ((μ.map fg).prob (fg x))) -
        (- ∑ x ∈ μ.support, μ.prob x * Real.log ((μ.map f).prob (f x)) +
         - ∑ x ∈ μ.support, μ.prob x * Real.log ((μ.map g).prob (g x))) =
        ∑ x ∈ μ.support, μ.prob x *
          (Real.log ((μ.map f).prob (f x)) + Real.log ((μ.map g).prob (g x)) -
           Real.log ((μ.map c).prob (c x)) - Real.log ((μ.map fg).prob (fg x))) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x _; ring
    rw [hsum]
    apply Finset.sum_congr rfl
    intro x hx
    have hpf : 0 < (μ.map f).prob (f x) := (μ.map f).prob_pos _ (Finset.mem_image_of_mem f hx)
    have hpg : 0 < (μ.map g).prob (g x) := (μ.map g).prob_pos _ (Finset.mem_image_of_mem g hx)
    have hpc : 0 < (μ.map c).prob (c x) := (μ.map c).prob_pos _ (Finset.mem_image_of_mem c hx)
    have hpfg : 0 < (μ.map fg).prob (fg x) := (μ.map fg).prob_pos _ (Finset.mem_image_of_mem fg hx)
    rw [Real.log_div (mul_pos hpf hpg).ne' (mul_pos hpc hpfg).ne',
        Real.log_mul hpf.ne' hpg.ne', Real.log_mul hpc.ne' hpfg.ne']
    ring
  have hjensen :
      ∑ x ∈ μ.support, μ.prob x *
        Real.log (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
                  ((μ.map c).prob (c x) * (μ.map fg).prob (fg x))) ≤
      ∑ x ∈ μ.support, μ.prob x *
        (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
         ((μ.map c).prob (c x) * (μ.map fg).prob (fg x)) - 1) := by
    apply Finset.sum_le_sum
    intro x hx
    have hpf : 0 < (μ.map f).prob (f x) := (μ.map f).prob_pos _ (Finset.mem_image_of_mem f hx)
    have hpg : 0 < (μ.map g).prob (g x) := (μ.map g).prob_pos _ (Finset.mem_image_of_mem g hx)
    have hpc : 0 < (μ.map c).prob (c x) := (μ.map c).prob_pos _ (Finset.mem_image_of_mem c hx)
    have hpfg : 0 < (μ.map fg).prob (fg x) := (μ.map fg).prob_pos _ (Finset.mem_image_of_mem fg hx)
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (μ.prob_pos x hx).le
  have hbound :
      ∑ x ∈ μ.support, μ.prob x *
        (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
         ((μ.map c).prob (c x) * (μ.map fg).prob (fg x)) - 1) ≤ 0 := by
    have hsplit :
        ∑ x ∈ μ.support, μ.prob x *
          (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
           ((μ.map c).prob (c x) * (μ.map fg).prob (fg x)) - 1) =
        (∑ x ∈ μ.support, μ.prob x *
          (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
           ((μ.map c).prob (c x) * (μ.map fg).prob (fg x)))) - 1 := by
      have h1 : ∀ x, μ.prob x *
          (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
           ((μ.map c).prob (c x) * (μ.map fg).prob (fg x)) - 1) =
          μ.prob x *
          (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
           ((μ.map c).prob (c x) * (μ.map fg).prob (fg x))) - μ.prob x := fun x => by ring
      simp_rw [h1]
      rw [Finset.sum_sub_distrib, μ.sum_prob]
    rw [hsplit, sub_nonpos]
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := (μ.map c).support)
      (fun x hx => Finset.mem_image_of_mem c hx)]
    calc ∑ w ∈ (μ.map c).support,
          ∑ x ∈ μ.support.filter (fun x => c x = w),
            μ.prob x * (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
              ((μ.map c).prob (c x) * (μ.map fg).prob (fg x)))
        ≤ ∑ w ∈ (μ.map c).support, (μ.map c).prob w := by
          apply Finset.sum_le_sum
          intro w hw
          have hpw : 0 < (μ.map c).prob w := (μ.map c).prob_pos w hw
          let Sw := μ.support.filter (fun x => c x = w)
          let Fw := Sw.image f
          let Gw := Sw.image g
          have hstep1 :
              ∑ x ∈ Sw, μ.prob x * (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
                ((μ.map c).prob (c x) * (μ.map fg).prob (fg x))) =
              ∑ p ∈ Sw.image fg,
                ((μ.map f).prob p.1 * (μ.map g).prob p.2) / (μ.map c).prob w := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fg) (t := Sw.image fg)
              (fun x hx => Finset.mem_image_of_mem fg hx)]
            apply Finset.sum_congr rfl
            intro p hp
            rw [Finset.mem_image] at hp
            obtain ⟨x₀, hx₀, hfx₀⟩ := hp
            have hx₀_supp : x₀ ∈ μ.support := (Finset.mem_filter.mp hx₀).1
            have hx₀_c : c x₀ = w := (Finset.mem_filter.mp hx₀).2
            have hpfg_pos : 0 < (μ.map fg).prob p :=
              (μ.map fg).prob_pos p (hfx₀ ▸ Finset.mem_image_of_mem fg hx₀_supp)
            have hfib_eq : Sw.filter (fun x => fg x = p) = μ.support.filter (fun x => fg x = p) := by
              ext x
              simp only [Sw, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hx, _⟩, hfgx⟩; exact ⟨hx, hfgx⟩
              · rintro ⟨hx, hfgx⟩
                have hfx : f x = f x₀ := by
                  have := congrArg Prod.fst (hfgx.trans hfx₀.symm)
                  exact this
                exact ⟨⟨hx, (hcf x hx x₀ hx₀_supp hfx).trans hx₀_c⟩, hfgx⟩
            have hpull :
                ∑ x ∈ Sw.filter (fun x => fg x = p),
                  μ.prob x * (((μ.map f).prob (f x) * (μ.map g).prob (g x)) /
                    ((μ.map c).prob (c x) * (μ.map fg).prob (fg x))) =
                (∑ x ∈ Sw.filter (fun x => fg x = p), μ.prob x) *
                  (((μ.map f).prob p.1 * (μ.map g).prob p.2) /
                    ((μ.map c).prob w * (μ.map fg).prob p)) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x hx
              rw [Finset.mem_filter] at hx
              have hcx : c x = w := (Finset.mem_filter.mp hx.1).2
              have hfx : f x = p.1 := congrArg Prod.fst hx.2
              have hgx : g x = p.2 := congrArg Prod.snd hx.2
              rw [hcx, hfx, hgx, hx.2]
            rw [hpull, hfib_eq, ← map_prob μ fg p]
            field_simp [hpfg_pos.ne', hpw.ne']
          rw [hstep1]
          have hsub : Sw.image fg ⊆ Fw ×ˢ Gw := by
            intro p hp
            rw [Finset.mem_image] at hp
            obtain ⟨x, hx, rfl⟩ := hp
            exact Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem f hx, Finset.mem_image_of_mem g hx⟩
          have hstep2 :
              ∑ p ∈ Sw.image fg,
                ((μ.map f).prob p.1 * (μ.map g).prob p.2) / (μ.map c).prob w ≤
              ∑ p ∈ Fw ×ˢ Gw,
                ((μ.map f).prob p.1 * (μ.map g).prob p.2) / (μ.map c).prob w := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro p _ _
            exact div_nonneg (mul_nonneg ((μ.map f).prob_nonneg p.1) ((μ.map g).prob_nonneg p.2))
              hpw.le
          have hFw : ∑ u ∈ Fw, (μ.map f).prob u = (μ.map c).prob w := by
            rw [map_prob]
            rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Fw)
              (fun x hx => Finset.mem_image_of_mem f hx)]
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.mem_image] at hu
            obtain ⟨x₀, hx₀, rfl⟩ := hu
            rw [map_prob]
            congr 1
            ext x
            simp only [Sw, Finset.mem_filter]
            constructor
            · rintro ⟨hx, hfx⟩
              exact ⟨⟨hx, (hcf x hx x₀ (Finset.mem_filter.mp hx₀).1 hfx).trans
                (Finset.mem_filter.mp hx₀).2⟩, hfx⟩
            · rintro ⟨⟨hx, _⟩, hfx⟩; exact ⟨hx, hfx⟩
          have hGw : ∑ v ∈ Gw, (μ.map g).prob v = (μ.map c).prob w := by
            rw [map_prob]
            rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Gw)
              (fun x hx => Finset.mem_image_of_mem g hx)]
            apply Finset.sum_congr rfl
            intro v hv
            rw [Finset.mem_image] at hv
            obtain ⟨x₀, hx₀, rfl⟩ := hv
            rw [map_prob]
            congr 1
            ext x
            simp only [Sw, Finset.mem_filter]
            constructor
            · rintro ⟨hx, hgx⟩
              exact ⟨⟨hx, (hcg x hx x₀ (Finset.mem_filter.mp hx₀).1 hgx).trans
                (Finset.mem_filter.mp hx₀).2⟩, hgx⟩
            · rintro ⟨⟨hx, _⟩, hgx⟩; exact ⟨hx, hgx⟩
          have hprod :
              ∑ p ∈ Fw ×ˢ Gw,
                ((μ.map f).prob p.1 * (μ.map g).prob p.2) / (μ.map c).prob w =
              (μ.map c).prob w := by
            rw [← Finset.sum_div, Finset.sum_product]
            have hfac : ∑ u ∈ Fw, ∑ v ∈ Gw, (μ.map f).prob u * (μ.map g).prob v =
                (∑ u ∈ Fw, (μ.map f).prob u) * (∑ v ∈ Gw, (μ.map g).prob v) := by
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro u _; rw [← Finset.mul_sum]
            rw [hfac, hFw, hGw]
            field_simp [hpw.ne']
          linarith
      _ = 1 := (μ.map c).sum_prob
  linarith

public theorem common_function_ineq (μ : FinDist α)
    (f : α → β) (g : α → γ) (c : α → δ) (k : α → ε)
    (hcf : ∀ x ∈ μ.support, ∀ y ∈ μ.support, f x = f y → c x = c y)
    (hcg : ∀ x ∈ μ.support, ∀ y ∈ μ.support, g x = g y → c x = c y)
    (hk : ∀ x ∈ μ.support, ∀ y ∈ μ.support, f x = f y → g x = g y → k x = k y) :
    (μ.map c).H + (μ.map k).H ≤ (μ.map f).H + (μ.map g).H := by
  have h1 := entropy_submod_common μ f g c hcf hcg
  have h2 : (μ.map k).H ≤ (μ.map (fun x => (f x, g x))).H := by
    apply entropy_map_le_of_factors
    intro x hx y hy hfg
    exact hk x hx y hy (congrArg Prod.fst hfg) (congrArg Prod.snd hfg)
  linarith

public theorem entropy_subadd (μ : FinDist α)
    (f : α → β) (g : α → γ) (k : α → ε)
    (hk : ∀ x ∈ μ.support, ∀ y ∈ μ.support, f x = f y → g x = g y → k x = k y) :
    (μ.map k).H ≤ (μ.map f).H + (μ.map g).H := by
  have h := common_function_ineq μ f g (fun _ => ()) k
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) hk
  have hc0 : (μ.map (fun _ : α => ())).H = 0 := by
    have hle : (μ.map (fun _ : α => ())).H ≤ Real.log ((({()} : Finset Unit).card : ℝ)) :=
      entropy_map_le_log_card μ (fun _ => ()) (fun _ _ => Finset.mem_singleton_self ())
    simp only [Finset.card_singleton, Nat.cast_one, Real.log_one] at hle
    exact le_antisymm hle (entropy_nonneg _)
  linarith

public noncomputable def condJoin (μ : FinDist α) (ν : FinDist β)
    (π₁ : α → γ) (π₂ : β → γ) (hπ : μ.map π₁ = ν.map π₂) : FinDist (α × β) where
  support := (μ.support ×ˢ ν.support).filter (fun p => π₁ p.1 = π₂ p.2)
  prob p :=
    if p.1 ∈ μ.support ∧ p.2 ∈ ν.support ∧ π₁ p.1 = π₂ p.2 then
      μ.prob p.1 * ν.prob p.2 / (μ.map π₁).prob (π₁ p.1)
    else 0
  prob_pos p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have h1 := μ.prob_pos p.1 hp.1.1
    have h2 := ν.prob_pos p.2 hp.1.2
    have h3 := (μ.map π₁).prob_pos (π₁ p.1) (Finset.mem_image_of_mem π₁ hp.1.1)
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hp.1.1, hp.1.2, hp.2⟩ h)]
    exact div_pos (mul_pos h1 h2) h3
  prob_zero p hp := by
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hnot : ¬ (p.1 ∈ μ.support ∧ p.2 ∈ ν.support ∧ π₁ p.1 = π₂ p.2) := by
      rintro ⟨h1, h2, h3⟩; exact hp ⟨⟨h1, h2⟩, h3⟩
    simp only [hnot, ↓reduceIte]
  sum_prob := by
    let S := (μ.support ×ˢ ν.support).filter (fun p => π₁ p.1 = π₂ p.2)
    have h1 : ∑ p ∈ S,
        (if p.1 ∈ μ.support ∧ p.2 ∈ ν.support ∧ π₁ p.1 = π₂ p.2 then
          μ.prob p.1 * ν.prob p.2 / (μ.map π₁).prob (π₁ p.1) else 0) =
        ∑ p ∈ S, μ.prob p.1 * ν.prob p.2 / (μ.map π₁).prob (π₁ p.1) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      simp only [hp.1.1, hp.1.2, hp.2, and_self, ↓reduceIte]
    rw [h1]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := μ.support)
      (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
    have hinner : ∀ a ∈ μ.support,
        ∑ p ∈ S.filter (fun p => p.1 = a), μ.prob p.1 * ν.prob p.2 / (μ.map π₁).prob (π₁ p.1) =
        μ.prob a := by
      intro a ha
      have hpa : 0 < (μ.map π₁).prob (π₁ a) :=
        (μ.map π₁).prob_pos (π₁ a) (Finset.mem_image_of_mem π₁ ha)
      have hfib : S.filter (fun p => p.1 = a) =
          (ν.support.filter (fun b => π₂ b = π₁ a)).image (fun b => (a, b)) := by
        ext ⟨a', b'⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, hb'⟩, heq⟩, rfl⟩
          exact ⟨b', ⟨hb', heq.symm⟩, rfl, rfl⟩
        · rintro ⟨b, ⟨hb, heq⟩, rfl, rfl⟩
          exact ⟨⟨⟨ha, hb⟩, heq.symm⟩, rfl⟩
      rw [hfib, Finset.sum_image (fun b₁ _ b₂ _ h => (Prod.mk.inj h).2)]
      simp_rw [mul_div_assoc]
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have hν : ∑ b ∈ ν.support.filter (fun b => π₂ b = π₁ a), ν.prob b =
          (μ.map π₁).prob (π₁ a) := by
        rw [← map_prob ν π₂ (π₁ a), ← hπ]
      rw [hν, div_self hpa.ne', mul_one]
    rw [Finset.sum_congr rfl hinner, μ.sum_prob]

public theorem condJoin_mem_support {μ : FinDist α} {ν : FinDist β}
    {π₁ : α → γ} {π₂ : β → γ} {hπ : μ.map π₁ = ν.map π₂} {p : α × β} :
    p ∈ (condJoin μ ν π₁ π₂ hπ).support ↔
      p.1 ∈ μ.support ∧ p.2 ∈ ν.support ∧ π₁ p.1 = π₂ p.2 := by
  simp only [condJoin, Finset.mem_filter, Finset.mem_product, and_assoc]

public theorem condJoin_fst (μ : FinDist α) (ν : FinDist β)
    (π₁ : α → γ) (π₂ : β → γ) (hπ : μ.map π₁ = ν.map π₂) :
    (condJoin μ ν π₁ π₂ hπ).map Prod.fst = μ := by
  apply FinDist.ext
  intro a
  rw [map_prob]
  by_cases ha : a ∈ μ.support
  · have hpa : 0 < (μ.map π₁).prob (π₁ a) :=
      (μ.map π₁).prob_pos (π₁ a) (Finset.mem_image_of_mem π₁ ha)
    have hfib : (condJoin μ ν π₁ π₂ hπ).support.filter (fun p => p.1 = a) =
        (ν.support.filter (fun b => π₂ b = π₁ a)).image (fun b => (a, b)) := by
      ext ⟨a', b'⟩
      simp only [condJoin_mem_support, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, hb', heq⟩, rfl⟩; exact ⟨b', ⟨hb', heq.symm⟩, rfl, rfl⟩
      · rintro ⟨b, ⟨hb, heq⟩, rfl, rfl⟩; exact ⟨⟨ha, hb, heq.symm⟩, rfl⟩
    rw [hfib, Finset.sum_image (fun b₁ _ b₂ _ h => (Prod.mk.inj h).2)]
    have hterms : ∑ b ∈ ν.support.filter (fun b => π₂ b = π₁ a),
        (condJoin μ ν π₁ π₂ hπ).prob (a, b) =
        ∑ b ∈ ν.support.filter (fun b => π₂ b = π₁ a),
          μ.prob a * (ν.prob b / (μ.map π₁).prob (π₁ a)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.mem_filter] at hb
      simp only [condJoin, ha, hb.1, hb.2.symm, and_self, ↓reduceIte, mul_div_assoc]
    rw [hterms, ← Finset.mul_sum, ← Finset.sum_div]
    have hν : ∑ b ∈ ν.support.filter (fun b => π₂ b = π₁ a), ν.prob b =
        (μ.map π₁).prob (π₁ a) := by
      rw [← map_prob ν π₂ (π₁ a), ← hπ]
    rw [hν, div_self hpa.ne', mul_one]
  · have hfib : (condJoin μ ν π₁ π₂ hπ).support.filter (fun p => p.1 = a) = ∅ := by
      ext p; simp only [Finset.mem_filter, condJoin_mem_support, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, _, _⟩, rfl⟩; exact ha h1
    rw [hfib, Finset.sum_empty, μ.prob_zero a ha]

public theorem condJoin_snd (μ : FinDist α) (ν : FinDist β)
    (π₁ : α → γ) (π₂ : β → γ) (hπ : μ.map π₁ = ν.map π₂) :
    (condJoin μ ν π₁ π₂ hπ).map Prod.snd = ν := by
  apply FinDist.ext
  intro b
  rw [map_prob]
  by_cases hb : b ∈ ν.support
  · have hpb : 0 < (ν.map π₂).prob (π₂ b) :=
      (ν.map π₂).prob_pos (π₂ b) (Finset.mem_image_of_mem π₂ hb)
    have hfib : (condJoin μ ν π₁ π₂ hπ).support.filter (fun p => p.2 = b) =
        (μ.support.filter (fun a => π₁ a = π₂ b)).image (fun a => (a, b)) := by
      ext ⟨a', b'⟩
      simp only [condJoin_mem_support, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha', _, heq⟩, rfl⟩; exact ⟨a', ⟨ha', heq⟩, rfl, rfl⟩
      · rintro ⟨a, ⟨ha, heq⟩, rfl, rfl⟩; exact ⟨⟨ha, hb, heq⟩, rfl⟩
    rw [hfib, Finset.sum_image (fun a₁ _ a₂ _ h => (Prod.mk.inj h).1)]
    have hterms : ∑ a ∈ μ.support.filter (fun a => π₁ a = π₂ b),
        (condJoin μ ν π₁ π₂ hπ).prob (a, b) =
        ∑ a ∈ μ.support.filter (fun a => π₁ a = π₂ b),
          ν.prob b * (μ.prob a / (ν.map π₂).prob (π₂ b)) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter] at ha
      simp only [condJoin, ha.1, hb, ha.2, and_self, ↓reduceIte, hπ]
      ring
    rw [hterms, ← Finset.mul_sum, ← Finset.sum_div]
    have hμ : ∑ a ∈ μ.support.filter (fun a => π₁ a = π₂ b), μ.prob a =
        (ν.map π₂).prob (π₂ b) := by
      rw [← map_prob μ π₁ (π₂ b), hπ]
    rw [hμ, div_self hpb.ne', mul_one]
  · have hfib : (condJoin μ ν π₁ π₂ hπ).support.filter (fun p => p.2 = b) = ∅ := by
      ext p; simp only [Finset.mem_filter, condJoin_mem_support, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h2, _⟩, rfl⟩; exact hb h2
    rw [hfib, Finset.sum_empty, ν.prob_zero b hb]

public theorem condJoin_entropy (μ : FinDist α) (ν : FinDist β)
    (π₁ : α → γ) (π₂ : β → γ) (hπ : μ.map π₁ = ν.map π₂) :
    (condJoin μ ν π₁ π₂ hπ).H = μ.H + ν.H - (μ.map π₁).H := by
  let J := condJoin μ ν π₁ π₂ hπ
  have hfst : J.map Prod.fst = μ := condJoin_fst μ ν π₁ π₂ hπ
  have hsnd : J.map Prod.snd = ν := condJoin_snd μ ν π₁ π₂ hπ
  have hpi : J.map (π₁ ∘ Prod.fst) = μ.map π₁ := by rw [← map_comp, hfst]
  have hJ : J.H = - ∑ p ∈ J.support, J.prob p *
      (Real.log (μ.prob p.1) + Real.log (ν.prob p.2) - Real.log ((μ.map π₁).prob (π₁ p.1))) := by
    unfold H
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hmem := condJoin_mem_support.mp hp
    have h1 := μ.prob_pos p.1 hmem.1
    have h2 := ν.prob_pos p.2 hmem.2.1
    have h3 := (μ.map π₁).prob_pos (π₁ p.1) (Finset.mem_image_of_mem π₁ hmem.1)
    have hp_eq : J.prob p = μ.prob p.1 * ν.prob p.2 / (μ.map π₁).prob (π₁ p.1) := by
      simp only [J, condJoin, hmem.1, hmem.2.1, hmem.2.2, and_self, ↓reduceIte]
    congr 1
    rw [hp_eq, Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
  have hH1 : μ.H = - ∑ p ∈ J.support, J.prob p * Real.log (μ.prob p.1) := by
    conv_lhs => rw [← hfst]
    rw [entropy_map_eq_sum J Prod.fst]
    congr 1; apply Finset.sum_congr rfl; intro p _; rw [hfst]
  have hH2 : ν.H = - ∑ p ∈ J.support, J.prob p * Real.log (ν.prob p.2) := by
    conv_lhs => rw [← hsnd]
    rw [entropy_map_eq_sum J Prod.snd]
    congr 1; apply Finset.sum_congr rfl; intro p _; rw [hsnd]
  have hH3 : (μ.map π₁).H = - ∑ p ∈ J.support, J.prob p * Real.log ((μ.map π₁).prob (π₁ p.1)) := by
    conv_lhs => rw [← hpi]
    rw [entropy_map_eq_sum J (π₁ ∘ Prod.fst)]
    congr 1; apply Finset.sum_congr rfl; intro p _; rw [hpi]; rfl
  rw [hJ, hH1, hH2, hH3]
  have hsplit : ∑ p ∈ J.support, J.prob p *
      (Real.log (μ.prob p.1) + Real.log (ν.prob p.2) - Real.log ((μ.map π₁).prob (π₁ p.1))) =
      (∑ p ∈ J.support, J.prob p * Real.log (μ.prob p.1)) +
      (∑ p ∈ J.support, J.prob p * Real.log (ν.prob p.2)) -
      (∑ p ∈ J.support, J.prob p * Real.log ((μ.map π₁).prob (π₁ p.1))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro p _; ring
  rw [hsplit]; ring

public theorem prob_eq_of_map_invol {μ : FinDist α} {σ : α → α}
    (hinv : ∀ x, σ (σ x) = x) (hmap : μ.map σ = μ) (x : α) :
    μ.prob (σ x) = μ.prob x := by
  have hinj : Function.Injective σ := Function.LeftInverse.injective hinv
  have h1 : μ.prob (σ x) = (μ.map σ).prob (σ x) := by rw [hmap]
  rw [h1, map_prob]
  by_cases hx : x ∈ μ.support
  · have hfib : μ.support.filter (fun z => σ z = σ x) = {x} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => hinj h.2, fun h => ⟨h ▸ hx, h ▸ rfl⟩⟩
    rw [hfib, Finset.sum_singleton]
  · have hfib : μ.support.filter (fun z => σ z = σ x) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hz, heq⟩; exact hx (hinj heq ▸ hz)
    rw [hfib, Finset.sum_empty, μ.prob_zero x hx]

public theorem map_eq_of_invol_prob {μ : FinDist α} {σ : α → α}
    (hinv : ∀ x, σ (σ x) = x) (hprob : ∀ x, μ.prob (σ x) = μ.prob x) :
    μ.map σ = μ := by
  have hinj : Function.Injective σ := Function.LeftInverse.injective hinv
  apply FinDist.ext
  intro y
  rw [map_prob]
  by_cases hy : σ y ∈ μ.support
  · have hfib : μ.support.filter (fun z => σ z = y) = {σ y} := by
      ext z; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => by rw [← h.2, hinv], fun h => ⟨h ▸ hy, h ▸ hinv y⟩⟩
    rw [hfib, Finset.sum_singleton, hprob y]
  · have hfib : μ.support.filter (fun z => σ z = y) = ∅ := by
      ext z; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hz, rfl⟩; exact hy (by rwa [hinv])
    rw [hfib, Finset.sum_empty, ← hprob y, μ.prob_zero (σ y) hy]

public theorem condJoin_map_invol (μ : FinDist α) (π : α → γ) (σ : α → α) (τ : γ → γ)
    (hσ : ∀ x, σ (σ x) = x) (hτ : ∀ z, τ (τ z) = z)
    (hmap : μ.map σ = μ) (hπ : ∀ x, π (σ x) = τ (π x)) :
    (condJoin μ μ π π rfl).map (fun p => (σ p.1, σ p.2)) = condJoin μ μ π π rfl := by
  have hμp : ∀ x, μ.prob (σ x) = μ.prob x := prob_eq_of_map_invol hσ hmap
  have hμs : ∀ x, σ x ∈ μ.support ↔ x ∈ μ.support := fun x => by
    rw [μ.mem_support_iff, μ.mem_support_iff, hμp x]
  have hmap_π : (μ.map π).map τ = μ.map π := by
    rw [map_comp]
    have hcomp : τ ∘ π = π ∘ σ := funext (fun x => (hπ x).symm)
    rw [hcomp, ← map_comp, hmap]
  have hπp : ∀ z, (μ.map π).prob (τ z) = (μ.map π).prob z := prob_eq_of_map_invol hτ hmap_π
  apply map_eq_of_invol_prob (fun p => Prod.ext (hσ p.1) (hσ p.2))
  intro ⟨a, b⟩
  simp only [condJoin, hμs, hπ]
  have hτ_inj : Function.Injective τ := Function.LeftInverse.injective hτ
  have heq : (τ (π a) = τ (π b)) ↔ (π a = π b) := ⟨fun h => hτ_inj h, fun h => congrArg τ h⟩
  simp only [heq, hμp, hπp]

public theorem condJoin_swap (μ : FinDist α) (π : α → γ) :
    (condJoin μ μ π π rfl).map Prod.swap = condJoin μ μ π π rfl := by
  apply FinDist.ext
  intro ⟨a, b⟩
  rw [map_prob]
  by_cases hmem : (a, b) ∈ (condJoin μ μ π π rfl).support
  · have hba : (b, a) ∈ (condJoin μ μ π π rfl).support := by
      rw [condJoin_mem_support] at hmem ⊢
      exact ⟨hmem.2.1, hmem.1, hmem.2.2.symm⟩
    have hfib : (condJoin μ μ π π rfl).support.filter (fun p => p.swap = (a, b)) = {(b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Prod.swap_prod_mk, Prod.mk.injEq, Finset.mem_singleton]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h1 ▸ h2 ▸ hba, h2, h1⟩⟩
    rw [hfib, Finset.sum_singleton]
    rw [condJoin_mem_support] at hmem
    dsimp only [condJoin]
    rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hmem.2.1, hmem.1, hmem.2.2.symm⟩ h),
        ite_eq_left_iff.mpr (fun h => absurd ⟨hmem.1, hmem.2.1, hmem.2.2⟩ h), hmem.2.2]
    ring
  · have hfib : (condJoin μ μ π π rfl).support.filter (fun p => p.swap = (a, b)) = ∅ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Prod.swap_prod_mk, Prod.mk.injEq, Finset.notMem_empty,
        iff_false]
      rintro ⟨hxy, rfl, rfl⟩
      rw [condJoin_mem_support] at hxy hmem
      exact hmem ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
    rw [hfib, Finset.sum_empty, (condJoin μ μ π π rfl).prob_zero _ hmem]

end FinDist

end SumDiffExponent
