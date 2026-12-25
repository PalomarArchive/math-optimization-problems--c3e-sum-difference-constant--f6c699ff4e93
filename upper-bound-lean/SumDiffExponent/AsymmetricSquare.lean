module

public import SumDiffExponent.Entropy

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel


namespace SumDiffExponent

open FinDist

section Square

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private abbrev Sq3 (G : Type*) := G × G × G
private abbrev Sq4 (G : Type*) := G × G × G × G
private abbrev Sq5 (G : Type*) := G × G × G × G × G

private def sa (x : Sq5 G) : G := x.1
private def sb (x : Sq5 G) : G := x.2.1
private def sd (x : Sq5 G) : G := x.2.2.1
private def se (x : Sq5 G) : G := x.2.2.2.1
private def sc (x : Sq5 G) : G := x.2.2.2.2

private def swap4 (x : Sq4 G) : Sq4 G := (x.2.1, x.1, x.2.2.1, x.2.2.2)
private def swapAB (x : Sq5 G) : Sq5 G := (sb x, sa x, sd x, se x, sc x)
private def swapDE (x : Sq5 G) : Sq5 G := (sa x, sb x, se x, sd x, sc x)

private lemma eq_of_sym_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    {μ : FinDist α} {σ : α → α} (hσ : μ.map σ = μ) (f g : α → β)
    (h : ∀ x, f (σ x) = g x) :
    (μ.map g).H = (μ.map f).H := by
  have hcomp : g = f ∘ σ := funext (fun x => (h x).symm)
  rw [hcomp, ← map_comp, hσ]

public theorem asymmetric_translated_square
    (μ : FinDist (G × G × G))
    (hdec : ∀ x ∈ μ.support, ∀ y ∈ μ.support,
      x.1 - x.2.1 = y.1 - y.2.1 → x.1 = y.1 ∧ x.2.1 = y.2.1) :
    6 * (μ.map (fun x => (x.1, x.2.1))).H + 3 * (μ.map (fun x => x.2.2)).H ≤
      9 * (μ.map (fun x => x.1 + x.2.1 + x.2.2)).H +
      15 * ((μ.map (fun x => x.1)).H + (μ.map (fun x => x.2.1)).H -
            (μ.map (fun x => (x.1, x.2.1))).H) +
      19 * ((μ.map (fun x => (x.1, x.2.1))).H + (μ.map (fun x => x.2.2)).H -
            μ.H) := by
  let π₁ : Sq3 G → G × G := fun x => (x.2.1, x.2.2)
  let J₁ : FinDist (Sq3 G × Sq3 G) := condJoin μ μ π₁ π₁ rfl
  let proj₄ : Sq3 G × Sq3 G → Sq4 G := fun p => (p.1.1, p.2.1, p.1.2.1, p.1.2.2)
  let μ₄ : FinDist (Sq4 G) := J₁.map proj₄
  have hJ₁_ent : J₁.H = 2 * μ.H - (μ.map π₁).H := by
    have := condJoin_entropy μ μ π₁ π₁ rfl; linarith
  have hμ₄_ent : μ₄.H = J₁.H := by
    have h1 := entropy_map_eq_of_equiv J₁ proj₄ id
      (fun p hp q hq h => by
        rw [condJoin_mem_support] at hp hq
        rcases p with ⟨⟨a₁, d₁, c₁⟩, ⟨b₁, d₁', c₁'⟩⟩
        rcases q with ⟨⟨a₂, d₂, c₂⟩, ⟨b₂, d₂', c₂'⟩⟩
        have hp1 : d₁ = d₁' := congrArg Prod.fst hp.2.2
        have hp2 : c₁ = c₁' := congrArg Prod.snd hp.2.2
        have hq1 : d₂ = d₂' := congrArg Prod.fst hq.2.2
        have hq2 : c₂ = c₂' := congrArg Prod.snd hq.2.2
        dsimp only [proj₄] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨ha, hb, hd, hc⟩
        subst ha hb hd hc hp1 hp2 hq1 hq2; rfl)
      (fun _ _ _ _ h => congrArg proj₄ h)
    rwa [map_id] at h1
  have hμ₄_swap : μ₄.map swap4 = μ₄ := by
    dsimp only [μ₄]
    rw [map_comp]
    have hcongr : J₁.map (swap4 ∘ proj₄) = J₁.map (proj₄ ∘ Prod.swap) := by
      apply FinDist.map_congr
      intro p hp
      rw [condJoin_mem_support] at hp
      have h1 : p.1.2.1 = p.2.2.1 := congrArg Prod.fst hp.2.2
      have h2 : p.1.2.2 = p.2.2.2 := congrArg Prod.snd hp.2.2
      simp only [Function.comp_apply, swap4, proj₄, Prod.swap, h1, h2]
    rw [hcongr, ← map_comp, condJoin_swap]
  have hμ₄_marg : μ₄.map (fun x => (x.1, x.2.2.1, x.2.2.2)) = μ := by
    dsimp only [μ₄]
    rw [map_comp]
    have hcongr : J₁.map ((fun x : Sq4 G => (x.1, x.2.2.1, x.2.2.2)) ∘ proj₄) =
        J₁.map Prod.fst := by
      apply FinDist.map_congr; intro p _; rfl
    rw [hcongr, condJoin_fst]
  let π₂ : Sq4 G → G × G × G := fun x => (x.1, x.2.1, x.2.2.2)
  let J₂ : FinDist (Sq4 G × Sq4 G) := condJoin μ₄ μ₄ π₂ π₂ rfl
  let proj₅ : Sq4 G × Sq4 G → Sq5 G := fun p => (p.1.1, p.1.2.1, p.1.2.2.1, p.2.2.2.1, p.1.2.2.2)
  let μ₅ : FinDist (Sq5 G) := J₂.map proj₅
  have hJ₂_ent : J₂.H = 2 * μ₄.H - (μ₄.map π₂).H := by
    have := condJoin_entropy μ₄ μ₄ π₂ π₂ rfl; linarith
  have hμ₅_ent : μ₅.H = J₂.H := by
    have h1 := entropy_map_eq_of_equiv J₂ proj₅ id
      (fun p hp q hq h => by
        rw [condJoin_mem_support] at hp hq
        rcases p with ⟨⟨a₁, b₁, d₁, c₁⟩, ⟨a₁', b₁', e₁, c₁'⟩⟩
        rcases q with ⟨⟨a₂, b₂, d₂, c₂⟩, ⟨a₂', b₂', e₂, c₂'⟩⟩
        have hp1 : a₁ = a₁' := congrArg Prod.fst hp.2.2
        have hp2 : b₁ = b₁' := congrArg (fun t => t.2.1) hp.2.2
        have hp3 : c₁ = c₁' := congrArg (fun t => t.2.2) hp.2.2
        have hq1 : a₂ = a₂' := congrArg Prod.fst hq.2.2
        have hq2 : b₂ = b₂' := congrArg (fun t => t.2.1) hq.2.2
        have hq3 : c₂ = c₂' := congrArg (fun t => t.2.2) hq.2.2
        dsimp only [proj₅] at h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨ha, hb, hd, he, hc⟩
        subst ha hb hd he hc hp1 hp2 hp3 hq1 hq2 hq3; rfl)
      (fun _ _ _ _ h => congrArg proj₅ h)
    rwa [map_id] at h1
  have hμ₅_swapDE : μ₅.map swapDE = μ₅ := by
    dsimp only [μ₅]
    rw [map_comp]
    have hcongr : J₂.map (swapDE ∘ proj₅) = J₂.map (proj₅ ∘ Prod.swap) := by
      apply FinDist.map_congr
      intro p hp
      rw [condJoin_mem_support] at hp
      have hp' : (p.1.1, p.1.2.1, p.1.2.2.2) = (p.2.1, p.2.2.1, p.2.2.2.2) := hp.2.2
      simp only [Prod.mk.injEq] at hp'
      rcases hp' with ⟨h1, h2, h3⟩
      simp only [Function.comp_apply, swapDE, proj₅, sa, sb, sd, se, sc, Prod.swap, h1, h2, h3]
    rw [hcongr, ← map_comp, condJoin_swap]
  have hμ₅_swapAB : μ₅.map swapAB = μ₅ := by
    dsimp only [μ₅]
    rw [map_comp]
    have hinv := condJoin_map_invol μ₄ π₂ swap4 (fun t => (t.2.1, t.1, t.2.2))
      (fun _ => rfl) (fun _ => rfl) hμ₄_swap (fun _ => rfl)
    have hcongr : J₂.map (swapAB ∘ proj₅) =
        J₂.map (proj₅ ∘ (fun p => (swap4 p.1, swap4 p.2))) := by
      apply FinDist.map_congr; intro p _; rfl
    rw [hcongr, ← map_comp, hinv]
  have hμ₅_to_μ₄ : μ₅.map (fun x => (sa x, sb x, sd x, sc x)) = μ₄ := by
    dsimp only [μ₅]
    rw [map_comp]
    have hcongr : J₂.map ((fun x : Sq5 G => (sa x, sb x, sd x, sc x)) ∘ proj₅) =
        J₂.map Prod.fst := by
      apply FinDist.map_congr; intro p _; rfl
    rw [hcongr, condJoin_fst]
  have hμ₅_adc : μ₅.map (fun x => (sa x, sd x, sc x)) = μ := by
    have hcomp : (fun x : Sq5 G => (sa x, sd x, sc x)) =
        (fun y : Sq4 G => (y.1, y.2.2.1, y.2.2.2)) ∘
        (fun x : Sq5 G => (sa x, sb x, sd x, sc x)) := rfl
    rw [hcomp, ← map_comp, hμ₅_to_μ₄, hμ₄_marg]
  have hμ₅_aec : μ₅.map (fun x => (sa x, se x, sc x)) = μ := by
    have hcomp : (fun x : Sq5 G => (sa x, se x, sc x)) =
        (fun x : Sq5 G => (sa x, sd x, sc x)) ∘ swapDE := rfl
    rw [hcomp, ← map_comp, hμ₅_swapDE, hμ₅_adc]
  have hμ₅_bec : μ₅.map (fun x => (sb x, se x, sc x)) = μ := by
    have hcomp : (fun x : Sq5 G => (sb x, se x, sc x)) =
        (fun x : Sq5 G => (sa x, se x, sc x)) ∘ swapAB := rfl
    rw [hcomp, ← map_comp, hμ₅_swapAB, hμ₅_aec]
  have hdec_ae : ∀ x ∈ μ₅.support, ∀ y ∈ μ₅.support,
      sa x - se x = sa y - se y → sa x = sa y ∧ se x = se y := by
    intro x hx y hy heq
    have hx' : (sa x, se x, sc x) ∈ μ.support := by
      rw [← hμ₅_aec, map_support]; exact Finset.mem_image_of_mem _ hx
    have hy' : (sa y, se y, sc y) ∈ μ.support := by
      rw [← hμ₅_aec, map_support]; exact Finset.mem_image_of_mem _ hy
    exact hdec _ hx' _ hy' heq
  have hH_a : (μ₅.map sa).H = (μ.map (fun x => x.1)).H := by
    have : sa = (fun x : Sq3 G => x.1) ∘ (fun x : Sq5 G => (sa x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_adc]
  have hH_d : (μ₅.map sd).H = (μ.map (fun x => x.2.1)).H := by
    have : sd = (fun x : Sq3 G => x.2.1) ∘ (fun x : Sq5 G => (sa x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_adc]
  have hH_c : (μ₅.map sc).H = (μ.map (fun x => x.2.2)).H := by
    have : sc = (fun x : Sq3 G => x.2.2) ∘ (fun x : Sq5 G => (sa x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_adc]
  have hH_G : (μ₅.map (fun x => (sa x, sd x))).H = (μ.map (fun x => (x.1, x.2.1))).H := by
    have : (fun x : Sq5 G => (sa x, sd x)) =
        (fun x : Sq3 G => (x.1, x.2.1)) ∘ (fun x : Sq5 G => (sa x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_adc]
  have hH_B : (μ₅.map (fun x => sa x + sd x + sc x)).H =
      (μ.map (fun x => x.1 + x.2.1 + x.2.2)).H := by
    have : (fun x : Sq5 G => sa x + sd x + sc x) =
        (fun x : Sq3 G => x.1 + x.2.1 + x.2.2) ∘ (fun x : Sq5 G => (sa x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_adc]
  have hH_3 : (μ₅.map (fun x => (sa x, sd x, sc x))).H = μ.H := by rw [hμ₅_adc]
  have hH_dc : (μ₅.map (fun x => (sd x, sc x))).H = (μ.map π₁).H := by
    have : (fun x : Sq5 G => (sd x, sc x)) = π₁ ∘ (fun x : Sq5 G => (sa x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_adc]
  have hH_4u : (μ₅.map (fun x => (sa x, sb x, sd x, sc x))).H = μ₄.H := by rw [hμ₅_to_μ₄]
  have hH_abc : (μ₅.map (fun x => (sa x, sb x, sc x))).H = (μ₄.map π₂).H := by
    have : (fun x : Sq5 G => (sa x, sb x, sc x)) =
        π₂ ∘ (fun x : Sq5 G => (sa x, sb x, sd x, sc x)) := rfl
    rw [this, ← map_comp, hμ₅_to_μ₄]
  have hCI1 : (μ₅.map (fun x => (sa x, sb x, sd x, sc x))).H =
      2 * (μ₅.map (fun x => (sa x, sd x, sc x))).H - (μ₅.map (fun x => (sd x, sc x))).H := by
    rw [hH_4u, hH_3, hH_dc, hμ₄_ent, hJ₁_ent]
  have hCI2 : μ₅.H =
      2 * (μ₅.map (fun x => (sa x, sb x, sd x, sc x))).H -
        (μ₅.map (fun x => (sa x, sb x, sc x))).H := by
    rw [hμ₅_ent, hJ₂_ent, hH_4u, hH_abc]
  let Ha := (μ₅.map sa).H
  let Hd := (μ₅.map sd).H
  let Hc := (μ₅.map sc).H
  let H_ac := (μ₅.map (fun x => (sa x, sc x))).H
  let H_dc := (μ₅.map (fun x => (sd x, sc x))).H
  let H_aPc := (μ₅.map (fun x => sa x + sc x)).H
  let H_dPc := (μ₅.map (fun x => sd x + sc x)).H
  let H_abc := (μ₅.map (fun x => (sa x, sb x, sc x))).H
  let H_dec := (μ₅.map (fun x => (sd x, se x, sc x))).H
  let H_aPbPc := (μ₅.map (fun x => sa x + sb x + sc x)).H
  let H_dPePc := (μ₅.map (fun x => sd x + se x + sc x)).H
  let HB := (μ₅.map (fun x => sa x + sd x + sc x)).H
  let HG := (μ₅.map (fun x => (sa x, sd x))).H
  let H3 := (μ₅.map (fun x => (sa x, sd x, sc x))).H
  let H4u := (μ₅.map (fun x => (sa x, sb x, sd x, sc x))).H
  let H4v := (μ₅.map (fun x => (sa x, sd x, se x, sc x))).H
  let H5 := μ₅.H
  let H_Bd := (μ₅.map (fun x => (sa x + sd x + sc x, se x))).H
  let H_Ba := (μ₅.map (fun x => (sa x + sd x + sc x, sb x))).H
  let H_ac_d := (μ₅.map (fun x => (sa x + sc x, sd x))).H
  let H_a_d_dc := (μ₅.map (fun x => (sa x, sd x + sc x, se x))).H
  let H_ac_a_d := (μ₅.map (fun x => (sa x, sb x + sc x, sd x))).H
  let H_ac_de := (μ₅.map (fun x => (sb x + sc x, sd x, se x))).H
  let H_aPdPePc := (μ₅.map (fun x => sb x + sd x + se x + sc x)).H
  let H_aPbPdPc := (μ₅.map (fun x => sa x + sb x + se x + sc x)).H
  let H_aPbPc_d := (μ₅.map (fun x => (sa x + sb x + sc x, se x))).H
  let H_ab_dc := (μ₅.map (fun x => (sa x, sb x, se x + sc x))).H
  let H_ab_decS := (μ₅.map (fun x => (sa x, sb x, sd x + se x + sc x))).H
  let H_ac_a := (μ₅.map (fun x => (sa x + sc x, sb x))).H
  let H_a_dPePc := (μ₅.map (fun x => (sb x, sd x + se x + sc x))).H

  have sym_b : (μ₅.map sb).H = Ha := eq_of_sym_eq hμ₅_swapAB sa sb (fun _ => rfl)
  have sym_e : (μ₅.map se).H = Hd := eq_of_sym_eq hμ₅_swapDE sd se (fun _ => rfl)
  have sym_bc : (μ₅.map (fun x => (sb x, sc x))).H = H_ac :=
    eq_of_sym_eq hμ₅_swapAB (fun x => (sa x, sc x)) _ (fun _ => rfl)
  have sym_ec : (μ₅.map (fun x => (se x, sc x))).H = H_dc :=
    eq_of_sym_eq hμ₅_swapDE (fun x => (sd x, sc x)) _ (fun _ => rfl)
  have sym_bPc : (μ₅.map (fun x => sb x + sc x)).H = H_aPc :=
    eq_of_sym_eq hμ₅_swapAB (fun x => sa x + sc x) _ (fun _ => rfl)
  have sym_ePc : (μ₅.map (fun x => se x + sc x)).H = H_dPc :=
    eq_of_sym_eq hμ₅_swapDE (fun x => sd x + sc x) _ (fun _ => rfl)
  have sym_bd : (μ₅.map (fun x => (sb x, sd x))).H = HG :=
    eq_of_sym_eq hμ₅_swapAB (fun x => (sa x, sd x)) _ (fun _ => rfl)
  have sym_bec : (μ₅.map (fun x => (sb x, se x, sc x))).H = H3 := by
    dsimp only [H3]; rw [hμ₅_bec, ← hμ₅_adc]
  have sym_aec : (μ₅.map (fun x => (sa x, se x, sc x))).H = H3 := by
    dsimp only [H3]; rw [hμ₅_aec, ← hμ₅_adc]
  have sym_abec : (μ₅.map (fun x => (sa x, sb x, se x, sc x))).H = H4u :=
    eq_of_sym_eq hμ₅_swapDE (fun x => (sa x, sb x, sd x, sc x)) _ (fun _ => rfl)
  have sym_bdec : (μ₅.map (fun x => (sb x, sd x, se x, sc x))).H = H4v :=
    eq_of_sym_eq hμ₅_swapAB (fun x => (sa x, sd x, se x, sc x)) _ (fun _ => rfl)
  have sym_bPePc : (μ₅.map (fun x => sb x + se x + sc x)).H = HB :=
    (eq_of_sym_eq hμ₅_swapAB (fun x => sa x + se x + sc x) _ (fun _ => rfl)).trans
      (eq_of_sym_eq hμ₅_swapDE (fun x => sa x + sd x + sc x) _ (fun _ => rfl))
  have sym_bPc_e : (μ₅.map (fun x => (sb x + sc x, se x))).H = H_ac_d :=
    (eq_of_sym_eq hμ₅_swapAB (fun x => (sa x + sc x, se x)) _ (fun _ => rfl)).trans
      (eq_of_sym_eq hμ₅_swapDE (fun x => (sa x + sc x, sd x)) _ (fun _ => rfl))
  have sym_bPePc_d : (μ₅.map (fun x => (sb x + se x + sc x, sd x))).H = H_Bd :=
    (eq_of_sym_eq hμ₅_swapAB (fun x => (sa x + se x + sc x, sd x)) _ (fun _ => rfl)).trans
      (eq_of_sym_eq hμ₅_swapDE (fun x => (sa x + sd x + sc x, se x)) _ (fun _ => rfl))
  have sym_bPdPc_e : (μ₅.map (fun x => (sb x + sd x + sc x, se x))).H = H_Bd :=
    eq_of_sym_eq hμ₅_swapAB (fun x => (sa x + sd x + sc x, se x)) _ (fun _ => rfl)
  have sym_aPePc_b : (μ₅.map (fun x => (sa x + se x + sc x, sb x))).H = H_Ba :=
    eq_of_sym_eq hμ₅_swapDE (fun x => (sa x + sd x + sc x, sb x)) _ (fun _ => rfl)
  have sym_a_bPePc : (μ₅.map (fun x => (sa x, sb x + se x + sc x))).H = H_Ba := by
    have h1 : (μ₅.map (fun x => (sa x, sb x + se x + sc x))).H =
        (μ₅.map (fun x => (sb x + se x + sc x, sa x))).H :=
      entropy_map_eq_of_equiv μ₅ _ _
        (fun _ _ _ _ h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1)
        (fun _ _ _ _ h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1)
    have h2 : (μ₅.map (fun x => (sb x + se x + sc x, sa x))).H =
        (μ₅.map (fun x => (sa x + se x + sc x, sb x))).H :=
      eq_of_sym_eq hμ₅_swapAB (fun x => (sa x + se x + sc x, sb x)) _ (fun _ => rfl)
    exact h1.trans (h2.trans sym_aPePc_b)
  have sym_bd_ePc : (μ₅.map (fun x => (sb x, sd x, se x + sc x))).H = H_a_d_dc := by
    have h1 : (μ₅.map (fun x => (sb x, sd x, se x + sc x))).H =
        (μ₅.map (fun x => (sb x, se x + sc x, sd x))).H :=
      entropy_map_eq_of_equiv μ₅ _ _
        (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h3⟩; exact Prod.ext h1 (Prod.ext h3 h2))
        (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h3⟩; exact Prod.ext h1 (Prod.ext h3 h2))
    have h2 : (μ₅.map (fun x => (sb x, se x + sc x, sd x))).H =
        (μ₅.map (fun x => (sa x, se x + sc x, sd x))).H :=
      eq_of_sym_eq hμ₅_swapAB (fun x => (sa x, se x + sc x, sd x)) _ (fun _ => rfl)
    have h3 : (μ₅.map (fun x => (sa x, se x + sc x, sd x))).H = H_a_d_dc :=
      eq_of_sym_eq hμ₅_swapDE (fun x => (sa x, sd x + sc x, se x)) _ (fun _ => rfl)
    exact h1.trans (h2.trans h3)
  have sym_aPc_bd : (μ₅.map (fun x => (sa x + sc x, sb x, sd x))).H = H_ac_a_d := by
    have h1 : (μ₅.map (fun x => (sa x + sc x, sb x, sd x))).H =
        (μ₅.map (fun x => (sb x, sa x + sc x, sd x))).H :=
      entropy_map_eq_of_equiv μ₅ _ _
        (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h3⟩; exact Prod.ext h2 (Prod.ext h1 h3))
        (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨h1, h2, h3⟩; exact Prod.ext h2 (Prod.ext h1 h3))
    have h2 : (μ₅.map (fun x => (sb x, sa x + sc x, sd x))).H = H_ac_a_d :=
      eq_of_sym_eq hμ₅_swapAB (fun x => (sa x, sb x + sc x, sd x)) _ (fun _ => rfl)
    exact h1.trans h2
  have sym_a_bPc_e : (μ₅.map (fun x => (sa x, sb x + sc x, se x))).H = H_ac_a_d :=
    eq_of_sym_eq hμ₅_swapDE (fun x => (sa x, sb x + sc x, sd x)) _ (fun _ => rfl)
  have sym_aPbPc_d : (μ₅.map (fun x => (sa x + sb x + sc x, sd x))).H = H_aPbPc_d :=
    eq_of_sym_eq hμ₅_swapDE (fun x => (sa x + sb x + sc x, se x)) _ (fun _ => rfl)
  have sym_a_bPc : (μ₅.map (fun x => (sa x, sb x + sc x))).H = H_ac_a := by
    have h1 : (μ₅.map (fun x => (sa x, sb x + sc x))).H =
        (μ₅.map (fun x => (sb x + sc x, sa x))).H :=
      entropy_map_eq_of_equiv μ₅ _ _
        (fun _ _ _ _ h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1)
        (fun _ _ _ _ h => by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1)
    have h2 : (μ₅.map (fun x => (sb x + sc x, sa x))).H = H_ac_a :=
      eq_of_sym_eq hμ₅_swapAB (fun x => (sa x + sc x, sb x)) _ (fun _ => rfl)
    exact h1.trans h2
  have sym_a_dPePc : (μ₅.map (fun x => (sa x, sd x + se x + sc x))).H = H_a_dPePc :=
    eq_of_sym_eq hμ₅_swapAB (fun x => (sb x, sd x + se x + sc x)) _ (fun _ => rfl)

  have i01 : H_dc ≤ Hc + Hd :=
    entropy_subadd μ₅ sc sd (fun x => (sd x, sc x))
      (fun _ _ _ _ h1 h2 => Prod.ext h2 h1)
  have i02 : H_ac ≤ Hc + Ha :=
    entropy_subadd μ₅ sc sa (fun x => (sa x, sc x))
      (fun _ _ _ _ h1 h2 => Prod.ext h2 h1)
  have i03 : H_Bd ≤ Hd + HB := by
    have h := entropy_subadd μ₅ se (fun x => sa x + sd x + sc x)
      (fun x => (sa x + sd x + sc x, se x)) (fun _ _ _ _ h1 h2 => Prod.ext h2 h1)
    linarith only [h, sym_e]
  have i04 : H_abc ≤ Ha + H_ac := by
    have h := entropy_subadd μ₅ sb (fun x => (sa x, sc x)) (fun x => (sa x, sb x, sc x))
      (fun _ _ _ _ hb h2 => by
        obtain ⟨ha, hc⟩ := Prod.mk.inj h2
        exact Prod.ext ha (Prod.ext hb hc))
    linarith only [h, sym_b]
  have i05 : H3 + H_aPc ≤ H_ac + H_ac_d := by
    have h := common_function_ineq μ₅
      (fun x => (sb x, sc x)) (fun x => (sb x + sc x, se x))
      (fun x => sb x + sc x) (fun x => (sb x, se x, sc x))
      (fun _ _ _ _ h => by obtain ⟨hb, hc⟩ := Prod.mk.inj h; exact congrArg₂ (· + ·) hb hc)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨hb, hc⟩ := Prod.mk.inj h1
        have he := (Prod.mk.inj h2).2
        exact Prod.ext hb (Prod.ext he hc))
    linarith only [h, sym_bec, sym_bPc, sym_bc, sym_bPc_e]
  have i06 : H4v + H_ac_d ≤ H3 + H_ac_de := by
    have h := common_function_ineq μ₅
      (fun x => (sb x, se x, sc x)) (fun x => (sb x + sc x, sd x, se x))
      (fun x => (sb x + sc x, se x)) (fun x => (sb x, sd x, se x, sc x))
      (fun _ _ _ _ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨hb, he, hc⟩
        exact Prod.ext (congrArg₂ (· + ·) hb hc) he)
      (fun _ _ _ _ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨hbc, _, he⟩
        exact Prod.ext hbc he)
      (fun _ _ _ _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hb, he, hc⟩; rcases h2 with ⟨_, hd, _⟩
        exact Prod.ext hb (Prod.ext hd (Prod.ext he hc)))
    linarith only [h, sym_bdec, sym_bPc_e, sym_bec]
  have i07 : H_a_d_dc ≤ H_dPePc + HB := by
    apply entropy_subadd μ₅ (fun x => sd x + se x + sc x) (fun x => sa x + sd x + sc x)
    intro x hx y hy h1 h2
    have hdiff : sa x - se x = sa y - se y := by
      have := congrArg₂ (· - ·) h2 h1
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    obtain ⟨ha, he⟩ := hdec_ae x hx y hy hdiff
    have hdc : sd x + sc x = sd y + sc y := by
      have h2' : sa x + (sd x + sc x) = sa y + (sd y + sc y) := by
        simpa [add_assoc] using h2
      rw [ha] at h2'; exact add_left_cancel h2'
    exact Prod.ext ha (Prod.ext hdc he)
  have i08 : H_Ba ≤ Ha + HB := by
    have h := entropy_subadd μ₅ sb (fun x => sa x + sd x + sc x)
      (fun x => (sa x + sd x + sc x, sb x)) (fun _ _ _ _ h1 h2 => Prod.ext h2 h1)
    linarith only [h, sym_b]
  have i09 : H_a_dPePc ≤ Ha + H_aPdPePc := by
    have h := entropy_subadd μ₅ sb (fun x => sb x + sd x + se x + sc x)
      (fun x => (sb x, sd x + se x + sc x))
      (fun x _ y _ h1 h2 => by
        have h3 : sb x + (sd x + se x + sc x) = sb y + (sd y + se y + sc y) := by
          simpa [add_assoc] using h2
        rw [h1] at h3
        exact Prod.ext h1 (add_left_cancel h3))
    linarith only [h, sym_b]
  have i10 : H5 + HG ≤ H_a_d_dc + H_ac_a_d := by
    have h := common_function_ineq μ₅
      (fun x => (sb x, sd x, se x + sc x)) (fun x => (sa x + sc x, sb x, sd x))
      (fun x => (sb x, sd x)) id
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨hb, hd, _⟩; exact Prod.ext hb hd)
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨_, hb, hd⟩; exact Prod.ext hb hd)
      (fun x hx y hy h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hb, hd, hec⟩; rcases h2 with ⟨hac, _, _⟩
        have hdiff : sa x - se x = sa y - se y := by
          have := congrArg₂ (· - ·) hac hec
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        obtain ⟨ha, he⟩ := hdec_ae x hx y hy hdiff
        have hc : sc x = sc y := by rw [ha] at hac; exact add_left_cancel hac
        rcases x with ⟨xa, xb, xd, xe, xc⟩; rcases y with ⟨ya, yb, yd, ye, yc⟩
        dsimp only [sa, sb, sd, se, sc] at ha hb hd he hc
        subst ha hb hd he hc; rfl)
    rw [map_id] at h
    linarith only [h, sym_bd, sym_bd_ePc, sym_aPc_bd]
  have i11 : H_ac_de + H_aPdPePc ≤ H_Bd + H_Bd := by
    have h := common_function_ineq μ₅
      (fun x => (sb x + se x + sc x, sd x)) (fun x => (sb x + sd x + sc x, se x))
      (fun x => sb x + sd x + se x + sc x) (fun x => (sb x + sc x, sd x, se x))
      (fun _ _ _ _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have := congrArg₂ (· + ·) h1 h2
        simpa [add_assoc, add_comm, add_left_comm] using this)
      (fun _ _ _ _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have := congrArg₂ (· + ·) h1 h2
        simpa [add_assoc, add_comm, add_left_comm] using this)
      (fun x _ y _ h1 h2 => by
        obtain ⟨h1a, hd⟩ := Prod.mk.inj h1
        obtain ⟨_, he⟩ := Prod.mk.inj h2
        have hbc : sb x + sc x = sb y + sc y := by
          have h1a' : (sb x + sc x) + se x = (sb y + sc y) + se y := by
            simpa [add_assoc, add_comm, add_left_comm] using h1a
          rw [he] at h1a'; exact add_right_cancel h1a'
        exact Prod.ext hbc (Prod.ext hd he))
    linarith only [h, sym_bPePc_d, sym_bPdPc_e]
  have i12 : H3 ≤ H_dPc + H_aPc := by
    have h := entropy_subadd μ₅ (fun x => se x + sc x) (fun x => sa x + sc x)
      (fun x => (sa x, se x, sc x))
      (fun x hx y hy h1 h2 => by
        have hdiff : sa x - se x = sa y - se y := by
          have := congrArg₂ (· - ·) h2 h1
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        obtain ⟨ha, he⟩ := hdec_ae x hx y hy hdiff
        have hc : sc x = sc y := by rw [ha] at h2; exact add_left_cancel h2
        exact Prod.ext ha (Prod.ext he hc))
    linarith only [h, sym_aec, sym_ePc]
  have i13 : H5 + H_dec ≤ H4v + H4v := by
    have h := common_function_ineq μ₅
      (fun x => (sb x, sd x, se x, sc x)) (fun x => (sa x, sd x, se x, sc x))
      (fun x => (sd x, se x, sc x)) id
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
      (fun x _ y _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1
        rcases h1 with ⟨hb, hd, he, hc⟩
        have ha := (Prod.mk.inj h2).1
        rcases x with ⟨xa, xb, xd, xe, xc⟩; rcases y with ⟨ya, yb, yd, ye, yc⟩
        dsimp only [sa, sb, sd, se, sc] at ha hb hd he hc
        subst ha hb hd he hc; rfl)
    rw [map_id] at h
    linarith only [h, sym_bdec]
  have i14 : H_aPbPc_d ≤ Hd + H_aPbPdPc := by
    have h := entropy_subadd μ₅ se (fun x => sa x + sb x + se x + sc x)
      (fun x => (sa x + sb x + sc x, se x))
      (fun x _ y _ h1 h2 => by
        have h3 : (sa x + sb x + sc x) + se x = (sa y + sb y + sc y) + se y := by
          simpa [add_assoc, add_comm, add_left_comm] using h2
        rw [h1] at h3
        exact Prod.ext (add_right_cancel h3) h1)
    linarith only [h, sym_e]
  have i15 : H4u + H_dPc ≤ H_dc + H_ab_dc := by
    have h := common_function_ineq μ₅
      (fun x => (se x, sc x)) (fun x => (sa x, sb x, se x + sc x))
      (fun x => se x + sc x) (fun x => (sa x, sb x, se x, sc x))
      (fun _ _ _ _ h => by obtain ⟨he, hc⟩ := Prod.mk.inj h; exact congrArg₂ (· + ·) he hc)
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨_, _, hec⟩; exact hec)
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨he, hc⟩ := Prod.mk.inj h1
        simp only [Prod.mk.injEq] at h2; rcases h2 with ⟨ha, hb, _⟩
        exact Prod.ext ha (Prod.ext hb (Prod.ext he hc)))
    linarith only [h, sym_abec, sym_ePc, sym_ec]
  have i16 : H5 + H_dPePc ≤ H_dec + H_ab_decS := by
    have h := common_function_ineq μ₅
      (fun x => (sd x, se x, sc x)) (fun x => (sa x, sb x, sd x + se x + sc x))
      (fun x => sd x + se x + sc x) id
      (fun _ _ _ _ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨hd, he, hc⟩
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hd he) hc)
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨_, _, hs⟩; exact hs)
      (fun x _ y _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hd, he, hc⟩; rcases h2 with ⟨ha, hb, _⟩
        rcases x with ⟨xa, xb, xd, xe, xc⟩; rcases y with ⟨ya, yb, yd, ye, yc⟩
        dsimp only [sa, sb, sd, se, sc] at ha hb hd he hc
        subst ha hb hd he hc; rfl)
    rw [map_id] at h
    linarith only [h]
  have i17 : H_ac_a ≤ Ha + H_aPc := by
    have h := entropy_subadd μ₅ sb (fun x => sa x + sc x) (fun x => (sa x + sc x, sb x))
      (fun _ _ _ _ h1 h2 => Prod.ext h2 h1)
    linarith only [h, sym_b]
  have i18 : H_ab_decS + H_dPePc ≤ H_a_dPePc + H_a_dPePc := by
    have h := common_function_ineq μ₅
      (fun x => (sb x, sd x + se x + sc x)) (fun x => (sa x, sd x + se x + sc x))
      (fun x => sd x + se x + sc x) (fun x => (sa x, sb x, sd x + se x + sc x))
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨hb, hs⟩ := Prod.mk.inj h1
        have ha := (Prod.mk.inj h2).1
        exact Prod.ext ha (Prod.ext hb hs))
    linarith only [h, sym_a_dPePc]
  have i19 : H_ac_a_d ≤ HB + H_aPbPc := by
    have h := entropy_subadd μ₅ (fun x => sb x + se x + sc x) (fun x => sa x + sb x + sc x)
      (fun x => (sa x, sb x + sc x, se x))
      (fun x hx y hy h1 h2 => by
        have hdiff : sa x - se x = sa y - se y := by
          have := congrArg₂ (· - ·) h2 h1
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        obtain ⟨ha, he⟩ := hdec_ae x hx y hy hdiff
        have hbc : sb x + sc x = sb y + sc y := by
          have h2' : sa x + (sb x + sc x) = sa y + (sb y + sc y) := by
            simpa [add_assoc] using h2
          rw [ha] at h2'; exact add_left_cancel h2'
        exact Prod.ext ha (Prod.ext hbc he))
    linarith only [h, sym_a_bPc_e, sym_bPePc]
  have i20 : H_ac_a_d + H_aPbPc ≤ H_ac_a + H_aPbPc_d := by
    have h := common_function_ineq μ₅
      (fun x => (sa x, sb x + sc x)) (fun x => (sa x + sb x + sc x, sd x))
      (fun x => sa x + sb x + sc x) (fun x => (sa x, sb x + sc x, sd x))
      (fun _ _ _ _ h => by
        obtain ⟨ha, hbc⟩ := Prod.mk.inj h
        have := congrArg₂ (· + ·) ha hbc
        simpa [add_assoc] using this)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨ha, hbc⟩ := Prod.mk.inj h1
        have hd := (Prod.mk.inj h2).2
        exact Prod.ext ha (Prod.ext hbc hd))
    linarith only [h, sym_a_bPc, sym_aPbPc_d]
  have i21 : H_ab_dc + H_aPbPdPc ≤ H_Ba + H_Ba := by
    have h := common_function_ineq μ₅
      (fun x => (sa x, sb x + se x + sc x)) (fun x => (sa x + se x + sc x, sb x))
      (fun x => sa x + sb x + se x + sc x) (fun x => (sa x, sb x, se x + sc x))
      (fun _ _ _ _ h => by
        obtain ⟨ha, h2⟩ := Prod.mk.inj h
        have := congrArg₂ (· + ·) ha h2
        simpa [add_assoc] using this)
      (fun _ _ _ _ h => by
        obtain ⟨h1, hb⟩ := Prod.mk.inj h
        have := congrArg₂ (· + ·) h1 hb
        simpa [add_assoc, add_comm, add_left_comm] using this)
      (fun x _ y _ h1 h2 => by
        have ha := (Prod.mk.inj h1).1
        obtain ⟨h2a, hb⟩ := Prod.mk.inj h2
        have hec : se x + sc x = se y + sc y := by
          have h2a' : sa x + (se x + sc x) = sa y + (se y + sc y) := by
            simpa [add_assoc] using h2a
          rw [ha] at h2a'; exact add_left_cancel h2a'
        exact Prod.ext ha (Prod.ext hb hec))
    linarith only [h, sym_a_bPePc, sym_aPePc_b]
  have hmain : 2 * HG + 19 * H3 ≤ 9 * HB + 15 * Ha + 16 * Hc + 15 * Hd := by
    linarith only [i01, i02, i03, i04, i05, i06, i07, i08, i09, i10,
      i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21, hCI1, hCI2]
  have hmain' : 6 * HG + 3 * Hc ≤ 9 * HB + 15 * (Ha + Hd - HG) + 19 * (HG + Hc - H3) := by
    linarith only [hmain]
  simpa only [HG, Hc, HB, Ha, Hd, H3, hH_G, hH_c, hH_B, hH_a, hH_d, hH_3] using hmain'

end Square

end SumDiffExponent
