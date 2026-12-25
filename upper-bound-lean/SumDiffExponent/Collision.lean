module

public import SumDiffExponent.Entropy
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel


namespace SumDiffExponent

open scoped Pointwise
open FinDist

section Collision

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private abbrev Col3 (G : Type*) := G × G × G
private abbrev Col5 (G : Type*) := G × G × G × G × G
private abbrev Col6 (G : Type*) := G × G × G × G × G × G

private def tb (x : Col6 G) : G := x.1
private def tc (x : Col6 G) : G := x.2.1
private def td (x : Col6 G) : G := x.2.2.1
private def te (x : Col6 G) : G := x.2.2.2.1
private def ta (x : Col6 G) : G := x.2.2.2.2.1
private def tz (x : Col6 G) : G := x.2.2.2.2.2

public lemma exists_diff_graph (A : Finset G) (hA : A.Nonempty) :
    ∃ Γ : Finset (G × G),
      Γ.Nonempty ∧
      Γ.card = (A - A).card ∧
      (∀ p ∈ Γ, p.1 ∈ A ∧ p.2 ∈ A) ∧
      (∀ p ∈ Γ, ∀ q ∈ Γ, p.1 - p.2 = q.1 - q.2 → p = q) := by
  classical
  have hmem : ∀ δ ∈ A - A, ∃ p ∈ A ×ˢ A, p.1 - p.2 = δ := by
    intro δ hδ
    rw [Finset.mem_sub] at hδ
    obtain ⟨u, hu, v, hv, rfl⟩ := hδ
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩
  choose rep hrep_mem hrep_eq using hmem
  let Γ : Finset (G × G) := (A - A).attach.image (fun x => rep x.1 x.2)
  have hsub_ne : (A - A).Nonempty := by
    obtain ⟨x, hx⟩ := hA
    exact ⟨x - x, Finset.sub_mem_sub hx hx⟩
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · exact hsub_ne.attach.image _
  · rw [Finset.card_image_of_injOn]
    · exact Finset.card_attach
    · intro x _ y _ hxy
      dsimp only at hxy
      apply Subtype.ext
      rw [← hrep_eq x.1 x.2, ← hrep_eq y.1 y.2, hxy]
  · intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, _, rfl⟩ := hp
    exact Finset.mem_product.mp (hrep_mem x.1 x.2)
  · intro p hp q hq hdiff
    rw [Finset.mem_image] at hp hq
    obtain ⟨x, _, rfl⟩ := hp
    obtain ⟨y, _, rfl⟩ := hq
    have hxy : x.1 = y.1 := by rw [← hrep_eq x.1 x.2, ← hrep_eq y.1 y.2, hdiff]
    have : x = y := Subtype.ext hxy
    subst this; rfl

public theorem collision_shift_exists
    (A : Finset G) (Γ : Finset (G × G)) (hΓne : Γ.Nonempty)
    (hΓA : ∀ p ∈ Γ, p.1 ∈ A ∧ p.2 ∈ A)
    (hΓdec : ∀ p ∈ Γ, ∀ q ∈ Γ, p.1 - p.2 = q.1 - q.2 → p = q) :
    let μ_cd := FinDist.uniform Γ hΓne
    let L := Real.log (A.card : ℝ)
    let g := Real.log (Γ.card : ℝ)
    let s := Real.log ((A + A).card : ℝ)
    let u := L - (μ_cd.map Prod.fst).H
    let v := L - (μ_cd.map Prod.snd).H
    let i := (μ_cd.map Prod.fst).H + (μ_cd.map Prod.snd).H - g
    let σ := 2 * L - g
    let θ := 2 * s - L - g
    ∃ μ_Bp : FinDist (G × G),
      μ_Bp.map Prod.fst = μ_cd.map (fun x => x.1 + x.2) ∧
      (∀ x ∈ μ_Bp.support, x.1 + x.2 ∈ A + A) ∧
      (let η := (μ_Bp.map Prod.fst).H + (μ_Bp.map Prod.snd).H - μ_Bp.H
       η ≤ 9 * σ + 9 * i + 6 * θ - 2 * v - u ∧
       L + 2 * η - 7 * σ - 8 * i - 5 * θ + 2 * v ≤ (μ_Bp.map Prod.snd).H) := by
  intro μ_cd L g s u v i σ θ
  have hμ_cd_H : μ_cd.H = g := entropy_uniform Γ hΓne
  let J₁ : FinDist ((G × G) × (G × G)) := condJoin μ_cd μ_cd Prod.snd Prod.snd rfl
  let proj₃ : (G × G) × (G × G) → Col3 G := fun p => (p.1.1, p.1.2, p.2.1)
  let μ₃ : FinDist (Col3 G) := J₁.map proj₃
  have hμ₃_H : μ₃.H = 2 * g - (μ_cd.map Prod.snd).H := by
    have h1 := entropy_map_eq_of_equiv J₁ proj₃ id
      (fun p hp q hq h => by
        rw [condJoin_mem_support] at hp hq
        rcases p with ⟨⟨c₁, d₁⟩, ⟨z₁, d₁'⟩⟩; rcases q with ⟨⟨c₂, d₂⟩, ⟨z₂, d₂'⟩⟩
        have hp1 : d₁ = d₁' := hp.2.2; have hq1 : d₂ = d₂' := hq.2.2
        dsimp only [proj₃] at h
        have hc := congrArg Prod.fst h; have hd := congrArg (fun t => t.2.1) h
        have hz := congrArg (fun t => t.2.2) h
        subst hc hd hz hp1 hq1; rfl)
      (fun _ _ _ _ h => congrArg proj₃ h)
    rw [map_id] at h1
    have h2 := condJoin_entropy μ_cd μ_cd Prod.snd Prod.snd rfl
    linarith
  have hμ₃_cd : μ₃.map (fun x => (x.1, x.2.1)) = μ_cd := by
    dsimp only [μ₃]; rw [map_comp]
    have hcongr : J₁.map ((fun x : Col3 G => (x.1, x.2.1)) ∘ proj₃) = J₁.map Prod.fst := by
      apply FinDist.map_congr; intro p _; rfl
    rw [hcongr, condJoin_fst]
  have hμ₃_zd : μ₃.map (fun x => (x.2.2, x.2.1)) = μ_cd := by
    dsimp only [μ₃]; rw [map_comp]
    have hcongr : J₁.map ((fun x : Col3 G => (x.2.2, x.2.1)) ∘ proj₃) = J₁.map Prod.snd := by
      apply FinDist.map_congr; intro p hp
      rw [condJoin_mem_support] at hp
      exact Prod.ext rfl hp.2.2
    rw [hcongr, condJoin_snd]
  let π₂ : Col3 G → G × G := fun x => (x.2.2, x.1 + x.2.1)
  let J₂ : FinDist (Col3 G × Col3 G) := condJoin μ₃ μ₃ π₂ π₂ rfl
  let proj₅ : Col3 G × Col3 G → Col5 G := fun p => (p.2.1, p.1.1, p.1.2.1, p.2.2.1, p.1.2.2)
  let μ₅ : FinDist (Col5 G) := J₂.map proj₅
  have hμ₅_H : μ₅.H = 2 * μ₃.H - (μ₃.map π₂).H := by
    have h1 := entropy_map_eq_of_equiv J₂ proj₅ id
      (fun p hp q hq h => by
        rw [condJoin_mem_support] at hp hq
        rcases p with ⟨⟨c₁, d₁, z₁⟩, ⟨b₁, e₁, z₁'⟩⟩; rcases q with ⟨⟨c₂, d₂, z₂⟩, ⟨b₂, e₂, z₂'⟩⟩
        have hpz : z₁ = z₁' := congrArg Prod.fst hp.2.2
        have hqz : z₂ = z₂' := congrArg Prod.fst hq.2.2
        dsimp only [proj₅] at h
        have hb := congrArg Prod.fst h; have hc := congrArg (fun t => t.2.1) h
        have hd := congrArg (fun t => t.2.2.1) h; have he := congrArg (fun t => t.2.2.2.1) h
        have hz := congrArg (fun t => t.2.2.2.2) h
        subst hb hc hd he hz hpz hqz; rfl)
      (fun _ _ _ _ h => congrArg proj₅ h)
    rw [map_id] at h1
    have h2 := condJoin_entropy μ₃ μ₃ π₂ π₂ rfl
    linarith
  have hμ₅_swap : μ₅.map (fun x => (x.2.1, x.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)) = μ₅ := by
    dsimp only [μ₅]; rw [map_comp]
    have hcongr : J₂.map ((fun x : Col5 G => (x.2.1, x.1, x.2.2.2.1, x.2.2.1, x.2.2.2.2)) ∘ proj₅) =
        J₂.map (proj₅ ∘ Prod.swap) := by
      apply FinDist.map_congr; intro p hp
      rw [condJoin_mem_support] at hp
      have hz : p.1.2.2 = p.2.2.2 := congrArg Prod.fst hp.2.2
      simp only [Function.comp_apply, proj₅, Prod.swap, hz]
    rw [hcongr, ← map_comp, condJoin_swap]
  have hμ₅_cdz : μ₅.map (fun x => (x.2.1, x.2.2.1, x.2.2.2.2)) = μ₃ := by
    dsimp only [μ₅]; rw [map_comp]
    have hcongr : J₂.map ((fun x : Col5 G => (x.2.1, x.2.2.1, x.2.2.2.2)) ∘ proj₅) =
        J₂.map Prod.fst := by
      apply FinDist.map_congr; intro p _; rfl
    rw [hcongr, condJoin_fst]
  have hμ₅_bez : μ₅.map (fun x => (x.1, x.2.2.2.1, x.2.2.2.2)) = μ₃ := by
    dsimp only [μ₅]; rw [map_comp]
    have hcongr : J₂.map ((fun x : Col5 G => (x.1, x.2.2.2.1, x.2.2.2.2)) ∘ proj₅) =
        J₂.map Prod.snd := by
      apply FinDist.map_congr; intro p hp
      rw [condJoin_mem_support] at hp
      have hz : p.1.2.2 = p.2.2.2 := congrArg Prod.fst hp.2.2
      simp only [Function.comp_apply, proj₅, hz]
    rw [hcongr, condJoin_snd]
  let π₃L : Col5 G → G × G := fun x => (x.2.1, x.2.2.2.2)
  let π₃R : Col3 G → G × G := fun x => (x.1, x.2.2)
  have hπ₃ : μ₅.map π₃L = μ₃.map π₃R := by
    have : π₃L = π₃R ∘ (fun x : Col5 G => (x.2.1, x.2.2.1, x.2.2.2.2)) := rfl
    rw [this, ← map_comp, hμ₅_cdz]
  let J₃ : FinDist (Col5 G × Col3 G) := condJoin μ₅ μ₃ π₃L π₃R hπ₃
  let proj₆ : Col5 G × Col3 G → Col6 G :=
    fun p => (p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.2.2.1, p.1.2.2.2.2)
  let μ_T : FinDist (Col6 G) := J₃.map proj₆
  have hμ_T_H : μ_T.H = μ₅.H + μ₃.H - (μ₃.map π₃R).H := by
    have h1 := entropy_map_eq_of_equiv J₃ proj₆ id
      (fun p hp q hq h => by
        rw [condJoin_mem_support] at hp hq
        rcases p with ⟨⟨b₁, c₁, d₁, e₁, z₁⟩, ⟨c₁', a₁, z₁'⟩⟩
        rcases q with ⟨⟨b₂, c₂, d₂, e₂, z₂⟩, ⟨c₂', a₂, z₂'⟩⟩
        have hpc : c₁ = c₁' := congrArg Prod.fst hp.2.2
        have hpz : z₁ = z₁' := congrArg Prod.snd hp.2.2
        have hqc : c₂ = c₂' := congrArg Prod.fst hq.2.2
        have hqz : z₂ = z₂' := congrArg Prod.snd hq.2.2
        dsimp only [proj₆] at h
        have hb := congrArg Prod.fst h; have hc := congrArg (fun t => t.2.1) h
        have hd := congrArg (fun t => t.2.2.1) h; have he := congrArg (fun t => t.2.2.2.1) h
        have ha := congrArg (fun t => t.2.2.2.2.1) h; have hz := congrArg (fun t => t.2.2.2.2.2) h
        subst hb hc hd he ha hz hpc hpz hqc hqz; rfl)
      (fun _ _ _ _ h => congrArg proj₆ h)
    rw [map_id] at h1
    have h2 := condJoin_entropy μ₅ μ₃ π₃L π₃R hπ₃
    rw [hπ₃] at h2
    linarith
  have hT_Qz : μ_T.map (fun x => (tb x, tc x, td x, te x, tz x)) = μ₅ := by
    dsimp only [μ_T]; rw [map_comp]
    have hcongr : J₃.map ((fun x : Col6 G => (tb x, tc x, td x, te x, tz x)) ∘ proj₆) =
        J₃.map Prod.fst := by apply FinDist.map_congr; intro p _; rfl
    rw [hcongr, condJoin_fst]
  have hT_caz : μ_T.map (fun x => (tc x, ta x, tz x)) = μ₃ := by
    dsimp only [μ_T]; rw [map_comp]
    have hcongr : J₃.map ((fun x : Col6 G => (tc x, ta x, tz x)) ∘ proj₆) =
        J₃.map Prod.snd := by
      apply FinDist.map_congr; intro p hp
      rw [condJoin_mem_support] at hp
      have hp' : (p.1.2.1, p.1.2.2.2.2) = (p.2.1, p.2.2.2) := hp.2.2
      simp only [Prod.mk.injEq] at hp'
      rcases hp' with ⟨hc, hz⟩
      simp only [Function.comp_apply, proj₆, tc, ta, tz, hc, hz]
    rw [hcongr, condJoin_snd]
  have hT_cdz : μ_T.map (fun x => (tc x, td x, tz x)) = μ₃ := by
    have : (fun x : Col6 G => (tc x, td x, tz x)) =
        (fun y : Col5 G => (y.2.1, y.2.2.1, y.2.2.2.2)) ∘
        (fun x : Col6 G => (tb x, tc x, td x, te x, tz x)) := rfl
    rw [this, ← map_comp, hT_Qz, hμ₅_cdz]
  have hT_bez : μ_T.map (fun x => (tb x, te x, tz x)) = μ₃ := by
    have : (fun x : Col6 G => (tb x, te x, tz x)) =
        (fun y : Col5 G => (y.1, y.2.2.2.1, y.2.2.2.2)) ∘
        (fun x : Col6 G => (tb x, tc x, td x, te x, tz x)) := rfl
    rw [this, ← map_comp, hT_Qz, hμ₅_bez]
  have hT_cd : μ_T.map (fun x => (tc x, td x)) = μ_cd := by
    have : (fun x : Col6 G => (tc x, td x)) =
        (fun y : Col3 G => (y.1, y.2.1)) ∘ (fun x : Col6 G => (tc x, td x, tz x)) := rfl
    rw [this, ← map_comp, hT_cdz, hμ₃_cd]
  have hT_be : μ_T.map (fun x => (tb x, te x)) = μ_cd := by
    have : (fun x : Col6 G => (tb x, te x)) =
        (fun y : Col3 G => (y.1, y.2.1)) ∘ (fun x : Col6 G => (tb x, te x, tz x)) := rfl
    rw [this, ← map_comp, hT_bez, hμ₃_cd]
  have hT_ca : μ_T.map (fun x => (tc x, ta x)) = μ_cd := by
    have : (fun x : Col6 G => (tc x, ta x)) =
        (fun y : Col3 G => (y.1, y.2.1)) ∘ (fun x : Col6 G => (tc x, ta x, tz x)) := rfl
    rw [this, ← map_comp, hT_caz, hμ₃_cd]
  have hT_zd : μ_T.map (fun x => (tz x, td x)) = μ_cd := by
    have : (fun x : Col6 G => (tz x, td x)) =
        (fun y : Col3 G => (y.2.2, y.2.1)) ∘ (fun x : Col6 G => (tc x, td x, tz x)) := rfl
    rw [this, ← map_comp, hT_cdz, hμ₃_zd]
  have hT_ze : μ_T.map (fun x => (tz x, te x)) = μ_cd := by
    have : (fun x : Col6 G => (tz x, te x)) =
        (fun y : Col3 G => (y.2.2, y.2.1)) ∘ (fun x : Col6 G => (tb x, te x, tz x)) := rfl
    rw [this, ← map_comp, hT_bez, hμ₃_zd]
  have hT_za : μ_T.map (fun x => (tz x, ta x)) = μ_cd := by
    have : (fun x : Col6 G => (tz x, ta x)) =
        (fun y : Col3 G => (y.2.2, y.2.1)) ∘ (fun x : Col6 G => (tc x, ta x, tz x)) := rfl
    rw [this, ← map_comp, hT_caz, hμ₃_zd]
  have hT_sum : ∀ x ∈ μ_T.support, tb x + te x = tc x + td x := by
    intro x hx
    have hx5 : (tb x, tc x, td x, te x, tz x) ∈ μ₅.support := by
      rw [← hT_Qz, map_support]; exact Finset.mem_image_of_mem _ hx
    rw [map_support, Finset.mem_image] at hx5
    obtain ⟨p, hp, hpeq⟩ := hx5
    rw [condJoin_mem_support] at hp
    rcases p with ⟨⟨c₁, d₁, z₁⟩, ⟨b₁, e₁, z₁'⟩⟩
    have hsum : c₁ + d₁ = b₁ + e₁ := congrArg Prod.snd hp.2.2
    simp only [proj₅, Prod.mk.injEq] at hpeq
    rcases hpeq with ⟨hb, hc, hd, he, _⟩
    rw [← hb, ← hc, ← hd, ← he, hsum]
  have hmemΓ : ∀ (f : Col6 G → G × G), μ_T.map f = μ_cd → ∀ x ∈ μ_T.support, f x ∈ Γ := by
    intro f hf x hx
    have : f x ∈ (μ_T.map f).support := by rw [map_support]; exact Finset.mem_image_of_mem f hx
    rw [hf, uniform_support] at this
    exact this
  have hT_cd_Γ := hmemΓ _ hT_cd
  have hT_be_Γ := hmemΓ _ hT_be
  have hT_ca_Γ := hmemΓ _ hT_ca
  have hT_zd_Γ := hmemΓ _ hT_zd
  have hT_ze_Γ := hmemΓ _ hT_ze
  have hT_za_Γ := hmemΓ _ hT_za
  have hT_inA : ∀ x ∈ μ_T.support,
      tb x ∈ A ∧ tc x ∈ A ∧ td x ∈ A ∧ te x ∈ A ∧ ta x ∈ A ∧ tz x ∈ A := by
    intro x hx
    have h1 := hΓA _ (hT_be_Γ x hx); have h2 := hΓA _ (hT_cd_Γ x hx)
    have h3 := hΓA _ (hT_za_Γ x hx)
    exact ⟨h1.1, h2.1, h2.2, h1.2, h3.2, h3.1⟩
  have hdec_edge : ∀ (f : Col6 G → G × G), (∀ x ∈ μ_T.support, f x ∈ Γ) →
      ∀ x ∈ μ_T.support, ∀ y ∈ μ_T.support,
      (f x).1 - (f x).2 = (f y).1 - (f y).2 → (f x).1 = (f y).1 ∧ (f x).2 = (f y).2 := by
    intro f hf x hx y hy heq
    have := hΓdec _ (hf x hx) _ (hf y hy) heq
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

  let fp : Col6 G → G := fun x => tb x - tc x
  let fr : Col6 G → G := fun x => tb x - td x
  let fP : Col6 G → G := fun x => ta x + fp x
  let fR : Col6 G → G := fun x => tz x + fp x
  let fJ : Col6 G → G := fun x => tz x + fr x
  let fB : Col6 G → G := fun x => tc x + ta x
  have hfp_alt : ∀ x ∈ μ_T.support, fp x = td x - te x := by
    intro x hx; have h := hT_sum x hx; dsimp only [fp]
    rw [sub_eq_sub_iff_add_eq_add, add_comm (td x)]; exact h
  have hfr_alt : ∀ x ∈ μ_T.support, fr x = tc x - te x := by
    intro x hx; have h := hT_sum x hx; dsimp only [fr]
    rw [sub_eq_sub_iff_add_eq_add]; exact h

  let Hc := (μ_cd.map Prod.fst).H
  let Hd := (μ_cd.map Prod.snd).H
  let Δ := 2 * Hc - (μ₃.map π₃R).H
  let χ := μ₃.H - (μ₃.map π₃R).H
  let ξ := μ₃.H - g
  let T0 := μ₅.H
  let HT := μ_T.H
  let κ := 3 * L + s - HT
  let E := (μ_T.map (fun x => (tz x, tc x, te x))).H
  let Ht := (μ_T.map (fun x => (tc x, te x))).H
  let HM := (μ_T.map (fun x => (ta x, tb x, tc x))).H + (μ_T.map (fun x => (tz x, td x, te x))).H
  let η := (μ_T.map fB).H + (μ_T.map fp).H - (μ_T.map (fun x => (fB x, fp x))).H

  have hH_c : (μ_T.map tc).H = Hc := by
    have : tc = Prod.fst ∘ (fun x : Col6 G => (tc x, td x)) := rfl
    rw [this, ← map_comp, hT_cd]
  have hH_b : (μ_T.map tb).H = Hc := by
    have : tb = Prod.fst ∘ (fun x : Col6 G => (tb x, te x)) := rfl
    rw [this, ← map_comp, hT_be]
  have hH_z : (μ_T.map tz).H = Hc := by
    have : tz = Prod.fst ∘ (fun x : Col6 G => (tz x, td x)) := rfl
    rw [this, ← map_comp, hT_zd]
  have hH_d : (μ_T.map td).H = Hd := by
    have : td = Prod.snd ∘ (fun x : Col6 G => (tc x, td x)) := rfl
    rw [this, ← map_comp, hT_cd]
  have hH_e : (μ_T.map te).H = Hd := by
    have : te = Prod.snd ∘ (fun x : Col6 G => (tb x, te x)) := rfl
    rw [this, ← map_comp, hT_be]
  have hHc_le : Hc ≤ L := entropy_map_le_log_card μ_cd Prod.fst (fun p hp => (hΓA p (by rwa [uniform_support] at hp)).1)
  have hHd_le : Hd ≤ L := entropy_map_le_log_card μ_cd Prod.snd (fun p hp => (hΓA p (by rwa [uniform_support] at hp)).2)
  have hΔ_nonneg : 0 ≤ Δ := by
    have hsub : (μ₃.map π₃R).H ≤ (μ₃.map (fun x => x.1)).H + (μ₃.map (fun x => x.2.2)).H :=
      entropy_subadd μ₃ (fun x => x.1) (fun x => x.2.2) π₃R (fun _ _ _ _ h1 h2 => Prod.ext h1 h2)
    have h1 : (μ₃.map (fun x => x.1)).H = Hc := by
      have : (fun x : Col3 G => x.1) = Prod.fst ∘ (fun x : Col3 G => (x.1, x.2.1)) := rfl
      rw [this, ← map_comp, hμ₃_cd]
    have h2 : (μ₃.map (fun x => x.2.2)).H = Hc := by
      have : (fun x : Col3 G => x.2.2) = Prod.fst ∘ (fun x : Col3 G => (x.2.2, x.2.1)) := rfl
      rw [this, ← map_comp, hμ₃_zd]
    linarith
  have hπ₂_le : (μ₃.map π₂).H ≤ Hc + s := by
    have h1 : (μ₃.map π₂).H ≤ (μ₃.map (fun x => x.2.2)).H + (μ₃.map (fun x => x.1 + x.2.1)).H :=
      entropy_subadd μ₃ (fun x => x.2.2) (fun x => x.1 + x.2.1) π₂
        (fun _ _ _ _ h1 h2 => Prod.ext h1 h2)
    have h2 : (μ₃.map (fun x => x.2.2)).H = Hc := by
      have : (fun x : Col3 G => x.2.2) = Prod.fst ∘ (fun x : Col3 G => (x.2.2, x.2.1)) := rfl
      rw [this, ← map_comp, hμ₃_zd]
    have h3 : (μ₃.map (fun x => x.1 + x.2.1)).H ≤ s := by
      have : (fun x : Col3 G => x.1 + x.2.1) =
          (fun p : G × G => p.1 + p.2) ∘ (fun x : Col3 G => (x.1, x.2.1)) := rfl
      rw [this, ← map_comp, hμ₃_cd]
      exact entropy_map_le_log_card μ_cd (fun p => p.1 + p.2)
        (fun p hp => by
          rw [uniform_support] at hp
          exact Finset.add_mem_add (hΓA p hp).1 (hΓA p hp).2)
    linarith
  have hT0_ge : 4 * g - 2 * Hd - Hc - s ≤ T0 := by linarith only [hμ₅_H, hμ₃_H, hπ₂_le]
  have hHT_eq : HT = T0 + χ := by linarith only [hμ_T_H]
  have hχ_eq : χ = L - v - 2 * i + Δ := by
    dsimp only [χ, Δ, v, i, Hc, Hd]; linarith only [hμ₃_H]
  have hξ_eq : ξ = L - u - i := by
    dsimp only [ξ, u, i, Hc, Hd]; linarith only [hμ₃_H]
  have hκ_le : κ ≤ 2 * σ + 3 * i + θ - Δ := by
    dsimp only [κ, σ, θ, u, v, i, Hc, Hd]
    linarith only [hT0_ge, hHT_eq, hχ_eq]

  have hsum_le_s : ∀ (f₁ f₂ : Col6 G → G),
      (∀ x ∈ μ_T.support, f₁ x ∈ A) → (∀ x ∈ μ_T.support, f₂ x ∈ A) →
      (μ_T.map (fun x => f₁ x + f₂ x)).H ≤ s := fun f₁ f₂ h1 h2 =>
    entropy_map_le_log_card μ_T (fun x => f₁ x + f₂ x)
      (fun x hx => Finset.add_mem_add (h1 x hx) (h2 x hx))

  have hP_lb : (μ_T.map (fun x => (ta x, tb x, tc x))).H ≤ (μ_T.map fP).H + L := by
    have h1 : (μ_T.map (fun x => (ta x, tb x, tc x))).H ≤ (μ_T.map fP).H + (μ_T.map tb).H := by
      apply entropy_subadd μ_T fP tb
      intro x hx y hy h1 h2
      have hdiff : tc x - ta x = tc y - ta y := by
        dsimp only [fP, fp] at h1
        have := congrArg₂ (· - ·) h2 h1
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨hc, ha⟩ := hdec_edge _ hT_ca_Γ x hx y hy hdiff
      exact Prod.ext ha (Prod.ext h2 hc)
    linarith only [h1, hH_b, hHc_le]
  have hR_lb : (μ_T.map (fun x => (tz x, td x, te x))).H ≤ (μ_T.map fR).H + L := by
    have h1 : (μ_T.map (fun x => (tz x, td x, te x))).H ≤ (μ_T.map fR).H + (μ_T.map td).H := by
      apply entropy_subadd μ_T fR td
      intro x hx y hy h1 h2
      have hpx := hfp_alt x hx; have hpy := hfp_alt y hy
      have hdiff : tz x - te x = tz y - te y := by
        dsimp only [fR] at h1
        rw [hpx, hpy] at h1
        have := congrArg₂ (· - ·) h1 h2
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨hz, he⟩ := hdec_edge _ hT_ze_Γ x hx y hy hdiff
      exact Prod.ext hz (Prod.ext h2 he)
    linarith only [h1, hH_d, hHd_le]
  have hPR_bound : HM - 2 * L ≤ (μ_T.map fP).H + (μ_T.map fR).H := by linarith only [hP_lb, hR_lb]

  have hS4_step1 : HT + Ht ≤
      (μ_T.map (fun x => (tc x, te x, fP x))).H + (μ_T.map (fun x => (tc x, te x, fR x))).H := by
    have h := common_function_ineq μ_T
      (fun x => (tc x, te x, fP x)) (fun x => (tc x, te x, fR x))
      (fun x => (tc x, te x)) id
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1)
      (fun x hx y hy h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hc, he, hP⟩
        rcases h2 with ⟨_, _, hR⟩
        have hza : tz x - ta x = tz y - ta y := by
          dsimp only [fP, fR] at hP hR
          have := congrArg₂ (· - ·) hR hP
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
        have hza' := hdec_edge _ hT_za_Γ x hx y hy hza
        dsimp only at hza'
        rcases hza' with ⟨hz, ha⟩
        have hp : fp x = fp y := by dsimp only [fP] at hP; rw [ha] at hP; exact add_left_cancel hP
        have hb : tb x = tb y := by
          dsimp only [fp] at hp; rw [hc] at hp; exact sub_left_inj.mp hp
        have hd : td x = td y := by
          have hpx := hfp_alt x hx; have hpy := hfp_alt y hy
          rw [hpx, hpy, he] at hp
          exact sub_left_inj.mp hp
        rcases x with ⟨xb, xc, xd, xe, xa, xz⟩; rcases y with ⟨yb, yc, yd, ye, ya, yz⟩
        dsimp only [tb, tc, td, te, ta, tz] at ha hb hc hd he hz
        subst ha hb hc hd he hz; rfl)
    rw [map_id] at h
    linarith only [h]
  have hceP : (μ_T.map (fun x => (tc x, te x, fP x))).H + (μ_T.map fP).H ≤
      (μ_T.map (fun x => (tc x, fP x))).H + (μ_T.map (fun x => (te x, fP x))).H := by
    have h := common_function_ineq μ_T
      (fun x => (tc x, fP x)) (fun x => (te x, fP x))
      fP (fun x => (tc x, te x, fP x))
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun _ _ _ _ h1 h2 => by
        exact Prod.ext (Prod.mk.inj h1).1 (Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2))
    linarith
  have hceR : (μ_T.map (fun x => (tc x, te x, fR x))).H + (μ_T.map fR).H ≤
      (μ_T.map (fun x => (tc x, fR x))).H + (μ_T.map (fun x => (te x, fR x))).H := by
    have h := common_function_ineq μ_T
      (fun x => (tc x, fR x)) (fun x => (te x, fR x))
      fR (fun x => (tc x, te x, fR x))
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun _ _ _ _ h1 h2 => by
        exact Prod.ext (Prod.mk.inj h1).1 (Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h1).2))
    linarith
  have hcP_le : (μ_T.map (fun x => (tc x, fP x))).H ≤ L + s := by
    have h1 : (μ_T.map (fun x => (tc x, fP x))).H ≤
        (μ_T.map tc).H + (μ_T.map (fun x => ta x + tb x)).H := by
      apply entropy_subadd μ_T tc (fun x => ta x + tb x)
      intro x _ y _ hc hab
      refine Prod.ext hc ?_
      have hx1 : tc x + fP x = ta x + tb x := by dsimp only [fP, fp]; abel
      have hy1 : tc y + fP y = ta y + tb y := by dsimp only [fP, fp]; abel
      have h3 : tc x + fP x = tc x + fP y := by rw [hx1, hab, ← hy1, hc]
      exact add_left_cancel h3
    have h2 := hsum_le_s ta tb (fun x hx => (hT_inA x hx).2.2.2.2.1) (fun x hx => (hT_inA x hx).1)
    linarith only [h1, h2, hH_c, hHc_le]
  have heP_le : (μ_T.map (fun x => (te x, fP x))).H ≤ L + s := by
    have h1 : (μ_T.map (fun x => (te x, fP x))).H ≤
        (μ_T.map te).H + (μ_T.map (fun x => ta x + td x)).H := by
      apply entropy_subadd μ_T te (fun x => ta x + td x)
      intro x hx y hy he had
      refine Prod.ext he ?_
      have hx1 : te x + fP x = ta x + td x := by dsimp only [fP]; rw [hfp_alt x hx]; abel
      have hy1 : te y + fP y = ta y + td y := by dsimp only [fP]; rw [hfp_alt y hy]; abel
      have h3 : te x + fP x = te x + fP y := by rw [hx1, had, ← hy1, he]
      exact add_left_cancel h3
    have h2 := hsum_le_s ta td (fun x hx => (hT_inA x hx).2.2.2.2.1) (fun x hx => (hT_inA x hx).2.2.1)
    linarith only [h1, h2, hH_e, hHd_le]
  have hcR_le : (μ_T.map (fun x => (tc x, fR x))).H ≤ L + s := by
    have h1 : (μ_T.map (fun x => (tc x, fR x))).H ≤
        (μ_T.map tc).H + (μ_T.map (fun x => tz x + tb x)).H := by
      apply entropy_subadd μ_T tc (fun x => tz x + tb x)
      intro x _ y _ hc hzb
      refine Prod.ext hc ?_
      have hx1 : tc x + fR x = tz x + tb x := by dsimp only [fR, fp]; abel
      have hy1 : tc y + fR y = tz y + tb y := by dsimp only [fR, fp]; abel
      have h3 : tc x + fR x = tc x + fR y := by rw [hx1, hzb, ← hy1, hc]
      exact add_left_cancel h3
    have h2 := hsum_le_s tz tb (fun x hx => (hT_inA x hx).2.2.2.2.2) (fun x hx => (hT_inA x hx).1)
    linarith only [h1, h2, hH_c, hHc_le]
  have heR_le : (μ_T.map (fun x => (te x, fR x))).H ≤ L + s := by
    have h1 : (μ_T.map (fun x => (te x, fR x))).H ≤
        (μ_T.map te).H + (μ_T.map (fun x => tz x + td x)).H := by
      apply entropy_subadd μ_T te (fun x => tz x + td x)
      intro x hx y hy he hzd
      refine Prod.ext he ?_
      have hx1 : te x + fR x = tz x + td x := by dsimp only [fR]; rw [hfp_alt x hx]; abel
      have hy1 : te y + fR y = tz y + td y := by dsimp only [fR]; rw [hfp_alt y hy]; abel
      have h3 : te x + fR x = te x + fR y := by rw [hx1, hzd, ← hy1, he]
      exact add_left_cancel h3
    have h2 := hsum_le_s tz td (fun x hx => (hT_inA x hx).2.2.2.2.2) (fun x hx => (hT_inA x hx).2.2.1)
    linarith only [h1, h2, hH_e, hHd_le]
  have hS4 : HT + Ht ≤ 6 * L + 4 * s - HM := by
    linarith only [hS4_step1, hceP, hceR, hcP_le, heP_le, hcR_le, heR_le, hPR_bound]

  have hE_sym : (μ_T.map (fun x => (tz x, tb x, td x))).H = E := by
    have h1 : μ_T.map (fun x => (tz x, tb x, td x)) =
        μ₅.map (fun y => (y.2.2.2.2, y.1, y.2.2.1)) := by
      have : (fun x : Col6 G => (tz x, tb x, td x)) =
          (fun y : Col5 G => (y.2.2.2.2, y.1, y.2.2.1)) ∘
          (fun x : Col6 G => (tb x, tc x, td x, te x, tz x)) := rfl
      rw [this, ← map_comp, hT_Qz]
    have h2 : μ_T.map (fun x => (tz x, tc x, te x)) =
        μ₅.map (fun y => (y.2.2.2.2, y.2.1, y.2.2.2.1)) := by
      have : (fun x : Col6 G => (tz x, tc x, te x)) =
          (fun y : Col5 G => (y.2.2.2.2, y.2.1, y.2.2.2.1)) ∘
          (fun x : Col6 G => (tb x, tc x, td x, te x, tz x)) := rfl
      rw [this, ← map_comp, hT_Qz]
    dsimp only [E]
    rw [h1, h2]
    have h3 : (fun y : Col5 G => (y.2.2.2.2, y.1, y.2.2.1)) =
        (fun y : Col5 G => (y.2.2.2.2, y.2.1, y.2.2.2.1)) ∘
        (fun y : Col5 G => (y.2.1, y.1, y.2.2.2.1, y.2.2.1, y.2.2.2.2)) := rfl
    rw [h3, ← map_comp, hμ₅_swap]
  have hQz_zr : (μ_T.map (fun x => (tz x, fr x))).H + T0 ≤ 2 * E := by
    have h := common_function_ineq μ_T
      (fun x => (tz x, tc x, te x)) (fun x => (tz x, tb x, td x))
      (fun x => (tz x, fr x)) (fun x => (tb x, tc x, td x, te x, tz x))
      (fun x hx y hy h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨hz, hc, he⟩
        exact Prod.ext hz (by rw [hfr_alt x hx, hfr_alt y hy, hc, he]))
      (fun x _ y _ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨hz, hb, hd⟩
        exact Prod.ext hz (by dsimp only [fr]; rw [hb, hd]))
      (fun _ _ _ _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hz, hc, he⟩
        rcases h2 with ⟨_, hb, hd⟩
        exact Prod.ext hb (Prod.ext hc (Prod.ext hd (Prod.ext he hz))))
    rw [hT_Qz] at h
    linarith only [h, hE_sym]
  have hQz_le_zpr : T0 ≤ (μ_T.map (fun x => (tz x, fp x))).H + (μ_T.map (fun x => (tz x, fr x))).H - Hc := by
    have h := common_function_ineq μ_T
      (fun x => (tz x, fp x)) (fun x => (tz x, fr x))
      tz (fun x => (tb x, tc x, td x, te x, tz x))
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun x hx y hy h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hz, hp⟩; rcases h2 with ⟨_, hr⟩
        have hbe : tb x - te x = tb y - te y := by
          have h1' : fp x + fr x = tb x - te x := by
            rw [hfp_alt x hx]; dsimp only [fr]; abel
          have h2' : fp y + fr y = tb y - te y := by
            rw [hfp_alt y hy]; dsimp only [fr]; abel
          rw [← h1', ← h2', hp, hr]
        have hcd : tc x - td x = tc y - td y := by
          have h1' : fr x - fp x = tc x - td x := by
            dsimp only [fp, fr]; abel
          have h2' : fr y - fp y = tc y - td y := by
            dsimp only [fp, fr]; abel
          rw [← h1', ← h2', hp, hr]
        obtain ⟨hb, he⟩ := hdec_edge _ hT_be_Γ x hx y hy hbe
        obtain ⟨hc, hd⟩ := hdec_edge _ hT_cd_Γ x hx y hy hcd
        exact Prod.ext hb (Prod.ext hc (Prod.ext hd (Prod.ext he hz))))
    rw [hT_Qz] at h
    linarith only [h, hH_z]
  have hS5 : 2 * T0 - 2 * E + Hc ≤ (μ_T.map (fun x => (tz x, fp x))).H := by
    linarith only [hQz_zr, hQz_le_zpr]
  have hzp_le_p : (μ_T.map (fun x => (tz x, fp x))).H ≤ Hc + (μ_T.map fp).H := by
    have h := entropy_subadd μ_T tz fp (fun x => (tz x, fp x)) (fun _ _ _ _ h1 h2 => Prod.ext h1 h2)
    linarith only [h, hH_z]
  have hHp_ge_S5 : 2 * T0 - 2 * E ≤ (μ_T.map fp).H := by linarith only [hS5, hzp_le_p]

  have hTabcz : HT + (μ_T.map (fun x => (tz x, fp x))).H ≤
      (μ_T.map (fun x => (ta x, tb x, tc x, tz x))).H +
      (μ_T.map (fun x => (tz x, td x, te x))).H := by
    have h := common_function_ineq μ_T
      (fun x => (ta x, tb x, tc x, tz x)) (fun x => (tz x, td x, te x))
      (fun x => (tz x, fp x)) id
      (fun _ _ _ _ h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨_, hb, hc, hz⟩
        exact Prod.ext hz (by dsimp only [fp]; rw [hb, hc]))
      (fun x hx y hy h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨hz, hd, he⟩
        exact Prod.ext hz (by rw [hfp_alt x hx, hfp_alt y hy, hd, he]))
      (fun x _ y _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨ha, hb, hc, hz⟩; rcases h2 with ⟨_, hd, he⟩
        rcases x with ⟨xb, xc, xd, xe, xa, xz⟩; rcases y with ⟨yb, yc, yd, ye, ya, yz⟩
        dsimp only [tb, tc, td, te, ta, tz] at ha hb hc hd he hz
        subst ha hb hc hd he hz; rfl)
    rw [map_id] at h
    linarith only [h]
  have habcz_le : (μ_T.map (fun x => (ta x, tb x, tc x, tz x))).H ≤
      (μ_T.map (fun x => (ta x, tb x, tc x))).H + ξ := by
    have h := common_function_ineq μ_T
      (fun x => (ta x, tb x, tc x)) (fun x => (tc x, ta x, tz x))
      (fun x => (tc x, ta x)) (fun x => (ta x, tb x, tc x, tz x))
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨ha, _, hc⟩; exact Prod.ext hc ha)
      (fun _ _ _ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨hc, ha, _⟩; exact Prod.ext hc ha)
      (fun _ _ _ _ h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨ha, hb, hc⟩
        rcases h2 with ⟨_, _, hz⟩
        exact Prod.ext ha (Prod.ext hb (Prod.ext hc hz)))
    rw [hT_ca, hT_caz, hμ_cd_H] at h
    dsimp only [ξ]; linarith only [h]
  have hE_minus_t : E - Ht ≤ ξ := by
    have h := common_function_ineq μ_T
      (fun x => (tc x, te x)) (fun x => (tz x, te x))
      te (fun x => (tz x, tc x, te x))
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun _ _ _ _ h => congrArg Prod.snd h)
      (fun _ _ _ _ h1 h2 => by
        obtain ⟨hc, he⟩ := Prod.mk.inj h1
        have hz := (Prod.mk.inj h2).1
        exact Prod.ext hz (Prod.ext hc he))
    rw [hT_ze, hμ_cd_H] at h
    have hξ2 : g - Hd = ξ := by dsimp only [ξ]; linarith only [hμ₃_H]
    linarith only [h, hH_e, hξ2]
  have hE_ge : 3 * L - 8 * σ - 6 * i - 4 * θ + 2 * Δ + 2 * v + u ≤ E := by
    have h2Et : 4 * HT - 6 * L - 4 * s - 2 * χ + Hc - ξ ≤ 2 * E - Ht := by
      linarith only [hS4, hS5, hTabcz, habcz_le, hHT_eq]
    have hE1 : 6 * L - 4 * κ - 2 * χ - 2 * ξ + Hc ≤ E := by
      dsimp only [κ] at *
      linarith only [h2Et, hE_minus_t]
    have hHc_eq : Hc = L - u := by dsimp only [u, Hc]; ring
    linarith only [hE1, hκ_le, hχ_eq, hξ_eq, hHc_eq]

  have hJd_le : (μ_T.map (fun x => (fJ x, td x))).H ≤ L + s := by
    have h1 : (μ_T.map (fun x => (fJ x, td x))).H ≤
        (μ_T.map td).H + (μ_T.map (fun x => tz x + tb x)).H := by
      apply entropy_subadd μ_T td (fun x => tz x + tb x)
      intro x _ y _ hd hzb
      refine Prod.ext ?_ hd
      have hx1 : fJ x + td x = tz x + tb x := by dsimp only [fJ, fr]; abel
      have hy1 : fJ y + td y = tz y + tb y := by dsimp only [fJ, fr]; abel
      have h3 : fJ x + td x = fJ y + td x := by rw [hx1, hzb, ← hy1, hd]
      exact add_right_cancel h3
    have h2 := hsum_le_s tz tb (fun x hx => (hT_inA x hx).2.2.2.2.2) (fun x hx => (hT_inA x hx).1)
    linarith only [h1, h2, hH_d, hHd_le]
  have hJe_le : (μ_T.map (fun x => (fJ x, te x))).H ≤ L + s := by
    have h1 : (μ_T.map (fun x => (fJ x, te x))).H ≤
        (μ_T.map te).H + (μ_T.map (fun x => tz x + tc x)).H := by
      apply entropy_subadd μ_T te (fun x => tz x + tc x)
      intro x hx y hy he hzc
      refine Prod.ext ?_ he
      have hx1 : fJ x + te x = tz x + tc x := by dsimp only [fJ]; rw [hfr_alt x hx]; abel
      have hy1 : fJ y + te y = tz y + tc y := by dsimp only [fJ]; rw [hfr_alt y hy]; abel
      have h3 : fJ x + te x = fJ y + te x := by rw [hx1, hzc, ← hy1, he]
      exact add_right_cancel h3
    have h2 := hsum_le_s tz tc (fun x hx => (hT_inA x hx).2.2.2.2.2) (fun x hx => (hT_inA x hx).2.1)
    linarith only [h1, h2, hH_e, hHd_le]
  have hJ_ge : E - L ≤ (μ_T.map fJ).H := by
    have h1 : (μ_T.map (fun x => (tz x, tb x, td x))).H ≤ (μ_T.map fJ).H + (μ_T.map tb).H := by
      apply entropy_subadd μ_T fJ tb
      intro x hx y hy hJ hb
      have hzd : tz x - td x = tz y - td y := by
        dsimp only [fJ, fr] at hJ
        have := congrArg₂ (· - ·) hJ hb
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      obtain ⟨hz, hd⟩ := hdec_edge _ hT_zd_Γ x hx y hy hzd
      exact Prod.ext hz (Prod.ext hb hd)
    linarith only [h1, hE_sym, hH_b, hHc_le]
  have hJde_le : (μ_T.map (fun x => (fJ x, td x, te x))).H + (μ_T.map fJ).H ≤
      (μ_T.map (fun x => (fJ x, td x))).H + (μ_T.map (fun x => (fJ x, te x))).H := by
    have h := common_function_ineq μ_T
      (fun x => (fJ x, td x)) (fun x => (fJ x, te x))
      fJ (fun x => (fJ x, td x, te x))
      (fun _ _ _ _ h => congrArg Prod.fst h)
      (fun _ _ _ _ h => congrArg Prod.fst h)
      (fun _ _ _ _ h1 h2 => by
        exact Prod.ext (Prod.mk.inj h1).1 (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2))
    linarith
  have hBJde_T : (μ_T.map fp).H + HT ≤
      (μ_T.map (fun x => (fB x, fp x))).H + (μ_T.map (fun x => (fJ x, td x, te x))).H := by
    have h := common_function_ineq μ_T
      (fun x => (fB x, fp x)) (fun x => (fJ x, td x, te x))
      fp id
      (fun _ _ _ _ h => (Prod.mk.inj h).2)
      (fun x hx y hy h => by
        simp only [Prod.mk.injEq] at h; rcases h with ⟨_, hd, he⟩
        rw [hfp_alt x hx, hfp_alt y hy, hd, he])
      (fun x hx y hy h1 h2 => by
        simp only [Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨hB, hp⟩; rcases h2 with ⟨hJ, hd, he⟩
        have hza : tz x - ta x = tz y - ta y := by
          have hx1 : fJ x + te x - fB x = tz x - ta x := by
            dsimp only [fJ, fB]; rw [hfr_alt x hx]; abel
          have hy1 : fJ y + te y - fB y = tz y - ta y := by
            dsimp only [fJ, fB]; rw [hfr_alt y hy]; abel
          rw [← hx1, ← hy1, hJ, he, hB]
        have hza' := hdec_edge _ hT_za_Γ x hx y hy hza
        dsimp only at hza'
        rcases hza' with ⟨hz, ha⟩
        have hc : tc x = tc y := by dsimp only [fB] at hB; rw [ha] at hB; exact add_right_cancel hB
        have hb : tb x = tb y := by
          dsimp only [fp] at hp; rw [hc] at hp; exact sub_left_inj.mp hp
        rcases x with ⟨xb, xc, xd, xe, xa, xz⟩; rcases y with ⟨yb, yc, yd, ye, ya, yz⟩
        dsimp only [tb, tc, td, te, ta, tz] at ha hb hc hd he hz
        subst ha hb hc hd he hz; rfl)
    rwa [map_id] at h
  have hB_le_s : (μ_T.map fB).H ≤ s :=
    hsum_le_s tc ta (fun x hx => (hT_inA x hx).2.1) (fun x hx => (hT_inA x hx).2.2.2.2.1)
  have hS7 : η ≤ 2 * s + κ - E := by
    dsimp only [η, κ]
    linarith only [hBJde_T, hJde_le, hJd_le, hJe_le, hJ_ge, hB_le_s]
  have h2s_eq : 2 * s = 3 * L + θ - σ := by dsimp only [σ, θ]; ring
  have hη_bound : η ≤ 9 * σ + 9 * i + 6 * θ - 2 * v - u := by
    linarith only [hS7, hκ_le, hE_ge, h2s_eq, hΔ_nonneg]
  have hHp_bound : L + 2 * η - 7 * σ - 8 * i - 5 * θ + 2 * v ≤ (μ_T.map fp).H := by
    have h1 : 4 * L - 2 * s - 4 * κ + 2 * η + 2 * v + 4 * i - 2 * Δ ≤ (μ_T.map fp).H := by
      have : E ≤ 2 * s + κ - η := by linarith only [hS7]
      have hκ_eq : HT = 3 * L + s - κ := by dsimp only [κ]; ring
      linarith only [hHp_ge_S5, hHT_eq, hχ_eq, this, hκ_eq]
    linarith only [h1, hκ_le, h2s_eq, hΔ_nonneg]

  refine ⟨μ_T.map (fun x => (fB x, fp x)), ?_, ?_, ?_⟩
  · rw [map_comp]
    have : Prod.fst ∘ (fun x : Col6 G => (fB x, fp x)) =
        (fun p : G × G => p.1 + p.2) ∘ (fun x : Col6 G => (tc x, ta x)) := rfl
    rw [this, ← map_comp, hT_ca]
  · intro q hq
    rw [map_support, Finset.mem_image] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    have heq : fB x + fp x = tb x + ta x := by dsimp only [fB, fp]; abel
    rw [heq]
    exact Finset.add_mem_add (hT_inA x hx).1 (hT_inA x hx).2.2.2.2.1
  · have h1 : (μ_T.map (fun x => (fB x, fp x))).map Prod.fst = μ_T.map fB := by
      rw [map_comp]; rfl
    have h2 : (μ_T.map (fun x => (fB x, fp x))).map Prod.snd = μ_T.map fp := by
      rw [map_comp]; rfl
    dsimp only
    rw [h1, h2]
    exact ⟨hη_bound, hHp_bound⟩

end Collision

end SumDiffExponent
