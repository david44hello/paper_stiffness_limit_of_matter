/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Concave
public import StiffnessLimit.Proofs.FreeFinite

/-! # Matter in bulk -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma convex_Ioi_zero : Convex ℝ (Ioi (0 : ℝ)) := by
  intro x hx y hy a b ha hb hab
  show 0 < a • x + b • y
  simp only [smul_eq_mul]
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1]
    linarith
  · have h1 : 0 < a * x := mul_pos ha' hx'
    have h2 : 0 ≤ b * y := mul_nonneg hb (le_of_lt hy')
    linarith

private lemma convex_comb_pos {x y t u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u = 1) : 0 < t * x + u * y := by
  rcases ht.eq_or_lt with rfl | ht'
  · have hu1 : u = 1 := by linarith
    rw [hu1]
    linarith
  · have h1 : 0 < t * x := mul_pos ht' hx
    have h2 : 0 ≤ u * y := mul_nonneg hu (le_of_lt hy)
    linarith

private lemma pow_four_convex (x y t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (htu : t + u = 1) :
    (t * x + u * y) ^ 4 ≤ t * x ^ 4 + u * y ^ 4 := by
  have h1 : (t * x + u * y) ^ 2 ≤ t * x ^ 2 + u * y ^ 2 := by
    have hid : t * x ^ 2 + u * y ^ 2 - (t * x + u * y) ^ 2 = t * u * (x - y) ^ 2 := by
      have hu' : u = 1 - t := by linarith
      rw [hu']
      ring
    have hnn : 0 ≤ t * u * (x - y) ^ 2 := mul_nonneg (mul_nonneg ht hu) (sq_nonneg _)
    linarith
  have h2 : (t * x ^ 2 + u * y ^ 2) ^ 2 ≤ t * x ^ 4 + u * y ^ 4 := by
    have hid : t * x ^ 4 + u * y ^ 4 - (t * x ^ 2 + u * y ^ 2) ^ 2 = t * u * (x ^ 2 - y ^ 2) ^ 2 := by
      have hu' : u = 1 - t := by linarith
      rw [hu']
      ring
    have hnn : 0 ≤ t * u * (x ^ 2 - y ^ 2) ^ 2 := mul_nonneg (mul_nonneg ht hu) (sq_nonneg _)
    linarith
  have h3 : 0 ≤ t * x ^ 2 + u * y ^ 2 :=
    add_nonneg (mul_nonneg ht (sq_nonneg x)) (mul_nonneg hu (sq_nonneg y))
  have h4 : (t * x + u * y) ^ 4 ≤ (t * x ^ 2 + u * y ^ 2) ^ 2 := by
    have hid : (t * x ^ 2 + u * y ^ 2) ^ 2 - (t * x + u * y) ^ 4 =
        ((t * x ^ 2 + u * y ^ 2) - (t * x + u * y) ^ 2) *
          ((t * x ^ 2 + u * y ^ 2) + (t * x + u * y) ^ 2) := by
      ring
    have hnn : 0 ≤ ((t * x ^ 2 + u * y ^ 2) - (t * x + u * y) ^ 2) *
        ((t * x ^ 2 + u * y ^ 2) + (t * x + u * y) ^ 2) :=
      mul_nonneg (sub_nonneg.mpr h1) (add_nonneg h3 (sq_nonneg _))
    linarith
  linarith

private lemma radiation_sub_div (f : ℝ → ℝ → ℝ) (α σ b : ℝ) (hb : 0 < b) :
    (f (σ * b) (b ^ (-3 : ℝ)) - α / 3 * (σ * b) ^ 4 * b ^ (-3 : ℝ)) / b =
      f (σ * b) (b ^ (-3 : ℝ)) / b - α / 3 * σ ^ 4 := by
  have hb4 : b ^ 4 * b ^ (-3 : ℝ) = b := by
    rw [← Real.rpow_natCast b 4, ← Real.rpow_add hb]
    have h1 : ((4 : ℕ) : ℝ) + (-3 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  have hterm : α / 3 * (σ * b) ^ 4 * b ^ (-3 : ℝ) = α / 3 * σ ^ 4 * b := by
    calc α / 3 * (σ * b) ^ 4 * b ^ (-3 : ℝ)
        = α / 3 * σ ^ 4 * (b ^ 4 * b ^ (-3 : ℝ)) := by ring
      _ = α / 3 * σ ^ 4 * b := by rw [hb4]
  rw [sub_div, hterm, mul_div_cancel_right₀ _ hb.ne']

private lemma rescale_freeEnergy_eq (κ : Kinetic) (N : ℕ) (hN : 0 < N) (sys : Matter N) (Ω : Set E3)
    (lam b σ : ℝ) (hlam : lam = (N : ℝ) ^ (-(1 / 3 : ℝ))) (hb : 0 < b) :
    (lam / (N : ℝ)) * (freeEnergy κ sys Ω ((σ / lam) * (lam * b)) ((lam * b) ^ (-3 : ℝ)) / (lam * b)) =
      freeEnergy κ sys Ω (σ * b) ((N : ℝ) * b ^ (-3 : ℝ)) / (N : ℝ) / b := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlam_pos : 0 < lam := by
    rw [hlam]
    exact Real.rpow_pos_of_pos hN_pos _
  have hT : (σ / lam) * (lam * b) = σ * b := by
    rw [← mul_assoc, div_mul_cancel₀ σ hlam_pos.ne']
  have hV : (lam * b) ^ (-3 : ℝ) = (N : ℝ) * b ^ (-3 : ℝ) := by
    rw [Real.mul_rpow (le_of_lt hlam_pos) (le_of_lt hb)]
    congr 1
    rw [hlam, ← Real.rpow_mul (le_of_lt hN_pos)]
    have h1 : (-(1 / 3 : ℝ)) * (-3 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one]
  rw [hT, hV, div_mul_div_comm, mul_left_comm (N : ℝ) lam b,
      mul_div_mul_left _ _ hlam_pos.ne', ← div_div]

private lemma bulk_freeEnergy_tendsto (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n))
    (Ω : ℕ → Set E3) (f : ℝ → ℝ → ℝ) (hf : IsBulkLimit κ size sys Ω f)
    (b σ : ℝ) (hb : 0 < b) (hσ : 0 < σ) :
    Tendsto (fun n ↦ freeEnergy κ (sys n) (Ω n) (σ * b) ((size n : ℝ) * b ^ (-3 : ℝ)) / (size n : ℝ) / b)
      atTop (𝓝 (f (σ * b) (b ^ (-3 : ℝ)) / b)) :=
  (hf.2.2.2 (σ * b) (b ^ (-3 : ℝ)) (mul_pos hσ hb) (Real.rpow_pos_of_pos hb _)).div_const b

private lemma bulk_freeEnergy_concave_mono (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n))
    (Ω : ℕ → Set E3) (f : ℝ → ℝ → ℝ) (hf : IsBulkLimit κ size sys Ω f)
    (hbb : ∀ (n : ℕ) (T V : ℝ), 0 < T → 0 < V → BddBelow (freeEnergies κ (sys n) (V ^ (1 / 3 : ℝ) • Ω n) T)) :
    ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ ↦ f (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1) ∧
      ∀ σ : ℝ, 0 < σ → MonotoneOn (fun b : ℝ ↦ f (σ * b) (b ^ (-3 : ℝ)) / b) (Ioi 0) := by
  constructor
  · refine ⟨(prove_free_energy κ (sys 0) (Ω 0) (hbb 0)).1.1, ?_⟩
    intro p hp q hq t u ht hu htu
    have hr : t • p + u • q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      (prove_free_energy κ (sys 0) (Ω 0) (hbb 0)).1.1 hp hq ht hu htu
    simp only [smul_eq_mul]
    have hGp := bulk_freeEnergy_tendsto κ size sys Ω f hf p.1 p.2 hp.1 hp.2
    have hGq := bulk_freeEnergy_tendsto κ size sys Ω f hf q.1 q.2 hq.1 hq.2
    have hGr := bulk_freeEnergy_tendsto κ size sys Ω f hf (t • p + u • q).1 (t • p + u • q).2 hr.1 hr.2
    apply le_of_tendsto_of_tendsto' ((hGp.const_mul t).add (hGq.const_mul u)) hGr
    intro n
    set lam : ℝ := (size n : ℝ) ^ (-(1 / 3 : ℝ))
    have hN_pos : (0 : ℝ) < (size n : ℝ) := Nat.cast_pos.mpr (hf.1 n)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hN_pos _
    have hc_nonneg : 0 ≤ lam / (size n : ℝ) := div_nonneg (le_of_lt hlam_pos) (le_of_lt hN_pos)
    have hfe := (prove_free_energy κ (sys n) (Ω n) (hbb n)).1
    have hp' : (lam * p.1, p.2 / lam) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      ⟨mul_pos hlam_pos hp.1, div_pos hp.2 hlam_pos⟩
    have hq' : (lam * q.1, q.2 / lam) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) :=
      ⟨mul_pos hlam_pos hq.1, div_pos hq.2 hlam_pos⟩
    have hineq := hfe.2 hp' hq' ht hu htu
    have hcomb : t • (lam * p.1, p.2 / lam) + u • (lam * q.1, q.2 / lam) =
        (lam * (t • p + u • q).1, (t • p + u • q).2 / lam) := by
      apply Prod.ext
      · simp [smul_eq_mul]
        ring
      · simp [smul_eq_mul]
        ring
    rw [hcomb] at hineq
    dsimp only at hineq
    simp only [smul_eq_mul] at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hc_nonneg
    have hdist : ∀ x y : ℝ, (lam / (size n : ℝ)) * (t * x + u * y) =
        t * ((lam / (size n : ℝ)) * x) + u * ((lam / (size n : ℝ)) * y) := fun _ _ ↦ by ring
    rw [hdist] at hmul
    rw [rescale_freeEnergy_eq κ (size n) (hf.1 n) (sys n) (Ω n) lam p.1 p.2 rfl hp.1,
        rescale_freeEnergy_eq κ (size n) (hf.1 n) (sys n) (Ω n) lam q.1 q.2 rfl hq.1,
        rescale_freeEnergy_eq κ (size n) (hf.1 n) (sys n) (Ω n) lam (t • p + u • q).1 (t • p + u • q).2 rfl hr.1] at hmul
    exact hmul
  · intro σ hσ b₁ hb₁ b₂ hb₂ h₁₂
    have hG₁ := bulk_freeEnergy_tendsto κ size sys Ω f hf b₁ σ hb₁ hσ
    have hG₂ := bulk_freeEnergy_tendsto κ size sys Ω f hf b₂ σ hb₂ hσ
    apply le_of_tendsto_of_tendsto' hG₁ hG₂
    intro n
    set lam : ℝ := (size n : ℝ) ^ (-(1 / 3 : ℝ))
    have hN_pos : (0 : ℝ) < (size n : ℝ) := Nat.cast_pos.mpr (hf.1 n)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hN_pos _
    have hc_nonneg : 0 ≤ lam / (size n : ℝ) := div_nonneg (le_of_lt hlam_pos) (le_of_lt hN_pos)
    have hmono := (prove_free_energy κ (sys n) (Ω n) (hbb n)).2 (σ / lam) (div_pos hσ hlam_pos)
    have hineq := hmono (mul_pos hlam_pos hb₁) (mul_pos hlam_pos hb₂)
      (mul_le_mul_of_nonneg_left h₁₂ (le_of_lt hlam_pos))
    dsimp only at hineq
    have hmul := mul_le_mul_of_nonneg_left hineq hc_nonneg
    rw [rescale_freeEnergy_eq κ (size n) (hf.1 n) (sys n) (Ω n) lam b₁ σ rfl hb₁,
        rescale_freeEnergy_eq κ (size n) (hf.1 n) (sys n) (Ω n) lam b₂ σ rfl hb₂] at hmul
    exact hmul

private lemma bulkEnergy_div_eq_sSup (g : ℝ → ℝ → ℝ) (s b : ℝ) (hb : 0 < b)
    (hbdd : BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = g T (b ^ (-3 : ℝ)) + T * s}) :
    bulkEnergy g s (b ^ (-3 : ℝ)) / b =
      sSup {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b) (b ^ (-3 : ℝ)) / b + σ * s} ∧
    BddAbove {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b) (b ^ (-3 : ℝ)) / b + σ * s} ∧
    Set.Nonempty {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b) (b ^ (-3 : ℝ)) / b + σ * s} := by
  set A : Set ℝ := {e | ∃ T : ℝ, 0 < T ∧ e = g T (b ^ (-3 : ℝ)) + T * s}
  set B : Set ℝ := {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b) (b ^ (-3 : ℝ)) / b + σ * s}
  have hA_ne : A.Nonempty := ⟨g 1 (b ^ (-3 : ℝ)) + 1 * s, 1, one_pos, rfl⟩
  have hB_ne : B.Nonempty := ⟨g (1 * b) (b ^ (-3 : ℝ)) / b + 1 * s, 1, one_pos, rfl⟩
  have hmemA : ∀ σ : ℝ, 0 < σ → (g (σ * b) (b ^ (-3 : ℝ)) / b + σ * s) * b ∈ A := by
    intro σ hσ
    refine ⟨σ * b, mul_pos hσ hb, ?_⟩
    rw [add_mul, div_mul_cancel₀ _ hb.ne', mul_right_comm]
  have hmemB : ∀ T : ℝ, 0 < T → (g T (b ^ (-3 : ℝ)) + T * s) / b ∈ B := by
    intro T hT
    refine ⟨T / b, div_pos hT hb, ?_⟩
    rw [add_div, mul_div_right_comm, div_mul_cancel₀ T hb.ne']
  have hB_bdd : BddAbove B := by
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M / b, ?_⟩
    rintro y ⟨σ, hσ, rfl⟩
    rw [le_div_iff₀ hb]
    exact hM (hmemA σ hσ)
  refine ⟨?_, hB_bdd, hB_ne⟩
  show sSup A / b = sSup B
  apply le_antisymm
  · rw [div_le_iff₀ hb]
    apply csSup_le hA_ne
    rintro e ⟨T, hT, rfl⟩
    rw [← div_le_iff₀ hb]
    exact le_csSup hB_bdd (hmemB T hT)
  · apply csSup_le hB_ne
    rintro y ⟨σ, hσ, rfl⟩
    rw [le_div_iff₀ hb]
    exact le_csSup hbdd (hmemA σ hσ)

private lemma obeysLaw_bulkEnergy_of_concave_mono (g : ℝ → ℝ → ℝ) (s : ℝ)
    (hconc : ConcaveOn ℝ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (fun p : ℝ × ℝ ↦ g (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1))
    (hmono : ∀ σ : ℝ, 0 < σ → MonotoneOn (fun b : ℝ ↦ g (σ * b) (b ^ (-3 : ℝ)) / b) (Ioi 0))
    (hfin : ∀ v : ℝ, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = g T v + T * s}) :
    ObeysLaw (bulkEnergy g s) := by
  constructor
  · refine ⟨convex_Ioi_zero, ?_⟩
    intro b₁ hb₁ b₂ hb₂ t u ht hu htu
    have hb₃ : t • b₁ + u • b₂ ∈ Ioi (0 : ℝ) := convex_Ioi_zero hb₁ hb₂ ht hu htu
    dsimp only
    simp only [smul_eq_mul] at hb₃ ⊢
    set b₃ : ℝ := t * b₁ + u * b₂ with hb₃_def
    have h₁ := bulkEnergy_div_eq_sSup g s b₁ hb₁ (hfin _ (Real.rpow_pos_of_pos hb₁ _))
    have h₂ := bulkEnergy_div_eq_sSup g s b₂ hb₂ (hfin _ (Real.rpow_pos_of_pos hb₂ _))
    have h₃ := bulkEnergy_div_eq_sSup g s b₃ hb₃ (hfin _ (Real.rpow_pos_of_pos hb₃ _))
    rw [h₁.1, h₂.1, h₃.1]
    set B₁ : Set ℝ := {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b₁) (b₁ ^ (-3 : ℝ)) / b₁ + σ * s}
    set B₂ : Set ℝ := {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b₂) (b₂ ^ (-3 : ℝ)) / b₂ + σ * s}
    set B₃ : Set ℝ := {y | ∃ σ : ℝ, 0 < σ ∧ y = g (σ * b₃) (b₃ ^ (-3 : ℝ)) / b₃ + σ * s}
    by_contra hlt
    rw [not_le] at hlt
    set ε : ℝ := (t * sSup B₁ + u * sSup B₂ - sSup B₃) / 2 with hε_def
    have hε : 0 < ε := by rw [hε_def]; linarith
    obtain ⟨y₁, hy₁_mem, hy₁⟩ := exists_lt_of_lt_csSup h₁.2.2 (show sSup B₁ - ε < sSup B₁ by linarith)
    rcases hy₁_mem with ⟨σ₁, hσ₁, rfl⟩
    obtain ⟨y₂, hy₂_mem, hy₂⟩ := exists_lt_of_lt_csSup h₂.2.2 (show sSup B₂ - ε < sSup B₂ by linarith)
    rcases hy₂_mem with ⟨σ₂, hσ₂, rfl⟩
    set σ₃ : ℝ := t * σ₁ + u * σ₂ with hσ₃_def
    have hσ₃ : 0 < σ₃ := by
      rw [hσ₃_def]
      exact convex_comb_pos hσ₁ hσ₂ ht hu htu
    have hc := hconc.2 (show (b₁, σ₁) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hb₁, hσ₁⟩)
      (show (b₂, σ₂) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hb₂, hσ₂⟩) ht hu htu
    have hpair : t • (b₁, σ₁) + u • (b₂, σ₂) = (b₃, σ₃) := by
      apply Prod.ext
      · simp [hb₃_def, smul_eq_mul]
      · simp [hσ₃_def, smul_eq_mul]
    rw [hpair] at hc
    dsimp only at hc
    simp only [smul_eq_mul] at hc
    have hmem₃ : g (σ₃ * b₃) (b₃ ^ (-3 : ℝ)) / b₃ + σ₃ * s ∈ B₃ := ⟨σ₃, hσ₃, rfl⟩
    have hle₃ : g (σ₃ * b₃) (b₃ ^ (-3 : ℝ)) / b₃ + σ₃ * s ≤ sSup B₃ := le_csSup h₃.2.1 hmem₃
    have hcomb_le : t * (g (σ₁ * b₁) (b₁ ^ (-3 : ℝ)) / b₁ + σ₁ * s) +
        u * (g (σ₂ * b₂) (b₂ ^ (-3 : ℝ)) / b₂ + σ₂ * s) ≤ sSup B₃ := by
      have hrew : t * (g (σ₁ * b₁) (b₁ ^ (-3 : ℝ)) / b₁ + σ₁ * s) +
          u * (g (σ₂ * b₂) (b₂ ^ (-3 : ℝ)) / b₂ + σ₂ * s) =
          (t * (g (σ₁ * b₁) (b₁ ^ (-3 : ℝ)) / b₁) + u * (g (σ₂ * b₂) (b₂ ^ (-3 : ℝ)) / b₂)) + σ₃ * s := by
        rw [hσ₃_def]
        ring
      linarith
    have hm₁ : t * (sSup B₁ - ε) ≤ t * (g (σ₁ * b₁) (b₁ ^ (-3 : ℝ)) / b₁ + σ₁ * s) :=
      mul_le_mul_of_nonneg_left (le_of_lt hy₁) ht
    have hm₂ : u * (sSup B₂ - ε) ≤ u * (g (σ₂ * b₂) (b₂ ^ (-3 : ℝ)) / b₂ + σ₂ * s) :=
      mul_le_mul_of_nonneg_left (le_of_lt hy₂) hu
    have hsum_eps : t * (sSup B₁ - ε) + u * (sSup B₂ - ε) = t * sSup B₁ + u * sSup B₂ - ε := by
      have htu_eps : (t + u) * ε = ε := by rw [htu, one_mul]
      linarith [show t * (sSup B₁ - ε) + u * (sSup B₂ - ε) =
        t * sSup B₁ + u * sSup B₂ - (t + u) * ε by ring]
    have hcontra : t * sSup B₁ + u * sSup B₂ - ε ≤ sSup B₃ := by linarith
    rw [hε_def] at hcontra
    linarith
  · intro b₁ hb₁ b₂ hb₂ h₁₂
    dsimp only
    have h₁ := bulkEnergy_div_eq_sSup g s b₁ hb₁ (hfin _ (Real.rpow_pos_of_pos hb₁ _))
    have h₂ := bulkEnergy_div_eq_sSup g s b₂ hb₂ (hfin _ (Real.rpow_pos_of_pos hb₂ _))
    rw [h₁.1, h₂.1]
    apply csSup_le h₁.2.2
    rintro y ⟨σ, hσ, rfl⟩
    have hm : g (σ * b₁) (b₁ ^ (-3 : ℝ)) / b₁ ≤ g (σ * b₂) (b₂ ^ (-3 : ℝ)) / b₂ :=
      hmono σ hσ hb₁ hb₂ h₁₂
    exact le_trans (by linarith) (le_csSup h₂.2.1 ⟨σ, hσ, rfl⟩)

theorem prove_bulk_obeys_law (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3) (hΩ : ∀ n, IsOpen (Ω n))
    (hbd : ∀ n, Bornology.IsBounded (Ω n)) (hvol : ∀ n, volume (Ω n) = 1) (f : ℝ → ℝ → ℝ) (hf : IsBulkLimit κ size sys Ω f)
    (s : ℝ) (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}) :
    ObeysLaw (bulkEnergy f s) := by
  have ⟨hconc, hmono⟩ := bulk_freeEnergy_concave_mono κ size sys Ω f hf
    fun n ↦ free_energy_bounded_below κ (sys n) (Ω n) (hbd n) fun h ↦ hf.2.2.1 h n
  exact obeysLaw_bulkEnergy_of_concave_mono f s hconc hmono hfin

theorem prove_bulk_with_radiation_obeys_law (κ : Kinetic) (size : ℕ → ℕ) (sys : ∀ n, Matter (size n)) (Ω : ℕ → Set E3)
    (hΩ : ∀ n, IsOpen (Ω n)) (hbd : ∀ n, Bornology.IsBounded (Ω n)) (hvol : ∀ n, volume (Ω n) = 1) (f : ℝ → ℝ → ℝ)
    (hf : IsBulkLimit κ size sys Ω f) (α : ℝ) (hα : 0 ≤ α) (s : ℝ)
    (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = (f T v - α / 3 * T ^ 4 * v) + T * s}) :
    ObeysLaw (bulkEnergy (fun T v ↦ f T v - α / 3 * T ^ 4 * v) s) := by
  have ⟨hconc_f, hmono_f⟩ := bulk_freeEnergy_concave_mono κ size sys Ω f hf
    fun n ↦ free_energy_bounded_below κ (sys n) (Ω n) (hbd n) fun h ↦ hf.2.2.1 h n
  apply obeysLaw_bulkEnergy_of_concave_mono (fun T v ↦ f T v - α / 3 * T ^ 4 * v) s
  · refine ⟨hconc_f.1, ?_⟩
    intro p hp q hq t u ht hu htu
    have hr : t • p + u • q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := hconc_f.1 hp hq ht hu htu
    dsimp only
    simp only [smul_eq_mul]
    rw [radiation_sub_div f α p.2 p.1 hp.1, radiation_sub_div f α q.2 q.1 hq.1,
        radiation_sub_div f α (t • p + u • q).2 (t • p + u • q).1 hr.1]
    have hcf := hconc_f.2 hp hq ht hu htu
    dsimp only at hcf
    simp only [smul_eq_mul] at hcf
    have hr2 : (t • p + u • q).2 = t * p.2 + u * q.2 := by simp [smul_eq_mul]
    have hpow4 : (t • p + u • q).2 ^ 4 ≤ t * p.2 ^ 4 + u * q.2 ^ 4 := by
      rw [hr2]
      exact pow_four_convex p.2 q.2 t u ht hu htu
    have hα3 : 0 ≤ α / 3 := div_nonneg hα (by norm_num)
    have hrad : α / 3 * (t • p + u • q).2 ^ 4 ≤ α / 3 * (t * p.2 ^ 4 + u * q.2 ^ 4) :=
      mul_le_mul_of_nonneg_left hpow4 hα3
    have hrew1 : t * (f (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1 - α / 3 * p.2 ^ 4) +
        u * (f (q.2 * q.1) (q.1 ^ (-3 : ℝ)) / q.1 - α / 3 * q.2 ^ 4) =
        (t * (f (p.2 * p.1) (p.1 ^ (-3 : ℝ)) / p.1) + u * (f (q.2 * q.1) (q.1 ^ (-3 : ℝ)) / q.1)) -
        α / 3 * (t * p.2 ^ 4 + u * q.2 ^ 4) := by
      ring
    linarith
  · intro σ hσ b₁ hb₁ b₂ hb₂ h₁₂
    dsimp only
    rw [radiation_sub_div f α σ b₁ hb₁, radiation_sub_div f α σ b₂ hb₂]
    have hm := hmono_f σ hσ hb₁ hb₂ h₁₂
    linarith
  · exact hfin

end StiffnessLimit
