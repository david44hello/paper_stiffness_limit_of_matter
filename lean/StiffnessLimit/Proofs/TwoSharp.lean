/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # Corollary 2.5, the bounds cannot be improved -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma concaveOn_affine (c m x₀ : ℝ) :
    ConcaveOn ℝ (Ioi 0) (fun b ↦ c + m * (b - x₀)) := by
  refine ⟨convex_Ioi 0, fun x _ y _ u v _ _ huv ↦ ?_⟩
  simp only [smul_eq_mul]
  have h : u * (c + m * (x - x₀)) + v * (c + m * (y - x₀)) =
      c + m * (u * x + v * y - x₀) := by
    linear_combination (c - m * x₀) * huv
  linarith

private lemma concaveOn_min {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Ioi 0) f) (hg : ConcaveOn ℝ (Ioi 0) g) :
    ConcaveOn ℝ (Ioi 0) (fun b ↦ min (f b) (g b)) := by
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have h1 := hf.2 hx hy hu hv huv
  have h2 := hg.2 hx hy hu hv huv
  simp only [smul_eq_mul] at h1 h2 ⊢
  refine le_min ?_ ?_
  · calc u * min (f x) (g x) + v * min (f y) (g y)
        ≤ u * f x + v * f y := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hu)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hv)
      _ ≤ f (u * x + v * y) := h1
  · calc u * min (f x) (g x) + v * min (f y) (g y)
        ≤ u * g x + v * g y := add_le_add
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hu)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
      _ ≤ g (u * x + v * y) := h2

private lemma hasDerivAt_affine (c m x₀ x : ℝ) :
    HasDerivAt (fun b ↦ c + m * (b - x₀)) m x := by
  have h1 : HasDerivAt (fun b ↦ b - x₀) (1 - 0) x :=
    (hasDerivAt_id x).sub (hasDerivAt_const x x₀)
  have h2 : HasDerivAt (fun b ↦ m * (b - x₀)) (0 * (x - x₀) + m * (1 - 0)) x :=
    (hasDerivAt_const x m).mul h1
  have h3 : HasDerivAt (fun b ↦ c + m * (b - x₀)) (0 + (0 * (x - x₀) + m * (1 - 0))) x :=
    (hasDerivAt_const x c).add h2
  simpa using h3

private lemma hasDerivWithinAt_Ioi_ge {G : ℝ → ℝ} {a₁ x G' c : ℝ}
    (hG : HasDerivWithinAt G G' (Ioi a₁) a₁) (hx : a₁ < x)
    (hbound : ∀ y ∈ Ioo a₁ x, c * (y - a₁) ≤ G y - G a₁) : c ≤ G' := by
  by_contra hlt
  rw [not_le] at hlt
  have hε : 0 < c - G' := sub_pos.mpr hlt
  have hev : ∀ᶠ y in 𝓝[Ioi a₁] a₁,
      ‖y - a₁‖⁻¹ * ‖G y - G a₁ - (y - a₁) • G'‖ < c - G' :=
    (hasDerivWithinAt_iff_tendsto.mp hG).eventually (Iio_mem_nhds hε)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hsub⟩
  let y : ℝ := a₁ + min (δ / 2) ((x - a₁) / 2)
  have hy_pos : 0 < y - a₁ := by
    have hmin : 0 < min (δ / 2) ((x - a₁) / 2) := lt_min (by linarith) (by linarith)
    dsimp only [y]; linarith
  have hy_lt_δ : y - a₁ < δ := by
    have hle := min_le_left (δ / 2) ((x - a₁) / 2)
    dsimp only [y]; linarith
  have hy_lt_x : y < x := by
    have hle := min_le_right (δ / 2) ((x - a₁) / 2)
    dsimp only [y]; linarith
  have hy_ball : y ∈ Metric.ball a₁ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hy_pos]
    exact hy_lt_δ
  have hy_Ioi : y ∈ Ioi a₁ := by show a₁ < y; linarith
  have hy_lt : ‖y - a₁‖⁻¹ * ‖G y - G a₁ - (y - a₁) • G'‖ < c - G' := hsub ⟨hy_ball, hy_Ioi⟩
  have hy_bound : c * (y - a₁) ≤ G y - G a₁ := hbound y ⟨hy_Ioi, hy_lt_x⟩
  rw [Real.norm_eq_abs (y - a₁), abs_of_pos hy_pos, smul_eq_mul, Real.norm_eq_abs] at hy_lt
  have hexp : (c - G') * (y - a₁) = c * (y - a₁) - (y - a₁) * G' := by ring
  have h1 : (c - G') * (y - a₁) ≤ |G y - G a₁ - (y - a₁) * G'| :=
    le_trans (by linarith) (le_abs_self _)
  have h2 := mul_lt_mul_of_pos_left hy_lt hy_pos
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hy_pos), one_mul] at h2
  have hcomm : (y - a₁) * (c - G') = (c - G') * (y - a₁) := mul_comm _ _
  linarith

private lemma hasDerivWithinAt_Iio_le {G : ℝ → ℝ} {x a₂ G' c : ℝ}
    (hG : HasDerivWithinAt G G' (Iio a₂) a₂) (hx : x < a₂)
    (hbound : ∀ y ∈ Ioo x a₂, G a₂ - G y ≤ c * (a₂ - y)) : G' ≤ c := by
  by_contra hlt
  rw [not_le] at hlt
  have hε : 0 < G' - c := sub_pos.mpr hlt
  have hev : ∀ᶠ y in 𝓝[Iio a₂] a₂,
      ‖y - a₂‖⁻¹ * ‖G y - G a₂ - (y - a₂) • G'‖ < G' - c :=
    (hasDerivWithinAt_iff_tendsto.mp hG).eventually (Iio_mem_nhds hε)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hsub⟩
  let y : ℝ := a₂ - min (δ / 2) ((a₂ - x) / 2)
  have hy_pos : 0 < a₂ - y := by
    have hmin : 0 < min (δ / 2) ((a₂ - x) / 2) := lt_min (by linarith) (by linarith)
    dsimp only [y]; linarith
  have hy_lt_δ : a₂ - y < δ := by
    have hle := min_le_left (δ / 2) ((a₂ - x) / 2)
    dsimp only [y]; linarith
  have hy_gt_x : x < y := by
    have hle := min_le_right (δ / 2) ((a₂ - x) / 2)
    dsimp only [y]; linarith
  have hy_ball : y ∈ Metric.ball a₂ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos hy_pos]
    exact hy_lt_δ
  have hy_Iio : y ∈ Iio a₂ := by show y < a₂; linarith
  have hy_lt : ‖y - a₂‖⁻¹ * ‖G y - G a₂ - (y - a₂) • G'‖ < G' - c := hsub ⟨hy_ball, hy_Iio⟩
  have hy_bound : G a₂ - G y ≤ c * (a₂ - y) := hbound y ⟨hy_gt_x, hy_Iio⟩
  rw [Real.norm_eq_abs (y - a₂), abs_sub_comm y a₂, abs_of_pos hy_pos, smul_eq_mul,
    Real.norm_eq_abs] at hy_lt
  have hexp : G y - G a₂ - (y - a₂) * G' =
      (G' - c) * (a₂ - y) + (c * (a₂ - y) - (G a₂ - G y)) := by ring
  have h1 : (G' - c) * (a₂ - y) ≤ |G y - G a₂ - (y - a₂) * G'| :=
    le_trans (by linarith) (le_abs_self _)
  have h2 := mul_lt_mul_of_pos_left hy_lt hy_pos
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hy_pos), one_mul] at h2
  have hcomm : (a₂ - y) * (G' - c) = (G' - c) * (a₂ - y) := mul_comm _ _
  linarith

private lemma concaveOn_chord_le {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {u x v : ℝ} (hu : 0 < u) (hux : u < x) (hxv : x < v) :
    G u + (G v - G u) / (v - u) * (x - u) ≤ G x := by
  have huv : 0 < v - u := by linarith
  have huv_ne : v - u ≠ 0 := ne_of_gt huv
  let μ : ℝ := (v - x) / (v - u)
  let lam : ℝ := (x - u) / (v - u)
  have hμ : 0 ≤ μ := div_nonneg (by linarith) (le_of_lt huv)
  have hlam : 0 ≤ lam := div_nonneg (by linarith) (le_of_lt huv)
  have hsum : μ + lam = 1 := by dsimp only [μ, lam]; field_simp <;> ring
  have hcomb : μ * u + lam * v = x := by dsimp only [μ, lam]; field_simp <;> ring
  have hc := hG.2 (show u ∈ Ioi 0 from hu) (show v ∈ Ioi 0 by show 0 < v; linarith) hμ hlam hsum
  simp only [smul_eq_mul] at hc
  rw [hcomb] at hc
  have heq : μ * G u + lam * G v = G u + (G v - G u) / (v - u) * (x - u) := by
    dsimp only [μ, lam]; field_simp <;> ring
  linarith

private lemma concaveOn_le_left_tangent {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {a₁ x G₁' : ℝ} (hG₁ : HasDerivWithinAt G G₁' (Ioi a₁) a₁) (ha₁ : 0 < a₁) (hx : a₁ < x) :
    G x ≤ G a₁ + G₁' * (x - a₁) := by
  have hxa : 0 < x - a₁ := sub_pos.mpr hx
  have hslope : (G x - G a₁) / (x - a₁) ≤ G₁' :=
    hasDerivWithinAt_Ioi_ge hG₁ hx fun y hy ↦ by
      have hlo := concaveOn_chord_le hG ha₁ hy.1 hy.2
      linarith
  have h1 := mul_le_mul_of_nonneg_right hslope (le_of_lt hxa)
  rw [div_mul_cancel₀ _ (ne_of_gt hxa)] at h1
  linarith

private lemma concaveOn_le_right_tangent {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {x a₂ G₂' : ℝ} (hG₂ : HasDerivWithinAt G G₂' (Iio a₂) a₂) (hx0 : 0 < x) (hx : x < a₂) :
    G x ≤ G a₂ - G₂' * (a₂ - x) := by
  have hax : 0 < a₂ - x := sub_pos.mpr hx
  have hax_ne : a₂ - x ≠ 0 := ne_of_gt hax
  have hslope : G₂' ≤ (G a₂ - G x) / (a₂ - x) :=
    hasDerivWithinAt_Iio_le hG₂ hx fun y hy ↦ by
      have hlo := concaveOn_chord_le hG hx0 hy.1 hy.2
      have heq : G a₂ - (G x + (G a₂ - G x) / (a₂ - x) * (y - x)) =
          (G a₂ - G x) / (a₂ - x) * (a₂ - y) := by
        field_simp <;> ring
      linarith
  have h1 := mul_le_mul_of_nonneg_right hslope (le_of_lt hax)
  rw [div_mul_cancel₀ _ hax_ne] at h1
  linarith

private lemma concaveOn_slope_dichotomy {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {a₁ a₂ G₁' G₂' : ℝ} (h₁ : 0 < a₁) (h₁₂ : a₁ < a₂)
    (hG₁ : HasDerivWithinAt G G₁' (Ioi a₁) a₁) (hG₂ : HasDerivWithinAt G G₂' (Iio a₂) a₂) :
    (G₁' = (G a₂ - G a₁) / (a₂ - a₁) ∧ G₂' = (G a₂ - G a₁) / (a₂ - a₁)) ∨
    (G₂' < (G a₂ - G a₁) / (a₂ - a₁) ∧ (G a₂ - G a₁) / (a₂ - a₁) < G₁') := by
  let σ : ℝ := (G a₂ - G a₁) / (a₂ - a₁)
  have h12_pos : 0 < a₂ - a₁ := sub_pos.mpr h₁₂
  have h12_ne : a₂ - a₁ ≠ 0 := ne_of_gt h12_pos
  have hσ_mul : σ * (a₂ - a₁) = G a₂ - G a₁ := div_mul_cancel₀ _ h12_ne
  have hσ_le : σ ≤ G₁' := by
    have h1 := concaveOn_le_left_tangent hG hG₁ h₁ h₁₂
    exact le_of_mul_le_mul_right (by linarith) h12_pos
  have hle_σ : G₂' ≤ σ := by
    have h2 := concaveOn_le_right_tangent hG hG₂ h₁ h₁₂
    exact le_of_mul_le_mul_right (by linarith) h12_pos
  by_cases h1 : G₁' = σ
  · left
    refine ⟨h1, le_antisymm hle_σ ?_⟩
    have hneg : HasDerivWithinAt (fun y ↦ -G y) (-G₂') (Iio a₂) a₂ := hG₂.neg
    have hle_neg : -G₂' ≤ -σ := hasDerivWithinAt_Iio_le hneg h₁₂ fun y hy ↦ by
      have hlo := concaveOn_chord_le hG h₁ hy.1 hy.2
      have hhi := concaveOn_le_left_tangent hG hG₁ h₁ hy.1
      rw [h1] at hhi
      have heq : G a₂ - σ * (a₂ - y) = G a₁ + σ * (y - a₁) := by
        dsimp only [σ]; field_simp <;> ring
      have hneg_mul : -σ * (a₂ - y) = -(σ * (a₂ - y)) := by ring
      linarith
    linarith
  · have hσ_lt : σ < G₁' := lt_of_le_of_ne hσ_le (Ne.symm h1)
    by_cases h2 : G₂' = σ
    · exfalso
      have hneg : HasDerivWithinAt (fun y ↦ -G y) (-G₁') (Ioi a₁) a₁ := hG₁.neg
      have hge_neg : -σ ≤ -G₁' := hasDerivWithinAt_Ioi_ge hneg h₁₂ fun y hy ↦ by
        have hy0 : 0 < y := lt_trans h₁ hy.1
        have hlo := concaveOn_chord_le hG h₁ hy.1 hy.2
        have hhi := concaveOn_le_right_tangent hG hG₂ hy0 hy.2
        rw [h2] at hhi
        have heq : G a₂ - σ * (a₂ - y) = G a₁ + σ * (y - a₁) := by
          dsimp only [σ]; field_simp <;> ring
        have hneg_mul : -σ * (y - a₁) = -(σ * (y - a₁)) := by ring
        linarith
      linarith
    · exact Or.inr ⟨lt_of_le_of_ne hle_σ h2, hσ_lt⟩

private lemma exists_concave_triple {a₁ a₂ a G₁ G₂ s t y_a m : ℝ}
    (h₁a : a₁ < a) (ha₂ : a < a₂)
    (htσ : t < (G₂ - G₁) / (a₂ - a₁)) (hσs : (G₂ - G₁) / (a₂ - a₁) < s)
    (hy_lt : y_a < min (G₁ + s * (a - a₁)) (G₂ - t * (a₂ - a)))
    (hm_lo : (G₂ - y_a) / (a₂ - a) < m)
    (hm_hi : m < (y_a - G₁) / (a - a₁)) :
    ∃ H : ℝ → ℝ, ConcaveOn ℝ (Ioi 0) H ∧ H a₁ = G₁ ∧ H a₂ = G₂ ∧
      HasDerivWithinAt H s (Ioi a₁) a₁ ∧ HasDerivWithinAt H t (Iio a₂) a₂ ∧
      HasDerivAt H m a ∧ H a = y_a := by
  have h1a_pos : 0 < a - a₁ := sub_pos.mpr h₁a
  have ha2_pos : 0 < a₂ - a := sub_pos.mpr ha₂
  have h12_pos : 0 < a₂ - a₁ := by linarith
  have hA1 : G₁ < y_a + m * (a₁ - a) := by
    have h := mul_lt_mul_of_pos_right hm_hi h1a_pos
    rw [div_mul_cancel₀ _ (ne_of_gt h1a_pos)] at h
    have hneg : m * (a₁ - a) = -(m * (a - a₁)) := by ring
    linarith
  have hA2 : G₂ < y_a + m * (a₂ - a) := by
    have h := mul_lt_mul_of_pos_right hm_lo ha2_pos
    rw [div_mul_cancel₀ _ (ne_of_gt ha2_pos)] at h
    linarith
  have ht_mul : t * (a₂ - a₁) < G₂ - G₁ := by
    have h := mul_lt_mul_of_pos_right htσ h12_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt h12_pos)] at h
  have hs_mul : G₂ - G₁ < s * (a₂ - a₁) := by
    have h := mul_lt_mul_of_pos_right hσs h12_pos
    rwa [div_mul_cancel₀ _ (ne_of_gt h12_pos)] at h
  let L₁ : ℝ → ℝ := fun b ↦ G₁ + s * (b - a₁)
  let L₂ : ℝ → ℝ := fun b ↦ G₂ + t * (b - a₂)
  let A : ℝ → ℝ := fun b ↦ y_a + m * (b - a)
  let H : ℝ → ℝ := fun b ↦ min (A b) (min (L₁ b) (L₂ b))
  have hcont_aff : ∀ c k x₀ : ℝ, Continuous (fun b : ℝ ↦ c + k * (b - x₀)) :=
    fun c k x₀ ↦ continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hL₁_cont : Continuous L₁ := hcont_aff G₁ s a₁
  have hL₂_cont : Continuous L₂ := hcont_aff G₂ t a₂
  have hA_cont : Continuous A := hcont_aff y_a m a
  have hH_conc : ConcaveOn ℝ (Ioi 0) H :=
    concaveOn_min (concaveOn_affine y_a m a)
      (concaveOn_min (concaveOn_affine G₁ s a₁) (concaveOn_affine G₂ t a₂))
  have hL1_a1 : L₁ a₁ = G₁ := by dsimp only [L₁]; ring
  have hL2_a1 : L₂ a₁ = G₂ - t * (a₂ - a₁) := by dsimp only [L₂]; ring
  have hA_a1 : A a₁ = y_a + m * (a₁ - a) := rfl
  have hL1_lt_L2 : L₁ a₁ < L₂ a₁ := by linarith
  have hL1_lt_A : L₁ a₁ < A a₁ := by linarith
  have hEq1 : H =ᶠ[𝓝 a₁] L₁ := by
    have h1 : ∀ᶠ b in 𝓝 a₁, L₁ b < A b := (isOpen_lt hL₁_cont hA_cont).mem_nhds hL1_lt_A
    have h2 : ∀ᶠ b in 𝓝 a₁, L₁ b < L₂ b := (isOpen_lt hL₁_cont hL₂_cont).mem_nhds hL1_lt_L2
    filter_upwards [h1, h2] with b hb1 hb2
    dsimp only [H]
    rw [min_eq_left (le_of_lt hb2), min_eq_right (le_of_lt hb1)]
  have hHa1 : H a₁ = G₁ := by
    dsimp only [H]
    rw [min_eq_left (le_of_lt hL1_lt_L2), min_eq_right (le_of_lt hL1_lt_A)]
    exact hL1_a1
  have hHd1 : HasDerivWithinAt H s (Ioi a₁) a₁ :=
    ((hasDerivAt_affine G₁ s a₁ a₁).congr_of_eventuallyEq hEq1).hasDerivWithinAt
  have hL2_a2 : L₂ a₂ = G₂ := by dsimp only [L₂]; ring
  have hL1_a2 : L₁ a₂ = G₁ + s * (a₂ - a₁) := rfl
  have hA_a2 : A a₂ = y_a + m * (a₂ - a) := rfl
  have hL2_lt_L1 : L₂ a₂ < L₁ a₂ := by linarith
  have hL2_lt_A : L₂ a₂ < A a₂ := by linarith
  have hEq2 : H =ᶠ[𝓝 a₂] L₂ := by
    have h1 : ∀ᶠ b in 𝓝 a₂, L₂ b < A b := (isOpen_lt hL₂_cont hA_cont).mem_nhds hL2_lt_A
    have h2 : ∀ᶠ b in 𝓝 a₂, L₂ b < L₁ b := (isOpen_lt hL₂_cont hL₁_cont).mem_nhds hL2_lt_L1
    filter_upwards [h1, h2] with b hb1 hb2
    dsimp only [H]
    rw [min_eq_right (le_of_lt hb2), min_eq_right (le_of_lt hb1)]
  have hHa2 : H a₂ = G₂ := by
    dsimp only [H]
    rw [min_eq_right (le_of_lt hL2_lt_L1), min_eq_right (le_of_lt hL2_lt_A)]
    exact hL2_a2
  have hHd2 : HasDerivWithinAt H t (Iio a₂) a₂ :=
    ((hasDerivAt_affine G₂ t a₂ a₂).congr_of_eventuallyEq hEq2).hasDerivWithinAt
  have hA_a : A a = y_a := by dsimp only [A]; ring
  have hL1_a : L₁ a = G₁ + s * (a - a₁) := rfl
  have hL2_a : L₂ a = G₂ - t * (a₂ - a) := by dsimp only [L₂]; ring
  have hA_lt_L1 : A a < L₁ a := by linarith [lt_of_lt_of_le hy_lt (min_le_left _ _)]
  have hA_lt_L2 : A a < L₂ a := by linarith [lt_of_lt_of_le hy_lt (min_le_right _ _)]
  have hEqa : H =ᶠ[𝓝 a] A := by
    have h1 : ∀ᶠ b in 𝓝 a, A b < L₁ b := (isOpen_lt hA_cont hL₁_cont).mem_nhds hA_lt_L1
    have h2 : ∀ᶠ b in 𝓝 a, A b < L₂ b := (isOpen_lt hA_cont hL₂_cont).mem_nhds hA_lt_L2
    filter_upwards [h1, h2] with b hb1 hb2
    dsimp only [H]
    rw [min_eq_left (le_min (le_of_lt hb1) (le_of_lt hb2))]
  have hHa : H a = y_a := by
    dsimp only [H]
    rw [min_eq_left (le_min (le_of_lt hA_lt_L1) (le_of_lt hA_lt_L2))]
    exact hA_a
  have hHda : HasDerivAt H m a :=
    (hasDerivAt_affine y_a m a a).congr_of_eventuallyEq hEqa
  exact ⟨H, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, hHa⟩

theorem prove_cor_two_sharp (G : ℝ → ℝ) (hG : ConcaveOn ℝ (Ioi 0) G) (a₁ a₂ a G₁' G₂' : ℝ) (h₁ : 0 < a₁) (h₁a : a₁ < a) (ha₂ : a < a₂)
    (hG₁ : HasDerivWithinAt G G₁' (Ioi a₁) a₁) (hG₂ : HasDerivWithinAt G G₂' (Iio a₂) a₂) (η : ℝ) (hη : 0 < η) :
    let g := min (G a₁ + G₁' * (a - a₁)) (G a₂ - G₂' * (a₂ - a))
    let σ := (G a₂ - G a₁) / (a₂ - a₁)
    let g₀ := G a₁ + σ * (a - a₁)
    (∃ H H', ConcaveOn ℝ (Ioi 0) H ∧ H a₁ = G a₁ ∧ H a₂ = G a₂ ∧ HasDerivWithinAt H G₁' (Ioi a₁) a₁ ∧
      HasDerivWithinAt H G₂' (Iio a₂) a₂ ∧ HasDerivAt H H' a ∧ g + a * ((g - G a₁) / (a - a₁)) - η < H a + a * H') ∧
    ∃ H H', ConcaveOn ℝ (Ioi 0) H ∧ H a₁ = G a₁ ∧ H a₂ = G a₂ ∧ HasDerivWithinAt H G₁' (Ioi a₁) a₁ ∧
      HasDerivWithinAt H G₂' (Iio a₂) a₂ ∧ HasDerivAt H H' a ∧ H a + a * H' < min (g₀ + a * σ) (g + a * ((G a₂ - g) / (a₂ - a))) + η := by
  intro g σ g₀
  have ha_pos : 0 < a := lt_trans h₁ h₁a
  have h1a_pos : 0 < a - a₁ := sub_pos.mpr h₁a
  have ha2_pos : 0 < a₂ - a := sub_pos.mpr ha₂
  have h12_pos : 0 < a₂ - a₁ := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have h1a_ne : a - a₁ ≠ 0 := ne_of_gt h1a_pos
  have ha2_ne : a₂ - a ≠ 0 := ne_of_gt ha2_pos
  have h12_ne : a₂ - a₁ ≠ 0 := ne_of_gt h12_pos
  rcases concaveOn_slope_dichotomy hG h₁ (lt_trans h₁a ha₂) hG₁ hG₂ with ⟨h1, h2⟩ | ⟨htσ, hσs⟩
  · let H : ℝ → ℝ := fun b ↦ G a₁ + σ * (b - a₁)
    have hH_conc : ConcaveOn ℝ (Ioi 0) H := concaveOn_affine (G a₁) σ a₁
    have hHa1 : H a₁ = G a₁ := by dsimp only [H]; ring
    have hHa2 : H a₂ = G a₂ := by
      dsimp only [H, σ]
      rw [div_mul_cancel₀ _ h12_ne]
      ring
    have hHd1 : HasDerivWithinAt H G₁' (Ioi a₁) a₁ := by
      rw [h1]; exact (hasDerivAt_affine (G a₁) σ a₁ a₁).hasDerivWithinAt
    have hHd2 : HasDerivWithinAt H G₂' (Iio a₂) a₂ := by
      rw [h2]; exact (hasDerivAt_affine (G a₁) σ a₁ a₂).hasDerivWithinAt
    have hHda : HasDerivAt H σ a := hasDerivAt_affine (G a₁) σ a₁ a
    have hHa : H a = g₀ := rfl
    have hg_eq : g = g₀ := by
      have hR : G a₂ - G₂' * (a₂ - a) = g₀ := by
        rw [h2]; dsimp only [g₀, σ]; field_simp <;> ring
      dsimp only [g]
      rw [h1, hR]
      exact min_self g₀
    have hslope1 : (g - G a₁) / (a - a₁) = σ := by
      rw [hg_eq]; dsimp only [g₀]; field_simp <;> ring
    have hslope2 : (G a₂ - g) / (a₂ - a) = σ := by
      rw [hg_eq]; dsimp only [g₀, σ]; field_simp <;> ring
    refine ⟨⟨H, σ, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, ?_⟩,
            ⟨H, σ, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, ?_⟩⟩
    · rw [hHa, hslope1, hg_eq]; linarith
    · rw [hHa, hslope2, hg_eq, min_self]; linarith
  · have hg₀_eq : G a₂ - g₀ = σ * (a₂ - a) := by
      dsimp only [g₀, σ]; field_simp <;> ring
    have hg₀_lt_g : g₀ < g := by
      refine lt_min ?_ ?_
      · have h := mul_lt_mul_of_pos_right hσs h1a_pos
        dsimp only [g₀]; linarith
      · have h := mul_lt_mul_of_pos_right htσ ha2_pos
        linarith
    have hgap : ∀ y_a : ℝ, (y_a - G a₁) / (a - a₁) - (G a₂ - y_a) / (a₂ - a) =
        (y_a - g₀) * (a₂ - a₁) / ((a - a₁) * (a₂ - a)) := by
      intro y_a
      dsimp only [g₀, σ]
      field_simp <;> ring
    constructor
    · let C : ℝ := 1 + a / (a - a₁)
      have hC_pos : 0 < C := add_pos zero_lt_one (div_pos ha_pos h1a_pos)
      have hC_ne : C ≠ 0 := ne_of_gt hC_pos
      let δ : ℝ := min ((g - g₀) / 2) (η / (3 * C))
      have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos hη (by linarith))
      have hδ_lt_gap : δ < g - g₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hδ_C : δ * C < η / 2 := by
        have h1 := mul_le_mul_of_nonneg_right
          (min_le_right ((g - g₀) / 2) (η / (3 * C))) (le_of_lt hC_pos)
        have h2 : η / (3 * C) * C = η / 3 := by field_simp <;> ring
        linarith
      let y_a : ℝ := g - δ
      have hy_lt : y_a < g := by dsimp only [y_a]; linarith
      have hg₀_lt_y : g₀ < y_a := by dsimp only [y_a]; linarith
      let D : ℝ := (y_a - g₀) * (a₂ - a₁) / ((a - a₁) * (a₂ - a))
      have hD_pos : 0 < D := div_pos (mul_pos (by linarith) h12_pos) (mul_pos h1a_pos ha2_pos)
      let ε : ℝ := min (D / 2) (η / (3 * a))
      have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hη (by linarith))
      have hε_lt_D : ε < D := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_a : a * ε < η / 2 := by
        have h1 := mul_le_mul_of_nonneg_left
          (min_le_right (D / 2) (η / (3 * a))) (le_of_lt ha_pos)
        have h2 : a * (η / (3 * a)) = η / 3 := by field_simp <;> ring
        linarith
      let m : ℝ := (y_a - G a₁) / (a - a₁) - ε
      have hm_hi : m < (y_a - G a₁) / (a - a₁) := by dsimp only [m]; linarith
      have hm_lo : (G a₂ - y_a) / (a₂ - a) < m := by
        have hD_eq : (y_a - G a₁) / (a - a₁) - (G a₂ - y_a) / (a₂ - a) = D := hgap y_a
        dsimp only [m]; linarith
      rcases exists_concave_triple h₁a ha₂ htσ hσs hy_lt hm_lo hm_hi with
        ⟨H, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, hHa⟩
      refine ⟨H, m, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, ?_⟩
      have hval : y_a + a * m = g + a * ((g - G a₁) / (a - a₁)) - δ * C - a * ε := by
        dsimp only [m, y_a, C]
        field_simp <;> ring
      rw [hHa]
      linarith
    · rcases le_total (g₀ + a * σ) (g + a * ((G a₂ - g) / (a₂ - a))) with hcmp | hcmp
      · let δ : ℝ := min ((g - g₀) / 2) (η / 2)
        have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
        have hδ_lt_gap : δ < g - g₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ_lt_η : δ < η := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        let y_a : ℝ := g₀ + δ
        have hy_lt : y_a < g := by dsimp only [y_a]; linarith
        have hm_hi : σ < (y_a - G a₁) / (a - a₁) := by
          have heq : (y_a - G a₁) / (a - a₁) = σ + δ / (a - a₁) := by
            dsimp only [y_a, g₀, σ]; field_simp <;> ring
          have hpos : 0 < δ / (a - a₁) := div_pos hδ_pos h1a_pos
          linarith
        have hm_lo : (G a₂ - y_a) / (a₂ - a) < σ := by
          have heq : (G a₂ - y_a) / (a₂ - a) = σ - δ / (a₂ - a) := by
            dsimp only [y_a, g₀, σ]; field_simp <;> ring
          have hpos : 0 < δ / (a₂ - a) := div_pos hδ_pos ha2_pos
          linarith
        rcases exists_concave_triple h₁a ha₂ htσ hσs hy_lt hm_lo hm_hi with
          ⟨H, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, hHa⟩
        refine ⟨H, σ, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, ?_⟩
        rw [hHa, min_eq_left hcmp]
        dsimp only [y_a]
        linarith
      · let δ : ℝ := min ((g - g₀) / 2) (η * (a₂ - a) / (3 * a))
        have hδ_pos : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hη ha2_pos) (by linarith))
        have hδ_lt_gap : δ < g - g₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hδ_a : a * (δ / (a₂ - a)) < η / 2 := by
          have hC2_pos : 0 < a / (a₂ - a) := div_pos ha_pos ha2_pos
          have h1 := mul_le_mul_of_nonneg_left
            (min_le_right ((g - g₀) / 2) (η * (a₂ - a) / (3 * a))) (le_of_lt hC2_pos)
          have h2 : a / (a₂ - a) * (η * (a₂ - a) / (3 * a)) = η / 3 := by field_simp <;> ring
          have h3 : a * (δ / (a₂ - a)) = a / (a₂ - a) * δ := by ring
          linarith
        let y_a : ℝ := g - δ
        have hy_lt : y_a < g := by dsimp only [y_a]; linarith
        have hg₀_lt_y : g₀ < y_a := by dsimp only [y_a]; linarith
        let D : ℝ := (y_a - g₀) * (a₂ - a₁) / ((a - a₁) * (a₂ - a))
        have hD_pos : 0 < D := div_pos (mul_pos (by linarith) h12_pos) (mul_pos h1a_pos ha2_pos)
        let ε : ℝ := min (D / 2) (η / (3 * a))
        have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hη (by linarith))
        have hε_lt_D : ε < D := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hε_a : a * ε < η / 2 := by
          have h1 := mul_le_mul_of_nonneg_left
            (min_le_right (D / 2) (η / (3 * a))) (le_of_lt ha_pos)
          have h2 : a * (η / (3 * a)) = η / 3 := by field_simp <;> ring
          linarith
        let m : ℝ := (G a₂ - y_a) / (a₂ - a) + ε
        have hm_lo : (G a₂ - y_a) / (a₂ - a) < m := by dsimp only [m]; linarith
        have hm_hi : m < (y_a - G a₁) / (a - a₁) := by
          have hD_eq : (y_a - G a₁) / (a - a₁) - (G a₂ - y_a) / (a₂ - a) = D := hgap y_a
          dsimp only [m]; linarith
        rcases exists_concave_triple h₁a ha₂ htσ hσs hy_lt hm_lo hm_hi with
          ⟨H, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, hHa⟩
        refine ⟨H, m, hH_conc, hHa1, hHa2, hHd1, hHd2, hHda, ?_⟩
        have hval : y_a + a * m =
            g + a * ((G a₂ - g) / (a₂ - a)) - δ + a * (δ / (a₂ - a)) + a * ε := by
          dsimp only [m, y_a]
          field_simp <;> ring
        rw [hHa, min_eq_right hcmp]
        linarith

end StiffnessLimit
