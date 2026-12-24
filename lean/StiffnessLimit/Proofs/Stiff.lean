/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # Corollary 2.2 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma concave_touch_second_deriv_nonpos (G G' H : ℝ → ℝ) (G'' : ℝ)
    (hH : ConcaveOn ℝ (Ioi 0) H)
    (hG : ∀ᶠ a in 𝓝 (1 : ℝ), HasDerivAt G (G' a) a)
    (hG' : HasDerivAt G' G'' 1)
    (hle : ∀ᶠ a in 𝓝 (1 : ℝ), G a ≤ H a)
    (heq : G 1 = H 1) : G'' ≤ 0 := by
  by_contra hnot
  have hpos : 0 < G'' := lt_of_not_ge hnot
  have hslope : ∀ᶠ a in 𝓝 (1 : ℝ), a ≠ 1 → 0 < slope G' 1 a := by
    have hG'_univ : HasDerivWithinAt G' G'' univ 1 := hG'.hasDerivWithinAt
    have h : ∀ᶠ a in 𝓝[univ \ {1}] (1 : ℝ), slope G' 1 a ∈ Ioi (0 : ℝ) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hG'_univ).eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at h
    refine h.mono fun a ha hne ↦ ?_
    have hmem : a ∈ (univ : Set ℝ) \ {1} := by
      rw [mem_diff]
      exact ⟨mem_univ a, fun h1 ↦ hne (mem_singleton_iff.mp h1)⟩
    exact mem_Ioi.mp (ha hmem)
  have hall : ∀ᶠ a in 𝓝 (1 : ℝ),
      (a ≠ 1 → 0 < slope G' 1 a) ∧ HasDerivAt G (G' a) a ∧ G a ≤ H a ∧ (0 : ℝ) < a := by
    filter_upwards [hslope, hG, hle, Ioi_mem_nhds zero_lt_one] with a h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hall
  set ε : ℝ := δ / 2 with hε_def
  have hε_pos : 0 < ε := by positivity
  have hdist_add : ∀ t ∈ Icc (0 : ℝ) ε, dist (1 + t) 1 < δ := by
    intro t ht
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
    linarith [ht.2, hε_def]
  have hdist_sub : ∀ t ∈ Icc (0 : ℝ) ε, dist (1 - t) 1 < δ := by
    intro t ht
    rw [Real.dist_eq, show (1 - t) - 1 = -t by ring, abs_neg, abs_of_nonneg ht.1]
    linarith [ht.2, hε_def]
  let h : ℝ → ℝ := fun t ↦ G (1 + t) + G (1 - t) - 2 * G 1
  have hh_deriv : ∀ t ∈ Icc (0 : ℝ) ε, HasDerivAt h (G' (1 + t) - G' (1 - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub 1
    have hG1 : HasDerivAt (fun s : ℝ ↦ G (1 + s)) (G' (1 + t) * 1) t :=
      ((hδ (hdist_add t ht)).2.1).comp t h1
    have hG2 : HasDerivAt (fun s : ℝ ↦ G (1 - s)) (G' (1 - t) * (-1)) t :=
      ((hδ (hdist_sub t ht)).2.1).comp t h2
    have hsum1 : HasDerivAt (fun s : ℝ ↦ G (1 + s) + G (1 - s))
        (G' (1 + t) * 1 + G' (1 - t) * (-1)) t :=
      hG1.add hG2
    have hsum : HasDerivAt h (G' (1 + t) * 1 + G' (1 - t) * (-1)) t :=
      hsum1.sub_const (2 * G 1)
    rwa [show G' (1 + t) * 1 + G' (1 - t) * (-1) = G' (1 + t) - G' (1 - t) by ring] at hsum
  have hh_cont : ContinuousOn h (Icc 0 ε) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope h (fun t ↦ G' (1 + t) - G' (1 - t))
    hε_pos hh_cont (fun t ht ↦ hh_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hc_mem : c ∈ Icc (0 : ℝ) ε := ⟨hc.1.le, hc.2.le⟩
  have hs1 : 0 < slope G' 1 (1 + c) := (hδ (hdist_add c hc_mem)).1 (by linarith [hc.1])
  have hs2 : 0 < slope G' 1 (1 - c) := (hδ (hdist_sub c hc_mem)).1 (by linarith [hc.1])
  rw [slope_def_field, add_sub_cancel_left] at hs1
  rw [slope_def_field, show (1 - c) - 1 = -c by ring] at hs2
  have hG'_gt : G' 1 < G' (1 + c) := by
    have hm := mul_pos hs1 hc.1
    rw [div_mul_cancel₀ _ hc.1.ne'] at hm
    linarith
  have hG'_lt : G' (1 - c) < G' 1 := by
    have hnc : -c < 0 := by linarith [hc.1]
    have hm := mul_neg_of_pos_of_neg hs2 hnc
    rw [div_mul_cancel₀ _ hnc.ne] at hm
    linarith
  have hh_pos : 0 < h ε := by
    have hh0 : h 0 = 0 := by simp only [h]; ring
    rw [hh0, sub_zero, sub_zero] at hceq
    have hdiv : 0 < h ε / ε := by linarith
    have hm := mul_pos hdiv hε_pos
    rwa [div_mul_cancel₀ _ hε_pos.ne'] at hm
  have hplus := hδ (hdist_add ε ⟨hε_pos.le, le_rfl⟩)
  have hminus := hδ (hdist_sub ε ⟨hε_pos.le, le_rfl⟩)
  have hconc := hH.2 hplus.2.2.2 hminus.2.2.2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconc
  rw [show (1 / 2 : ℝ) * (1 + ε) + 1 / 2 * (1 - ε) = 1 by ring] at hconc
  have hh_nonpos : h ε ≤ 0 := by
    change G (1 + ε) + G (1 - ε) - 2 * G 1 ≤ 0
    linarith [hplus.2.2.1, hminus.2.2.1, heq, hconc]
  linarith

private lemma concave_secant_ineq {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (z - y) * G x + (y - x) * G z ≤ (z - x) * G y := by
  have hxz : 0 < z - x := by linarith
  have ha : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) hxz.le
  have hb : 0 ≤ (y - x) / (z - x) := div_nonneg (by linarith) hxz.le
  have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by
    rw [← add_div, show z - y + (y - x) = z - x by ring, div_self hxz.ne']
  have hconc := hG.2 hx (by linarith : 0 < z) ha hb hab
  simp only [smul_eq_mul] at hconc
  have hcomb : (z - y) / (z - x) * x + (y - x) / (z - x) * z = y := by
    have hm : ((z - y) / (z - x) * x + (y - x) / (z - x) * z) * (z - x) = y * (z - x) := by
      calc ((z - y) / (z - x) * x + (y - x) / (z - x) * z) * (z - x)
          = (z - y) / (z - x) * (z - x) * x + (y - x) / (z - x) * (z - x) * z := by ring
        _ = (z - y) * x + (y - x) * z := by
            rw [div_mul_cancel₀ _ hxz.ne', div_mul_cancel₀ _ hxz.ne']
        _ = y * (z - x) := by ring
    exact mul_right_cancel₀ hxz.ne' hm
  rw [hcomb] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hxz.le
  have hlhs : (z - x) * ((z - y) / (z - x) * G x + (y - x) / (z - x) * G z) =
      (z - y) * G x + (y - x) * G z := by
    calc (z - x) * ((z - y) / (z - x) * G x + (y - x) / (z - x) * G z)
        = (z - y) / (z - x) * (z - x) * G x + (y - x) / (z - x) * (z - x) * G z := by ring
      _ = (z - y) * G x + (y - x) * G z := by
          rw [div_mul_cancel₀ _ hxz.ne', div_mul_cancel₀ _ hxz.ne']
  linarith

private lemma concave_slope_le_left {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    slope G x z ≤ slope G x y := by
  have h := concave_secant_ineq hG hx hxy hyz
  rw [slope_def_field, slope_def_field, div_le_div_iff₀ (by linarith) (by linarith)]
  have hident : (G y - G x) * (z - x) - (G z - G x) * (y - x) =
      (z - x) * G y - ((z - y) * G x + (y - x) * G z) := by ring
  linarith

private lemma concave_slope_le_mid {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    slope G y z ≤ slope G y x := by
  have h := concave_secant_ineq hG hx hxy hyz
  rw [slope_def_field, slope_def_field]
  rw [show (G x - G y) / (x - y) = (G y - G x) / (y - x) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hident : (G y - G x) * (z - y) - (G z - G y) * (y - x) =
      (z - x) * G y - ((z - y) * G x + (y - x) * G z) := by ring
  linarith

private lemma concave_slope_le_right {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    slope G z y ≤ slope G z x := by
  have h := concave_secant_ineq hG hx hxy hyz
  rw [slope_def_field, slope_def_field]
  rw [show (G y - G z) / (y - z) = (G z - G y) / (z - y) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  rw [show (G x - G z) / (x - z) = (G z - G x) / (z - x) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hident : (G z - G x) * (z - y) - (G z - G y) * (z - x) =
      (z - x) * G y - ((z - y) * G x + (y - x) * G z) := by ring
  linarith

private lemma concave_exists_hasDerivWithinAt_Ioi {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {b : ℝ} (hb : 0 < b) : ∃ R, HasDerivWithinAt G R (Ioi b) b := by
  let S : Set ℝ := (slope G b) '' Ioi b
  have hS_ne : S.Nonempty := ⟨slope G b (b + 1), b + 1, mem_Ioi.mpr (lt_add_one b), rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨slope G b (b / 2), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact concave_slope_le_mid hG (by linarith) (by linarith) hy
  refine ⟨sSup S, hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  have hdiff : Ioi b \ {b} = Ioi b := by
    ext y
    simp only [mem_diff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_gt
  rw [hdiff, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hay₀⟩ := exists_lt_of_lt_csSup hS_ne ha
    filter_upwards [Ioo_mem_nhdsGT hy₀] with y hy
    exact lt_of_lt_of_le hay₀ (concave_slope_le_left hG hb hy.1 hy.2)
  · intro c hc
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact lt_of_le_of_lt (le_csSup hS_bdd ⟨y, hy, rfl⟩) hc

private lemma concave_exists_hasDerivWithinAt_Iio {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {b : ℝ} (hb : 0 < b) : ∃ L, HasDerivWithinAt G L (Iio b) b := by
  let T : Set ℝ := (slope G b) '' Ioo 0 b
  have hT_ne : T.Nonempty := ⟨slope G b (b / 2), b / 2, ⟨by linarith, by linarith⟩, rfl⟩
  have hT_bdd : BddBelow T := by
    refine ⟨slope G b (b + 1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact concave_slope_le_mid hG hx.1 hx.2 (by linarith)
  refine ⟨sInf T, hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  have hdiff : Iio b \ {b} = Iio b := by
    ext x
    simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_lt
  rw [hdiff, tendsto_order]
  constructor
  · intro a ha
    filter_upwards [Ioo_mem_nhdsLT hb] with x hx
    exact lt_of_lt_of_le ha (csInf_le hT_bdd ⟨x, hx, rfl⟩)
  · intro c hc
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀c⟩ := exists_lt_of_csInf_lt hT_ne hc
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
    exact lt_of_le_of_lt (concave_slope_le_right hG hx₀.1 hx.1 hx.2) hx₀c

private lemma concave_deriv_antitone {G : ℝ → ℝ} (hG : ConcaveOn ℝ (Ioi 0) G)
    {b₂ b₁ d₂ d₁ : ℝ} (hb₂ : 0 < b₂) (h12 : b₂ < b₁)
    (hd₂ : HasDerivWithinAt G d₂ (Ioi b₂) b₂ ∨ HasDerivWithinAt G d₂ (Iio b₂) b₂)
    (hd₁ : HasDerivWithinAt G d₁ (Ioi b₁) b₁ ∨ HasDerivWithinAt G d₁ (Iio b₁) b₁) :
    d₁ ≤ d₂ := by
  have hdiff_oi : ∀ b : ℝ, Ioi b \ {b} = Ioi b := fun b ↦ by
    ext y
    simp only [mem_diff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_gt
  have hdiff_io : ∀ b : ℝ, Iio b \ {b} = Iio b := fun b ↦ by
    ext y
    simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_lt
  have hm_le : slope G b₂ b₁ ≤ d₂ := by
    rcases hd₂ with hR | hL
    · have ht := hasDerivWithinAt_iff_tendsto_slope.mp hR
      rw [hdiff_oi] at ht
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT h12] with y hy
      exact concave_slope_le_left hG hb₂ hy.1 hy.2
    · have ht := hasDerivWithinAt_iff_tendsto_slope.mp hL
      rw [hdiff_io] at ht
      refine ge_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT hb₂] with x hx
      exact concave_slope_le_mid hG hx.1 hx.2 h12
  have hd₁_le : d₁ ≤ slope G b₂ b₁ := by
    have hsym : slope G b₂ b₁ = slope G b₁ b₂ := by
      rw [slope_def_field, slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hsym]
    rcases hd₁ with hR | hL
    · have ht := hasDerivWithinAt_iff_tendsto_slope.mp hR
      rw [hdiff_oi] at ht
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact concave_slope_le_mid hG hb₂ h12 hy
    · have ht := hasDerivWithinAt_iff_tendsto_slope.mp hL
      rw [hdiff_io] at ht
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsLT h12] with x hx
      exact concave_slope_le_right hG hb₂ hx.1 hx.2
  exact hd₁_le.trans hm_le

private lemma monotone_deriv_nonneg {G : ℝ → ℝ} (hG : MonotoneOn G (Ioi 0))
    {b d : ℝ} (hb : 0 < b)
    (hd : HasDerivWithinAt G d (Ioi b) b ∨ HasDerivWithinAt G d (Iio b) b) :
    0 ≤ d := by
  rcases hd with hR | hL
  · have ht := hasDerivWithinAt_iff_tendsto_slope.mp hR
    have hdiff : Ioi b \ {b} = Ioi b := by
      ext y
      simp only [mem_diff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_gt
    rw [hdiff] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (hG hb (hb.trans hy) hy.le)) (sub_nonneg.mpr hy.le)
  · have ht := hasDerivWithinAt_iff_tendsto_slope.mp hL
    have hdiff : Iio b \ {b} = Iio b := by
      ext x
      simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
      exact ne_of_lt
    rw [hdiff] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hb] with x hx
    rw [slope_def_field, ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_nonneg (sub_nonneg.mpr (hG hx.1 hb hx.2.le)) (sub_nonneg.mpr hx.2.le)

private lemma hasDerivWithinAt_Iio_of_Ioo {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (h : HasDerivWithinAt f f' (Ioo a b) b) : HasDerivWithinAt f f' (Iio b) b := by
  rw [hasDerivWithinAt_iff_tendsto_slope] at h ⊢
  have h1 : Ioo a b \ {b} = Ioo a b := by
    ext x
    simp only [mem_diff, mem_Ioo, mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hx ↦ ne_of_lt hx.2
  have h2 : Iio b \ {b} = Iio b := by
    ext x
    simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]
    exact ne_of_lt
  rw [h1] at h
  rw [h2]
  exact h.mono_left (le_inf inf_le_left (le_principal_iff.mpr (Ioo_mem_nhdsLT hab)))

private lemma rpow_neg_lt_rpow_neg {x y p : ℝ} (hx : 0 < x) (hxy : x < y) (hp : 0 < p) :
    y ^ (-p) < x ^ (-p) := by
  have hy : 0 < y := hx.trans hxy
  rw [Real.rpow_neg hx.le, Real.rpow_neg hy.le]
  have h1 : x ^ p < y ^ p := Real.rpow_lt_rpow hx.le hxy hp
  have hpx : 0 < x ^ p := Real.rpow_pos_of_pos hx p
  have hpy : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  by_contra h
  have hle : (x ^ p)⁻¹ ≤ (y ^ p)⁻¹ := le_of_not_gt h
  have hmx : x ^ p * (x ^ p)⁻¹ = 1 := mul_inv_cancel₀ hpx.ne'
  have hmy : y ^ p * (y ^ p)⁻¹ = 1 := mul_inv_cancel₀ hpy.ne'
  have hinv : 0 < (y ^ p)⁻¹ := inv_pos.mpr hpy
  nlinarith

private lemma hasDerivWithinAt_G_of_E {E : ℝ → ℝ} {V p : ℝ} (hV : 0 < V)
    (hEp : HasDerivWithinAt E (-p) (Ioi V) V ∨ HasDerivWithinAt E (-p) (Iio V) V) :
    HasDerivWithinAt (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a)
      ((3 * p * V - E V) * V ^ (2 / 3 : ℝ)) (Ioi (V ^ (-(1 / 3 : ℝ)))) (V ^ (-(1 / 3 : ℝ))) ∨
    HasDerivWithinAt (fun a : ℝ ↦ E (a ^ (-3 : ℝ)) / a)
      ((3 * p * V - E V) * V ^ (2 / 3 : ℝ)) (Iio (V ^ (-(1 / 3 : ℝ)))) (V ^ (-(1 / 3 : ℝ))) := by
  set b : ℝ := V ^ (-(1 / 3 : ℝ))
  have hb : 0 < b := Real.rpow_pos_of_pos hV _
  have hb_cube : b ^ (-3 : ℝ) = V := by
    dsimp only [b]
    rw [← Real.rpow_mul hV.le]
    norm_num
  have hψ : HasDerivAt (fun a : ℝ ↦ a ^ (-3 : ℝ)) ((-3 : ℝ) * b ^ ((-3 : ℝ) - 1)) b :=
    Real.hasDerivAt_rpow_const (Or.inl hb.ne')
  have hval : ((-p) * ((-3 : ℝ) * b ^ ((-3 : ℝ) - 1)) * b - E (b ^ (-3 : ℝ)) * 1) / b ^ 2 =
      (3 * p * V - E V) * V ^ (2 / 3 : ℝ) := by
    have hb4 : b ^ ((-3 : ℝ) - 1) * b = V := by
      calc b ^ ((-3 : ℝ) - 1) * b
          = b ^ ((-3 : ℝ) - 1) * b ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = b ^ (((-3 : ℝ) - 1) + 1) := by rw [← Real.rpow_add hb]
        _ = b ^ (-3 : ℝ) := by norm_num
        _ = V := hb_cube
    have hb2 : (b ^ 2)⁻¹ = V ^ (2 / 3 : ℝ) := by
      calc (b ^ 2)⁻¹
          = (b ^ ((2 : ℕ) : ℝ))⁻¹ := by rw [Real.rpow_natCast]
        _ = b ^ (-((2 : ℕ) : ℝ)) := by rw [← Real.rpow_neg hb.le]
        _ = (V ^ (-(1 / 3 : ℝ))) ^ (-2 : ℝ) := by dsimp only [b]; norm_num
        _ = V ^ (-(1 / 3 : ℝ) * (-2 : ℝ)) := by rw [← Real.rpow_mul hV.le]
        _ = V ^ (2 / 3 : ℝ) := by norm_num
    rw [hb_cube, div_eq_mul_inv, hb2]
    have hnum : (-p) * ((-3 : ℝ) * b ^ ((-3 : ℝ) - 1)) * b - E V * 1 =
        3 * p * (b ^ ((-3 : ℝ) - 1) * b) - E V := by ring
    rw [hnum, hb4]
  rcases hEp with hR | hL
  · right
    have hmaps : MapsTo (fun a : ℝ ↦ a ^ (-3 : ℝ)) (Ioo 0 b) (Ioi V) := by
      intro a ha
      change V < a ^ (-3 : ℝ)
      rw [← hb_cube]
      exact rpow_neg_lt_rpow_neg ha.1 ha.2 (by norm_num : (0 : ℝ) < 3)
    have hcomp : HasDerivWithinAt (fun a : ℝ ↦ E (a ^ (-3 : ℝ)))
        ((-p) * ((-3 : ℝ) * b ^ ((-3 : ℝ) - 1))) (Ioo 0 b) b := by
      have hR' : HasDerivWithinAt E (-p) (Ioi V) (b ^ (-3 : ℝ)) := by rwa [hb_cube]
      exact hR'.comp b hψ.hasDerivWithinAt hmaps
    have hdiv := hcomp.div (hasDerivAt_id' b).hasDerivWithinAt hb.ne'
    rw [hval] at hdiv
    exact hasDerivWithinAt_Iio_of_Ioo hb hdiv
  · left
    have hmaps : MapsTo (fun a : ℝ ↦ a ^ (-3 : ℝ)) (Ioi b) (Iio V) := by
      intro a ha
      change a ^ (-3 : ℝ) < V
      rw [← hb_cube]
      exact rpow_neg_lt_rpow_neg hb ha (by norm_num : (0 : ℝ) < 3)
    have hcomp : HasDerivWithinAt (fun a : ℝ ↦ E (a ^ (-3 : ℝ)))
        ((-p) * ((-3 : ℝ) * b ^ ((-3 : ℝ) - 1))) (Ioi b) b := by
      have hL' : HasDerivWithinAt E (-p) (Iio V) (b ^ (-3 : ℝ)) := by rwa [hb_cube]
      exact hL'.comp b hψ.hasDerivWithinAt hmaps
    have hdiv := hcomp.div (hasDerivAt_id' b).hasDerivWithinAt hb.ne'
    rwa [hval] at hdiv

/-- The bound at one volume from a concave function above: if `E(V a⁻³) / a ≤ H(a)` near `a = 1` with equality at `1` and `H` is concave, then
`B_S ≤ 2P - (2/9) E/V`. -/
theorem stiff_of_touch (E H : ℝ → ℝ) (V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt E V) (hH : ConcaveOn ℝ (Ioi 0) H)
    (hle : ∀ᶠ a in 𝓝 (1 : ℝ), E (V * a ^ (-3 : ℝ)) / a ≤ H a) (heq : E V = H 1) :
    bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) := by
  let G : ℝ → ℝ := fun a ↦ E (V * a ^ (-3 : ℝ)) / a
  let G' : ℝ → ℝ := fun a ↦
    (-3 * V) * (a ^ (-5 : ℝ) * deriv E (V * a ^ (-3 : ℝ))) - a ^ (-2 : ℝ) * E (V * a ^ (-3 : ℝ))
  have hv1 : HasDerivAt (fun a : ℝ ↦ V * a ^ (-3 : ℝ)) (-3 * V) 1 := by
    have h0 : HasDerivAt (fun a : ℝ ↦ a ^ (-3 : ℝ)) ((-3 : ℝ) * (1 : ℝ) ^ ((-3 : ℝ) - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    convert h0.const_mul V using 1
    rw [Real.one_rpow]
    ring
  have hE_near : ∀ᶠ a in 𝓝 (1 : ℝ), DifferentiableAt ℝ E (V * a ^ (-3 : ℝ)) := by
    have ht : Tendsto (fun a : ℝ ↦ V * a ^ (-3 : ℝ)) (𝓝 1) (𝓝 V) := by
      simpa [Real.one_rpow] using hv1.continuousAt.tendsto
    exact ht.eventually h2.1
  have hG_deriv : ∀ᶠ a in 𝓝 (1 : ℝ), HasDerivAt G (G' a) a := by
    filter_upwards [hE_near, Ioi_mem_nhds zero_lt_one] with a hEa ha
    have h0 : HasDerivAt (fun x : ℝ ↦ x ^ (-3 : ℝ)) ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) a :=
      Real.hasDerivAt_rpow_const (Or.inl ha.ne')
    have hva : HasDerivAt (fun x : ℝ ↦ V * x ^ (-3 : ℝ)) (V * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1))) a :=
      h0.const_mul V
    have hga : HasDerivAt (fun x : ℝ ↦ E (V * x ^ (-3 : ℝ)))
        (deriv E (V * a ^ (-3 : ℝ)) * (V * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)))) a :=
      hEa.hasDerivAt.comp a hva
    have hGa := hga.div (hasDerivAt_id' a) ha.ne'
    convert hGa using 1
    have hpow5 : a ^ ((-3 : ℝ) - 1) * a / a ^ 2 = a ^ (-5 : ℝ) := by
      have ha2 : a ^ ((2 : ℕ) : ℝ) = a ^ 2 := Real.rpow_natCast a 2
      calc a ^ ((-3 : ℝ) - 1) * a / a ^ 2
          = a ^ ((-3 : ℝ) - 1) * a ^ (1 : ℝ) * (a ^ ((2 : ℕ) : ℝ))⁻¹ := by
            rw [Real.rpow_one, ha2, div_eq_mul_inv]
        _ = a ^ (((-3 : ℝ) - 1) + 1) * a ^ (-((2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add ha, ← Real.rpow_neg ha.le]
        _ = a ^ ((((-3 : ℝ) - 1) + 1) + -((2 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add ha]
        _ = a ^ (-5 : ℝ) := by norm_num
    have hpow2 : (1 : ℝ) / a ^ 2 = a ^ (-2 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast a 2, ← Real.rpow_neg ha.le]
      norm_num
    dsimp only [G']
    calc (-3 * V) * (a ^ (-5 : ℝ) * deriv E (V * a ^ (-3 : ℝ))) - a ^ (-2 : ℝ) * E (V * a ^ (-3 : ℝ))
        = (-3 * V) * ((a ^ ((-3 : ℝ) - 1) * a / a ^ 2) * deriv E (V * a ^ (-3 : ℝ))) -
            (1 / a ^ 2) * E (V * a ^ (-3 : ℝ)) := by rw [hpow5, hpow2]
      _ = (deriv E (V * a ^ (-3 : ℝ)) * (V * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1))) * a -
            E (V * a ^ (-3 : ℝ)) * 1) / a ^ 2 := by ring
  have hG'_deriv : HasDerivAt G' (9 * V ^ 2 * deriv (deriv E) V + 18 * V * deriv E V + 2 * E V) 1 := by
    have hE1 : HasDerivAt (fun a : ℝ ↦ E (V * a ^ (-3 : ℝ))) (deriv E V * (-3 * V)) 1 := by
      have h : HasDerivAt E (deriv E V) (V * (1 : ℝ) ^ (-3 : ℝ)) := by
        simpa [Real.one_rpow] using h2.1.self_of_nhds.hasDerivAt
      exact h.comp 1 hv1
    have hdE1 : HasDerivAt (fun a : ℝ ↦ deriv E (V * a ^ (-3 : ℝ))) (deriv (deriv E) V * (-3 * V)) 1 := by
      have h : HasDerivAt (deriv E) (deriv (deriv E) V) (V * (1 : ℝ) ^ (-3 : ℝ)) := by
        simpa [Real.one_rpow] using h2.2.hasDerivAt
      exact h.comp 1 hv1
    have hp5 : HasDerivAt (fun a : ℝ ↦ a ^ (-5 : ℝ)) (-5 : ℝ) 1 := by
      have h : HasDerivAt (fun a : ℝ ↦ a ^ (-5 : ℝ)) ((-5 : ℝ) * (1 : ℝ) ^ ((-5 : ℝ) - 1)) 1 :=
        Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      convert h using 1
      rw [Real.one_rpow]
      ring
    have hp2 : HasDerivAt (fun a : ℝ ↦ a ^ (-2 : ℝ)) (-2 : ℝ) 1 := by
      have h : HasDerivAt (fun a : ℝ ↦ a ^ (-2 : ℝ)) ((-2 : ℝ) * (1 : ℝ) ^ ((-2 : ℝ) - 1)) 1 :=
        Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
      convert h using 1
      rw [Real.one_rpow]
      ring
    have hcomb := ((hp5.mul hdE1).const_mul (-3 * V)).sub (hp2.mul hE1)
    convert hcomb using 1
    simp only [Real.one_rpow, mul_one]
    ring
  have hG1 : G 1 = H 1 := by
    dsimp only [G]
    rw [Real.one_rpow, mul_one, div_one, heq]
  have hle0 : 9 * V ^ 2 * deriv (deriv E) V + 18 * V * deriv E V + 2 * E V ≤ 0 :=
    concave_touch_second_deriv_nonpos G G' H _ hH hG_deriv hG'_deriv hle hG1
  have hdp : deriv (pressure E) V = -deriv (deriv E) V :=
    h2.2.hasDerivAt.neg.deriv
  have hB : bulkModulus E V = V * deriv (deriv E) V := by
    simp only [bulkModulus, hdp]
    ring
  have h9V : 0 < 9 * V := by positivity
  have hmul : (9 * V) * bulkModulus E V ≤ (9 * V) * (2 * pressure E V - 2 / 9 * (E V / V)) := by
    have hR : (9 * V) * (2 * pressure E V - 2 / 9 * (E V / V)) = 18 * V * pressure E V - 2 * E V := by
      calc (9 * V) * (2 * pressure E V - 2 / 9 * (E V / V))
          = 18 * V * pressure E V - 2 * (E V / V * V) := by ring
        _ = 18 * V * pressure E V - 2 * E V := by rw [div_mul_cancel₀ _ hV.ne']
    have hL : (9 * V) * bulkModulus E V = 9 * V ^ 2 * deriv (deriv E) V := by
      rw [hB]
      ring
    have hP : pressure E V = -deriv E V := rfl
    rw [hL, hR, hP, mul_neg]
    linarith
  exact le_of_mul_le_mul_left hmul h9V

/-- The virial theorem: if `E(V a⁻³) ≤ Kf(a) + a U` near `a = 1` with equality at `1`, then `3PV = Kf'(1) + U`. -/
theorem virial_of_touch (E Kf : ℝ → ℝ) (V U pv : ℝ) (hV : 0 < V) (hE : DifferentiableAt ℝ E V) (hK : HasDerivAt Kf pv 1)
    (hle : ∀ᶠ a in 𝓝 (1 : ℝ), E (V * a ^ (-3 : ℝ)) ≤ Kf a + a * U) (heq : E V = Kf 1 + U) : 3 * pressure E V * V = pv + U := by
  let f : ℝ → ℝ := fun a ↦ Kf a + a * U - E (V * a ^ (-3 : ℝ))
  have hmin : IsLocalMin f 1 := by
    show ∀ᶠ a in 𝓝 (1 : ℝ), f 1 ≤ f a
    filter_upwards [hle] with a ha
    change Kf 1 + 1 * U - E (V * (1 : ℝ) ^ (-3 : ℝ)) ≤ Kf a + a * U - E (V * a ^ (-3 : ℝ))
    rw [Real.one_rpow, mul_one, one_mul, heq]
    linarith
  have hv : HasDerivAt (fun a : ℝ ↦ V * a ^ (-3 : ℝ)) (-3 * V) 1 := by
    have h0 : HasDerivAt (fun a : ℝ ↦ a ^ (-3 : ℝ)) ((-3 : ℝ) * (1 : ℝ) ^ ((-3 : ℝ) - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    convert h0.const_mul V using 1
    rw [Real.one_rpow]
    ring
  have hE1 : HasDerivAt (fun a : ℝ ↦ E (V * a ^ (-3 : ℝ))) (deriv E V * (-3 * V)) 1 := by
    have h : HasDerivAt E (deriv E V) (V * (1 : ℝ) ^ (-3 : ℝ)) := by
      simpa [Real.one_rpow] using hE.hasDerivAt
    exact h.comp 1 hv
  have hf : HasDerivAt f (pv + 1 * U - deriv E V * (-3 * V)) 1 :=
    (hK.add ((hasDerivAt_id' 1).mul_const U)).sub hE1
  have h0 : pv + 1 * U - deriv E V * (-3 * V) = 0 := hmin.hasDerivAt_eq_zero hf
  simp only [pressure]
  linarith

theorem prove_cor_stiff (E : ℝ → ℝ) (hE : ObeysLaw E) (V : ℝ) (hV : 0 < V) (h2 : TwiceDiffAt E V) :
    bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) ∧
    (0 < pressure E V → bulkModulus E V / pressure E V ≤ 2 - 2 / 9 * (E V / (pressure E V * V))) ∧
    (pressure E V = 0 → bulkModulus E V * V ≤ 2 / 9 * |E V|) ∧
    ∀ BT, BT ≤ bulkModulus E V → BT ≤ 2 * pressure E V - 2 / 9 * (E V / V) := by
  have h1 : bulkModulus E V ≤ 2 * pressure E V - 2 / 9 * (E V / V) := by
    let c : ℝ := V ^ (-(1 / 3 : ℝ))
    have hc : 0 < c := Real.rpow_pos_of_pos hV _
    have hc3 : c ^ (-3 : ℝ) = V := by
      dsimp only [c]
      rw [← Real.rpow_mul hV.le]
      norm_num
    have hH_eq : ∀ a : ℝ, 0 < a →
        E (V * a ^ (-3 : ℝ)) / a = c * (E ((c * a) ^ (-3 : ℝ)) / (c * a)) := by
      intro a ha
      have hmul : (c * a) ^ (-3 : ℝ) = V * a ^ (-3 : ℝ) := by
        rw [Real.mul_rpow hc.le ha.le, hc3]
      rw [hmul]
      have hca : c * a ≠ 0 := (mul_pos hc ha).ne'
      have heq' : c * (E (V * a ^ (-3 : ℝ)) / (c * a)) * (c * a) =
          E (V * a ^ (-3 : ℝ)) / a * (c * a) := by
        calc c * (E (V * a ^ (-3 : ℝ)) / (c * a)) * (c * a)
            = E (V * a ^ (-3 : ℝ)) / (c * a) * (c * a) * c := by ring
          _ = E (V * a ^ (-3 : ℝ)) * c := by rw [div_mul_cancel₀ _ hca]
          _ = E (V * a ^ (-3 : ℝ)) / a * a * c := by rw [div_mul_cancel₀ _ ha.ne']
          _ = E (V * a ^ (-3 : ℝ)) / a * (c * a) := by ring
      exact (mul_right_cancel₀ hca heq').symm
    have hH : ConcaveOn ℝ (Ioi 0) (fun a ↦ E (V * a ^ (-3 : ℝ)) / a) := by
      refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hy0 : 0 < y := mem_Ioi.mp hy
      have hx' : 0 < c * x := mul_pos hc hx0
      have hy' : 0 < c * y := mul_pos hc hy0
      have hxy : 0 < u * x + v * y := by
        rcases hu.eq_or_lt with rfl | hu'
        · have hv1 : v = 1 := by linarith
          rw [zero_mul, zero_add, hv1, one_mul]
          exact hy0
        · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx0) (mul_nonneg hv hy0.le)
      have hconc := hE.1.2 hx' hy' hu hv huv
      simp only [smul_eq_mul] at hconc ⊢
      have hlin : u * (c * x) + v * (c * y) = c * (u * x + v * y) := by ring
      rw [hlin] at hconc
      have hmul := mul_le_mul_of_nonneg_left hconc hc.le
      rw [hH_eq x hx0, hH_eq y hy0, hH_eq (u * x + v * y) hxy]
      linarith
    exact stiff_of_touch E (fun a ↦ E (V * a ^ (-3 : ℝ)) / a) V hV h2 hH
      (Eventually.of_forall fun _ ↦ le_rfl) (by simp)
  refine ⟨h1, ?_, ?_, fun BT hBT ↦ hBT.trans h1⟩
  · intro hp
    rw [div_le_iff₀ hp]
    have h1_div : E V / (pressure E V * V) * pressure E V = E V / V := by
      rw [mul_comm (pressure E V) V, ← div_div, div_mul_cancel₀ _ hp.ne']
    have hident : (2 - 2 / 9 * (E V / (pressure E V * V))) * pressure E V =
        2 * pressure E V - 2 / 9 * (E V / V) := by
      calc (2 - 2 / 9 * (E V / (pressure E V * V))) * pressure E V
          = 2 * pressure E V - 2 / 9 * (E V / (pressure E V * V) * pressure E V) := by ring
        _ = 2 * pressure E V - 2 / 9 * (E V / V) := by rw [h1_div]
    linarith
  · intro hp
    have h1' : bulkModulus E V ≤ -(2 / 9 * (E V / V)) := by
      rw [hp] at h1
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1' hV.le
    have hident : -(2 / 9 * (E V / V)) * V = 2 / 9 * (-E V) := by
      calc -(2 / 9 * (E V / V)) * V
          = -(2 / 9 * (E V / V * V)) := by ring
        _ = -(2 / 9 * E V) := by rw [div_mul_cancel₀ _ hV.ne']
        _ = 2 / 9 * (-E V) := by ring
    have habs : -E V ≤ |E V| := neg_le_abs (E V)
    linarith

theorem prove_cor_stiff_one_sided (E : ℝ → ℝ) (hE : ObeysLaw E) :
    (∀ V, 0 < V → (∃ p, HasDerivWithinAt E (-p) (Ioi V) V) ∧ ∃ p, HasDerivWithinAt E (-p) (Iio V) V) ∧
    (∀ V₁ V₂ p₁ p₂, 0 < V₁ → V₁ < V₂ → (HasDerivWithinAt E (-p₁) (Ioi V₁) V₁ ∨ HasDerivWithinAt E (-p₁) (Iio V₁) V₁) →
      (HasDerivWithinAt E (-p₂) (Ioi V₂) V₂ ∨ HasDerivWithinAt E (-p₂) (Iio V₂) V₂) →
      (3 * p₁ * V₁ - E V₁) * V₁ ^ (2 / 3 : ℝ) ≤ (3 * p₂ * V₂ - E V₂) * V₂ ^ (2 / 3 : ℝ)) ∧
    ∀ V p, 0 < V → (HasDerivWithinAt E (-p) (Ioi V) V ∨ HasDerivWithinAt E (-p) (Iio V) V) → 0 ≤ 3 * p - E V / V := by
  refine ⟨?_, ?_, ?_⟩
  · intro V hV
    let G : ℝ → ℝ := fun a ↦ E (a ^ (-3 : ℝ)) / a
    let φ : ℝ → ℝ := fun W ↦ W ^ (-(1 / 3 : ℝ))
    have hb : 0 < φ V := Real.rpow_pos_of_pos hV _
    have hEG : ∀ W : ℝ, 0 < W → φ W * G (φ W) = E W := by
      intro W hW
      have hφW : 0 < φ W := Real.rpow_pos_of_pos hW _
      dsimp only [G]
      rw [mul_comm, div_mul_cancel₀ _ hφW.ne']
      congr 1
      dsimp only [φ]
      rw [← Real.rpow_mul hW.le]
      norm_num
    have hφ : HasDerivAt φ (-(1 / 3 : ℝ) * V ^ (-(1 / 3 : ℝ) - 1)) V :=
      Real.hasDerivAt_rpow_const (Or.inl hV.ne')
    constructor
    · obtain ⟨L, hL⟩ := concave_exists_hasDerivWithinAt_Iio hE.1 hb
      have hmaps : MapsTo φ (Ioi V) (Iio (φ V)) := by
        intro W hW
        exact rpow_neg_lt_rpow_neg hV hW (by norm_num : (0 : ℝ) < 1 / 3)
      have hGφ := hL.comp V hφ.hasDerivWithinAt hmaps
      have hmul := hφ.hasDerivWithinAt.mul hGφ
      have hE_oi := hmul.congr (fun W hW ↦ (hEG W (hV.trans hW)).symm) (hEG V hV).symm
      exact ⟨-_, by rw [neg_neg]; exact hE_oi⟩
    · obtain ⟨R, hR⟩ := concave_exists_hasDerivWithinAt_Ioi hE.1 hb
      have hmaps : MapsTo φ (Ioo 0 V) (Ioi (φ V)) := by
        intro W hW
        exact rpow_neg_lt_rpow_neg hW.1 hW.2 (by norm_num : (0 : ℝ) < 1 / 3)
      have hGφ := hR.comp V hφ.hasDerivWithinAt hmaps
      have hmul := hφ.hasDerivWithinAt.mul hGφ
      have hE_oo := hmul.congr (fun W hW ↦ (hEG W hW.1).symm) (hEG V hV).symm
      have hE_io := hasDerivWithinAt_Iio_of_Ioo hV hE_oo
      exact ⟨-_, by rw [neg_neg]; exact hE_io⟩
  · intro V₁ V₂ p₁ p₂ hV₁ hV₁₂ hEp₁ hEp₂
    have hV₂ : 0 < V₂ := hV₁.trans hV₁₂
    have hG₁ := hasDerivWithinAt_G_of_E hV₁ hEp₁
    have hG₂ := hasDerivWithinAt_G_of_E hV₂ hEp₂
    have hb₂ : 0 < V₂ ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hV₂ _
    have hb21 : V₂ ^ (-(1 / 3 : ℝ)) < V₁ ^ (-(1 / 3 : ℝ)) :=
      rpow_neg_lt_rpow_neg hV₁ hV₁₂ (by norm_num : (0 : ℝ) < 1 / 3)
    exact concave_deriv_antitone hE.1 hb₂ hb21 hG₂ hG₁
  · intro V p hV hEp
    have hG := hasDerivWithinAt_G_of_E hV hEp
    have hb : 0 < V ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hV _
    have hnonneg : 0 ≤ (3 * p * V - E V) * V ^ (2 / 3 : ℝ) :=
      monotone_deriv_nonneg hE.2 hb hG
    have hV23 : 0 < V ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hV _
    have hnum : 0 ≤ 3 * p * V - E V := by nlinarith
    have hdiv : 0 ≤ (3 * p * V - E V) / V := div_nonneg hnum hV.le
    have hrew : (3 * p * V - E V) / V = 3 * p - E V / V := by
      rw [sub_div, show 3 * p * V / V = 3 * p by rw [mul_div_assoc, div_self hV.ne', mul_one]]
    linarith

end StiffnessLimit
