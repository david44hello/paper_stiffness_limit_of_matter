/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Concave
public import StiffnessLimit.Proofs.Stiff

/-! # The constant 1/9 is best possible -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private def leftPress (E : ℝ → ℝ) (W : ℝ) : ℝ :=
  -derivWithin E (Ioi W) W

private def leftSlope (E : ℝ → ℝ) (a : ℝ) : ℝ :=
  (3 * leftPress E (a ^ (-3 : ℝ)) * a ^ (-3 : ℝ) - E (a ^ (-3 : ℝ))) / a ^ 2

private lemma rpow_neg_three_one_third {a : ℝ} (ha : 0 < a) :
    (a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = a⁻¹ := by
  rw [← Real.rpow_mul ha.le]
  have h : (-3 : ℝ) * (1 / 3 : ℝ) = -1 := by norm_num
  rw [h, Real.rpow_neg_one]

private lemma rpow_neg_one_third_neg_three {V : ℝ} (hV : 0 < V) :
    (V ^ (-1 / 3 : ℝ)) ^ (-3 : ℝ) = V := by
  rw [← Real.rpow_mul hV.le]
  have h : (-1 / 3 : ℝ) * (-3 : ℝ) = 1 := by norm_num
  rw [h, Real.rpow_one]

private lemma rpow_neg_three_two_thirds {a : ℝ} (ha : 0 < a) :
    (a ^ (-3 : ℝ)) ^ (2 / 3 : ℝ) = (a ^ 2)⁻¹ := by
  rw [← Real.rpow_mul ha.le]
  have h : (-3 : ℝ) * (2 / 3 : ℝ) = -(2 : ℝ) := by norm_num
  rw [h, Real.rpow_neg ha.le, Real.rpow_two]

private lemma rpow_neg_three_mul_eq_pow {a q : ℝ} {n : ℕ} (ha : 0 < a) (hq : (-3 : ℝ) * q = n) :
    (a ^ (-3 : ℝ)) ^ q = a ^ n := by
  rw [← Real.rpow_mul ha.le, hq, Real.rpow_natCast]

private lemma rpow_neg_three_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    y ^ (-3 : ℝ) < x ^ (-3 : ℝ) := by
  have hy : 0 < y := hx.trans hxy
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.le, Real.rpow_neg hy.le,
      Real.rpow_natCast, Real.rpow_natCast, ← one_div, ← one_div,
      div_lt_div_iff₀ (pow_pos hy 3) (pow_pos hx 3)]
  nlinarith [sq_nonneg x, sq_nonneg y, mul_pos hx hy]

private lemma hasDerivAt_of_Iio_Ioi {f : ℝ → ℝ} {f' x : ℝ}
    (hl : HasDerivWithinAt f f' (Iio x) x) (hr : HasDerivWithinAt f f' (Ioi x) x) :
    HasDerivAt f f' x := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [hasDerivWithinAt_iff_tendsto_slope] at hl hr
  have h1 : Iio x \ {x} = Iio x := by
    ext y; simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_lt
  have h2 : Ioi x \ {x} = Ioi x := by
    ext y; simp only [mem_diff, mem_Ioi, mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_gt
  rw [h1] at hl; rw [h2] at hr
  have h3 : ({x}ᶜ : Set ℝ) = Iio x ∪ Ioi x := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [h3, nhdsWithin_union]
  exact tendsto_sup.mpr ⟨hl, hr⟩

private lemma energy_mem_scaled (sys : Matter N) (Ω : Set E3) (k w : ℝ)
    (ϱ₀ : MixedState N sys.d) (h₀ : IsState sys Ω ϱ₀)
    (hE₀ : HasEnergies .nonrelativistic sys Ω ϱ₀ k (-w))
    {a : ℝ} (ha : 0 < a) :
    a ^ 2 * k + a * (-w) ∈ energies .nonrelativistic sys (a⁻¹ • Ω) 0 := by
  obtain ⟨Kf, _, hcurve, _, _, _, hnr⟩ := state_curve .nonrelativistic sys Ω ϱ₀ h₀ k (-w) hE₀
  obtain ⟨hstate, hE⟩ := hcurve a ha
  have hKf : Kf a = a ^ 2 * k := (hnr rfl).2 a ha
  refine ⟨strainState (a⁻¹ • 1) ϱ₀, Kf a, a * (-w), hstate, ?_, hE, by rw [hKf]⟩
  simp

private lemma G_le (sys : Matter N) (Ω : Set E3)
    (hb : IsBoundedBelow .nonrelativistic sys Ω) (k w : ℝ)
    (ϱ₀ : MixedState N sys.d) (h₀ : IsState sys Ω ϱ₀)
    (hE₀ : HasEnergies .nonrelativistic sys Ω ϱ₀ k (-w))
    {a : ℝ} (ha : 0 < a) :
    energy .nonrelativistic sys Ω 0 (a ^ (-3 : ℝ)) / a ≤ k * a - w := by
  have hmem := energy_mem_scaled sys Ω k w ϱ₀ h₀ hE₀ ha
  have hbdd : BddBelow (energies .nonrelativistic sys (a⁻¹ • Ω) 0) := hb a⁻¹ (inv_pos.mpr ha)
  have hE : energy .nonrelativistic sys Ω 0 (a ^ (-3 : ℝ)) ≤ a ^ 2 * k + a * (-w) := by
    unfold energy
    rw [rpow_neg_three_one_third ha]
    exact csInf_le hbdd hmem
  rw [div_le_iff₀ ha]
  linarith

private lemma G_increment_ge (sys : Matter N) (Ω : Set E3)
    (hb : IsBoundedBelow .nonrelativistic sys Ω) (k w : ℝ)
    (hk : ∀ ϱ K U, IsState sys Ω ϱ → HasEnergies .nonrelativistic sys Ω ϱ K U → k ≤ K)
    (ϱ₀ : MixedState N sys.d) (h₀ : IsState sys Ω ϱ₀)
    (hE₀ : HasEnergies .nonrelativistic sys Ω ϱ₀ k (-w))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    k * (b - a) ≤
      energy .nonrelativistic sys Ω 0 (b ^ (-3 : ℝ)) / b -
      energy .nonrelativistic sys Ω 0 (a ^ (-3 : ℝ)) / a := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  let G := fun x : ℝ ↦ energy .nonrelativistic sys Ω 0 (x ^ (-3 : ℝ)) / x
  change k * (b - a) ≤ G b - G a
  have hgoal : b * (G a + k * (b - a)) ≤ energy .nonrelativistic sys Ω 0 (b ^ (-3 : ℝ)) := by
    unfold energy
    rw [rpow_neg_three_one_third hb_pos]
    apply le_csInf ⟨_, energy_mem_scaled sys Ω k w ϱ₀ h₀ hE₀ hb_pos⟩
    rintro e' ⟨ϱ', K', U', hϱ', _, hE', rfl⟩
    obtain ⟨Kf, _, hcurve, _, _, _, hnr⟩ :=
      state_curve .nonrelativistic sys (b⁻¹ • Ω) ϱ' hϱ' K' U' hE'
    have hK'_ge : b ^ 2 * k ≤ K' := by
      obtain ⟨hstate1, hE1⟩ := hcurve b⁻¹ (inv_pos.mpr hb_pos)
      have hdom1 : (b⁻¹)⁻¹ • (b⁻¹ • Ω) = Ω := by
        rw [inv_inv, smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul]
      rw [hdom1] at hstate1 hE1
      have hKf1 : Kf b⁻¹ = (b⁻¹) ^ 2 * K' := (hnr rfl).2 b⁻¹ (inv_pos.mpr hb_pos)
      rw [hKf1] at hE1
      have hk1 := hk _ _ _ hstate1 hE1
      have hmul : b ^ 2 * k ≤ b ^ 2 * ((b⁻¹) ^ 2 * K') :=
        mul_le_mul_of_nonneg_left hk1 (sq_pos_of_pos hb_pos).le
      have hsimp : b ^ 2 * ((b⁻¹) ^ 2 * K') = K' := by field_simp [hb_pos.ne']
      linarith
    have hEa : energy .nonrelativistic sys Ω 0 (a ^ (-3 : ℝ)) ≤ (a / b) ^ 2 * K' + (a / b) * U' := by
      have hab_pos : 0 < a / b := div_pos ha hb_pos
      obtain ⟨hstate2, hE2⟩ := hcurve (a / b) hab_pos
      have hdom2 : (a / b)⁻¹ • (b⁻¹ • Ω) = a⁻¹ • Ω := by
        rw [smul_smul]
        have hsc : (a / b)⁻¹ * b⁻¹ = a⁻¹ := by
          rw [inv_div]
          field_simp [ha.ne', hb_pos.ne']
        rw [hsc]
      rw [hdom2] at hstate2 hE2
      have hKf2 : Kf (a / b) = (a / b) ^ 2 * K' := (hnr rfl).2 (a / b) hab_pos
      rw [hKf2] at hE2
      unfold energy
      rw [rpow_neg_three_one_third ha]
      exact csInf_le (hb a⁻¹ (inv_pos.mpr ha))
        ⟨strainState ((a / b)⁻¹ • 1) ϱ', (a / b) ^ 2 * K', (a / b) * U', hstate2, by simp, hE2, rfl⟩
    have hGa : b * G a ≤ (a / b) * K' + U' := by
      have h1 : G a ≤ ((a / b) ^ 2 * K' + (a / b) * U') / a := div_le_div_of_nonneg_right hEa ha.le
      have h2 : b * G a ≤ b * (((a / b) ^ 2 * K' + (a / b) * U') / a) :=
        mul_le_mul_of_nonneg_left h1 hb_pos.le
      have h3 : b * (((a / b) ^ 2 * K' + (a / b) * U') / a) = (a / b) * K' + U' := by
        field_simp [ha.ne', hb_pos.ne']
      linarith
    have h4 : b * (k * (b - a)) ≤ ((b - a) / b) * K' := by
      have hsub : 0 ≤ b - a := sub_nonneg.mpr hab
      have hmul : (b - a) * (b ^ 2 * k) ≤ (b - a) * K' := mul_le_mul_of_nonneg_left hK'_ge hsub
      have hdiv : ((b - a) * (b ^ 2 * k)) / b ≤ ((b - a) * K') / b :=
        div_le_div_of_nonneg_right hmul hb_pos.le
      have hL : ((b - a) * (b ^ 2 * k)) / b = b * (k * (b - a)) := by
        field_simp [hb_pos.ne']
      have hR : ((b - a) * K') / b = ((b - a) / b) * K' := by ring
      linarith
    have h5 : (a / b) * K' + ((b - a) / b) * K' = K' := by
      field_simp [hb_pos.ne']
      ring
    linarith
  have hgoal' : G a + k * (b - a) ≤ G b := by
    show G a + k * (b - a) ≤ energy .nonrelativistic sys Ω 0 (b ^ (-3 : ℝ)) / b
    rw [le_div_iff₀ hb_pos]
    linarith
  linarith

private lemma hasDerivWithinAt_Ioi_neg_p {E : ℝ → ℝ} (hE : ObeysLaw E) {W : ℝ} (hW : 0 < W) :
    HasDerivWithinAt E (-leftPress E W) (Ioi W) W := by
  obtain ⟨⟨q, hq⟩, _⟩ := (prove_cor_stiff_one_sided E hE).1 W hW
  have hdw : derivWithin E (Ioi W) W = -q := hq.derivWithin (uniqueDiffWithinAt_Ioi W)
  unfold leftPress
  rw [hdw, neg_neg]
  exact hq

private lemma hasDerivWithinAt_G_left {E : ℝ → ℝ} (hE : ObeysLaw E) {a : ℝ} (ha : 0 < a) :
    HasDerivWithinAt (fun x ↦ E (x ^ (-3 : ℝ)) / x) (leftSlope E a) (Iio a) a := by
  let W := a ^ (-3 : ℝ)
  have hW : 0 < W := Real.rpow_pos_of_pos ha (-3 : ℝ)
  have hE_d : HasDerivWithinAt E (-leftPress E W) (Ioi W) W := hasDerivWithinAt_Ioi_neg_p hE hW
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ (-3 : ℝ)) ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha.ne')
  have hmaps : MapsTo (fun x : ℝ ↦ x ^ (-3 : ℝ)) (Ioo 0 a) (Ioi W) := fun x hx ↦
    rpow_neg_three_lt hx.1 hx.2
  have hcomp_Ioo : HasDerivWithinAt (fun x ↦ E (x ^ (-3 : ℝ)))
      ((-leftPress E W) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1))) (Ioo 0 a) a :=
    hE_d.comp a hpow.hasDerivWithinAt hmaps
  have hnhds : 𝓝[Iio a] a = 𝓝[Ioo 0 a] a := by
    have h1 : Ioi 0 ∩ Iio a = Ioo 0 a := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_Ioo]
    rw [← h1]
    exact (nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha))).symm
  have hcomp : HasDerivWithinAt (fun x ↦ E (x ^ (-3 : ℝ)))
      ((-leftPress E W) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1))) (Iio a) a := by
    rw [hasDerivWithinAt_iff_tendsto_slope] at hcomp_Ioo ⊢
    have h1 : Iio a \ {a} = Iio a := by
      ext x; simp only [mem_diff, mem_Iio, mem_singleton_iff, and_iff_left_iff_imp]; exact ne_of_lt
    have h2 : Ioo 0 a \ {a} = Ioo 0 a := by
      ext x; simp only [mem_diff, mem_Ioo, mem_singleton_iff, and_iff_left_iff_imp]
      intro hx; exact ne_of_lt hx.2
    rw [h1, hnhds]
    rwa [h2] at hcomp_Ioo
  have hdiv := hcomp.div (hasDerivWithinAt_id a (Iio a)) ha.ne'
  have hdiv' : HasDerivWithinAt (fun x ↦ E (x ^ (-3 : ℝ)) / x)
      (((-leftPress E W) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) * a - E W * 1) / a ^ 2) (Iio a) a := by
    have hf : ((fun x ↦ E (x ^ (-3 : ℝ))) / id) = (fun x ↦ E (x ^ (-3 : ℝ)) / x) := by
      ext x; simp only [Pi.div_apply, id_eq]
    rw [hf] at hdiv
    dsimp only [id_eq] at hdiv
    exact hdiv
  have hval : ((-leftPress E W) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) * a - E W * 1) / a ^ 2 =
      leftSlope E a := by
    have hpow_mul : a ^ ((-3 : ℝ) - 1) * a = W := by
      calc a ^ ((-3 : ℝ) - 1) * a
          = a ^ ((-3 : ℝ) - 1) * a ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = a ^ (((-3 : ℝ) - 1) + 1) := (Real.rpow_add ha _ _).symm
        _ = W := by dsimp [W]; congr 1; norm_num
    dsimp [leftSlope]
    calc ((-leftPress E W) * ((-3 : ℝ) * a ^ ((-3 : ℝ) - 1)) * a - E W * 1) / a ^ 2
        = (3 * leftPress E W * (a ^ ((-3 : ℝ) - 1) * a) - E W) / a ^ 2 := by ring
      _ = (3 * leftPress E W * W - E W) / a ^ 2 := by rw [hpow_mul]
  rwa [hval] at hdiv'

private lemma antitoneOn_leftSlope {E : ℝ → ℝ} (hE : ObeysLaw E) :
    AntitoneOn (leftSlope E) (Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · let V₁ := a₂ ^ (-3 : ℝ)
    let V₂ := a₁ ^ (-3 : ℝ)
    have hV₁ : 0 < V₁ := Real.rpow_pos_of_pos ha₂ (-3 : ℝ)
    have hV₂ : 0 < V₂ := Real.rpow_pos_of_pos ha₁ (-3 : ℝ)
    have hV₁₂ : V₁ < V₂ := rpow_neg_three_lt ha₁ hlt
    have h1 := hasDerivWithinAt_Ioi_neg_p hE hV₁
    have h2 := hasDerivWithinAt_Ioi_neg_p hE hV₂
    have hmono := (prove_cor_stiff_one_sided E hE).2.1 V₁ V₂ (leftPress E V₁) (leftPress E V₂)
      hV₁ hV₁₂ (Or.inl h1) (Or.inl h2)
    have hV₁23 : V₁ ^ (2 / 3 : ℝ) = (a₂ ^ 2)⁻¹ := rpow_neg_three_two_thirds ha₂
    have hV₂23 : V₂ ^ (2 / 3 : ℝ) = (a₁ ^ 2)⁻¹ := rpow_neg_three_two_thirds ha₁
    rw [hV₁23, hV₂23, ← div_eq_mul_inv, ← div_eq_mul_inv] at hmono
    exact hmono

private lemma k_le_leftSlope {E : ℝ → ℝ} {k : ℝ} (hE : ObeysLaw E)
    (hinc : ∀ a b, 0 < a → a ≤ b →
      k * (b - a) ≤ E (b ^ (-3 : ℝ)) / b - E (a ^ (-3 : ℝ)) / a)
    {a : ℝ} (ha : 0 < a) :
    k ≤ leftSlope E a := by
  let G : ℝ → ℝ := fun x ↦ E (x ^ (-3 : ℝ)) / x
  have hG : HasDerivWithinAt G (leftSlope E a) (Iio a) a := hasDerivWithinAt_G_left hE ha
  rw [hasDerivWithinAt_iff_tendsto_slope] at hG
  let x : ℕ → ℝ := fun n ↦ a - a / ((n : ℝ) + 2)
  have hx_mem : ∀ n, x n ∈ Ioo 0 a := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : a / ((n : ℝ) + 2) < a := by rw [div_lt_iff₀ hn]; nlinarith
    have h2 : 0 < a / ((n : ℝ) + 2) := div_pos ha hn
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_tendsto : Tendsto x atTop (𝓝[Iio a \ {a}] a) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x ?_ (Eventually.of_forall fun n ↦ ?_)
    · have h0 : Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    · exact ⟨(hx_mem n).2, (hx_mem n).2.ne⟩
  refine ge_of_tendsto (hG.comp hx_tendsto) (Eventually.of_forall fun n ↦ ?_)
  dsimp [Function.comp]
  rw [slope_def_field]
  have h1 := hinc (x n) a (hx_mem n).1 (hx_mem n).2.le
  have hsub : 0 < a - x n := sub_pos.mpr (hx_mem n).2
  have h2 : (G (x n) - G a) / (x n - a) = (G a - G (x n)) / (a - x n) := by
    have : x n - a = -(a - x n) := by ring
    rw [this, div_neg]
    ring
  rw [h2, le_div_iff₀ hsub]
  exact h1

private lemma concave_secant_ge_leftSlope {E : ℝ → ℝ} (hE : ObeysLaw E)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    leftSlope E y * (y - x) ≤ E (y ^ (-3 : ℝ)) / y - E (x ^ (-3 : ℝ)) / x := by
  let G : ℝ → ℝ := fun t ↦ E (t ^ (-3 : ℝ)) / t
  have hy : 0 < y := hx.trans hxy
  have hG : HasDerivWithinAt G (leftSlope E y) (Iio y) y := hasDerivWithinAt_G_left hE hy
  rw [hasDerivWithinAt_iff_tendsto_slope] at hG
  let z : ℕ → ℝ := fun n ↦ y - (y - x) / ((n : ℝ) + 2)
  have hz_mem : ∀ n, z n ∈ Ioo x y := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : (y - x) / ((n : ℝ) + 2) < y - x := by rw [div_lt_iff₀ hn]; nlinarith
    have h2 : 0 < (y - x) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hxy) hn
    exact ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
  have hz_tendsto : Tendsto z atTop (𝓝[Iio y \ {y}] y) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z ?_ (Eventually.of_forall fun n ↦ ?_)
    · have h0 : Tendsto (fun n : ℕ ↦ (y - x) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    · exact ⟨(hz_mem n).2, (hz_mem n).2.ne⟩
  have hle : leftSlope E y ≤ (G y - G x) / (y - x) := by
    refine le_of_tendsto (hG.comp hz_tendsto) (Eventually.of_forall fun n ↦ ?_)
    dsimp [Function.comp]
    rw [slope_def_field]
    have hsub_yx : 0 < y - x := sub_pos.mpr hxy
    have hsub_yz : 0 < y - z n := sub_pos.mpr (hz_mem n).2
    set s := (y - z n) / (y - x)
    set t := (z n - x) / (y - x)
    have hs : 0 ≤ s := div_nonneg hsub_yz.le hsub_yx.le
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hz_mem n).1.le) hsub_yx.le
    have hst : s + t = 1 := by dsimp [s, t]; field_simp [hsub_yx.ne']; ring
    have hcomb : s * x + t * y = z n := by dsimp [s, t]; field_simp [hsub_yx.ne']; ring
    have hconc : s * G x + t * G y ≤ G (z n) := by
      have := hE.1.2 hx hy hs ht hst
      simpa only [smul_eq_mul, hcomb] using this
    have hrewrite : (G (z n) - G y) / (z n - y) = (G y - G (z n)) / (y - z n) := by
      have : z n - y = -(y - z n) := by ring
      rw [this, div_neg]; ring
    rw [hrewrite, div_le_div_iff₀ hsub_yz hsub_yx]
    have ht_eq : t = 1 - s := by linarith
    have hs_mul : s * (y - x) = y - z n := div_mul_cancel₀ _ hsub_yx.ne'
    have hkey : G y - G (z n) ≤ s * (G y - G x) := by
      rw [ht_eq] at hconc; linarith
    have hmul := mul_le_mul_of_nonneg_right hkey hsub_yx.le
    calc (G y - G (z n)) * (y - x)
        ≤ s * (G y - G x) * (y - x) := hmul
      _ = (G y - G x) * (s * (y - x)) := by ring
      _ = (G y - G x) * (y - z n) := by rw [hs_mul]
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hle

private lemma diff_E_and_p_of_diff_leftSlope {E : ℝ → ℝ} (hE : ObeysLaw E)
    {a : ℝ} (ha : 0 < a) (hg : DifferentiableAt ℝ (leftSlope E) a) :
    let V := a ^ (-3 : ℝ)
    0 < V ∧ HasDerivAt E (-leftPress E V) V ∧
      ∃ B : ℝ, HasDerivAt (leftPress E) (-(B / V)) V ∧
        a ^ 3 * deriv (leftSlope E) a = 9 * B * V - 18 * leftPress E V * V + 2 * E V := by
  intro V
  have hV : 0 < V := Real.rpow_pos_of_pos ha (-3 : ℝ)
  have hV23 : V ^ (2 / 3 : ℝ) = (a ^ 2)⁻¹ := rpow_neg_three_two_thirds ha
  obtain ⟨_, ⟨q, h_left⟩⟩ := (prove_cor_stiff_one_sided E hE).1 V hV
  have h_right : HasDerivWithinAt E (-leftPress E V) (Ioi V) V := hasDerivWithinAt_Ioi_neg_p hE hV
  have hq_eq : q = leftPress E V := by
    have hcont : ContinuousAt (leftSlope E) a := hg.continuousAt
    have hp_le_q : leftPress E V ≤ q := by
      let b : ℕ → ℝ := fun n ↦ a + 1 / ((n : ℝ) + 1)
      have hb_tendsto : Tendsto b atTop (𝓝 a) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        have hadd : Tendsto (fun n : ℕ ↦ a + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
          tendsto_const_nhds.add h0
        rwa [add_zero] at hadd
      have hgle : leftSlope E a ≤ (3 * q * V - E V) / a ^ 2 := by
        refine le_of_tendsto (hcont.tendsto.comp hb_tendsto) (Eventually.of_forall fun n ↦ ?_)
        dsimp [Function.comp]
        have hbn_gt : a < b n := by
          dsimp [b]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
        have hbn_pos : 0 < b n := ha.trans hbn_gt
        let V₁ := (b n) ^ (-3 : ℝ)
        have hV₁_pos : 0 < V₁ := Real.rpow_pos_of_pos hbn_pos (-3 : ℝ)
        have hV₁_lt : V₁ < V := rpow_neg_three_lt ha hbn_gt
        have h1 := hasDerivWithinAt_Ioi_neg_p hE hV₁_pos
        have hmono := (prove_cor_stiff_one_sided E hE).2.1 V₁ V (leftPress E V₁) q
          hV₁_pos hV₁_lt (Or.inl h1) (Or.inr h_left)
        have hV₁23 : V₁ ^ (2 / 3 : ℝ) = ((b n) ^ 2)⁻¹ := rpow_neg_three_two_thirds hbn_pos
        rw [hV₁23, hV23, ← div_eq_mul_inv, ← div_eq_mul_inv] at hmono
        exact hmono
      change (3 * leftPress E V * V - E V) / a ^ 2 ≤ (3 * q * V - E V) / a ^ 2 at hgle
      have hmul := mul_le_mul_of_nonneg_right hgle (sq_pos_of_pos ha).le
      rw [div_mul_cancel₀ _ (sq_pos_of_pos ha).ne', div_mul_cancel₀ _ (sq_pos_of_pos ha).ne'] at hmul
      exact le_of_mul_le_mul_right (by linarith) hV
    have hq_le_p : q ≤ leftPress E V := by
      let b : ℕ → ℝ := fun n ↦ a - a / ((n : ℝ) + 2)
      have hb_tendsto : Tendsto b atTop (𝓝 a) := by
        have h0 : Tendsto (fun n : ℕ ↦ a / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h0
      have hgle : (3 * q * V - E V) / a ^ 2 ≤ leftSlope E a := by
        refine ge_of_tendsto (hcont.tendsto.comp hb_tendsto) (Eventually.of_forall fun n ↦ ?_)
        dsimp [Function.comp]
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : a / ((n : ℝ) + 2) < a := by rw [div_lt_iff₀ hn]; nlinarith
        have h2 : 0 < a / ((n : ℝ) + 2) := div_pos ha hn
        have hbn_pos : 0 < b n := by dsimp [b]; linarith
        have hbn_lt : b n < a := by dsimp [b]; linarith
        let V₂ := (b n) ^ (-3 : ℝ)
        have hV₂_pos : 0 < V₂ := Real.rpow_pos_of_pos hbn_pos (-3 : ℝ)
        have hV_lt : V < V₂ := rpow_neg_three_lt hbn_pos hbn_lt
        have h2d := hasDerivWithinAt_Ioi_neg_p hE hV₂_pos
        have hmono := (prove_cor_stiff_one_sided E hE).2.1 V V₂ q (leftPress E V₂)
          hV hV_lt (Or.inr h_left) (Or.inl h2d)
        have hV₂23 : V₂ ^ (2 / 3 : ℝ) = ((b n) ^ 2)⁻¹ := rpow_neg_three_two_thirds hbn_pos
        rw [hV23, hV₂23, ← div_eq_mul_inv, ← div_eq_mul_inv] at hmono
        exact hmono
      change (3 * q * V - E V) / a ^ 2 ≤ (3 * leftPress E V * V - E V) / a ^ 2 at hgle
      have hmul := mul_le_mul_of_nonneg_right hgle (sq_pos_of_pos ha).le
      rw [div_mul_cancel₀ _ (sq_pos_of_pos ha).ne', div_mul_cancel₀ _ (sq_pos_of_pos ha).ne'] at hmul
      exact le_of_mul_le_mul_right (by linarith) hV
    exact le_antisymm hq_le_p hp_le_q
  rw [hq_eq] at h_left
  have hE_deriv : HasDerivAt E (-leftPress E V) V := hasDerivAt_of_Iio_Ioi h_left h_right
  have hV_inv : V = (a ^ 3)⁻¹ := by
    dsimp [V]
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]
  have hV_neg13 : V ^ (-1 / 3 : ℝ) = a := by
    have htmp := rpow_neg_three_mul_eq_pow ha (q := -1 / 3) (n := 1) (by norm_num)
    rwa [pow_one] at htmp
  have hV_neg23 : V ^ (-2 / 3 : ℝ) = a ^ 2 :=
    rpow_neg_three_mul_eq_pow ha (q := -2 / 3) (n := 2) (by norm_num)
  have hV_neg43 : V ^ ((-1 / 3 : ℝ) - 1) = a ^ 4 :=
    rpow_neg_three_mul_eq_pow ha (q := (-1 / 3 : ℝ) - 1) (n := 4) (by norm_num)
  have hV_neg53 : V ^ ((-2 / 3 : ℝ) - 1) = a ^ 5 :=
    rpow_neg_three_mul_eq_pow ha (q := (-2 / 3 : ℝ) - 1) (n := 5) (by norm_num)
  let h : ℝ → ℝ := fun W ↦ leftSlope E (W ^ (-1 / 3 : ℝ)) * W ^ (-2 / 3 : ℝ) + E W
  have hp_eq : leftPress E =ᶠ[𝓝 V] (fun W ↦ h W / (3 * W)) := by
    filter_upwards [Ioi_mem_nhds hV] with W hW
    have hW_pos : 0 < W := hW
    have hx_neg3 : (W ^ (-1 / 3 : ℝ)) ^ (-3 : ℝ) = W := rpow_neg_one_third_neg_three hW_pos
    have hx_sq : (W ^ (-1 / 3 : ℝ)) ^ 2 = W ^ (-2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast (W ^ (-1 / 3 : ℝ)) 2, ← Real.rpow_mul hW_pos.le]
      congr 1; norm_num
    have hW_ne : W ^ (-2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hW_pos (-2 / 3 : ℝ)).ne'
    dsimp [h, leftSlope]
    rw [hx_neg3, hx_sq, div_mul_cancel₀ _ hW_ne]
    have h3W : (3 : ℝ) * W ≠ 0 := by positivity
    rw [eq_div_iff h3W]
    ring
  have h1 : HasDerivAt (fun W : ℝ ↦ W ^ (-1 / 3 : ℝ)) ((-1 / 3 : ℝ) * V ^ ((-1 / 3 : ℝ) - 1)) V :=
    Real.hasDerivAt_rpow_const (Or.inl hV.ne')
  have h2 : HasDerivAt (leftSlope E) (deriv (leftSlope E) a) (V ^ (-1 / 3 : ℝ)) := by
    rw [hV_neg13]; exact hg.hasDerivAt
  have hcomp : HasDerivAt (fun W ↦ leftSlope E (W ^ (-1 / 3 : ℝ)))
      (deriv (leftSlope E) a * ((-1 / 3 : ℝ) * V ^ ((-1 / 3 : ℝ) - 1))) V := by
    have hcomp' := h2.comp V h1
    rwa [show (leftSlope E ∘ fun W : ℝ ↦ W ^ (-1 / 3 : ℝ)) =
      (fun W ↦ leftSlope E (W ^ (-1 / 3 : ℝ))) by ext W; exact Function.comp_apply] at hcomp'
  have h3 : HasDerivAt (fun W : ℝ ↦ W ^ (-2 / 3 : ℝ)) ((-2 / 3 : ℝ) * V ^ ((-2 / 3 : ℝ) - 1)) V :=
    Real.hasDerivAt_rpow_const (Or.inl hV.ne')
  have hmul := hcomp.mul h3
  have hh := hmul.add hE_deriv
  have hden : HasDerivAt (fun W : ℝ ↦ 3 * W) 3 V := by
    simpa using (hasDerivAt_id V).const_mul (3 : ℝ)
  have h3V_ne : (3 : ℝ) * V ≠ 0 := by positivity
  set h' := deriv (leftSlope E) a * ((-1 / 3 : ℝ) * V ^ ((-1 / 3 : ℝ) - 1)) * V ^ (-2 / 3 : ℝ) +
    leftSlope E (V ^ (-1 / 3 : ℝ)) * ((-2 / 3 : ℝ) * V ^ ((-2 / 3 : ℝ) - 1)) + (-leftPress E V)
  set p' := (h' * (3 * V) - h V * 3) / (3 * V) ^ 2
  have hp_deriv : HasDerivAt (leftPress E) p' V :=
    (hh.div hden h3V_ne).congr_of_eventuallyEq hp_eq
  refine ⟨hV, hE_deriv, -V * p', ?_, ?_⟩
  · have hBp : -(-V * p' / V) = p' := by field_simp [hV.ne']
    rwa [hBp]
  · set P := leftPress E V
    set EV := E V
    have hga : leftSlope E a = (3 * P * V - EV) / a ^ 2 := rfl
    have hhV : h V = 3 * P * V := by
      dsimp [h]
      rw [hV_neg13, hV_neg23, hga]
      field_simp [ha.ne']
      ring
    have hh' : h' = deriv (leftSlope E) a * ((-1 / 3 : ℝ) * a ^ 4) * a ^ 2 +
        ((3 * P * V - EV) / a ^ 2) * ((-2 / 3 : ℝ) * a ^ 5) + (-P) := by
      dsimp [h']
      rw [hV_neg13, hV_neg23, hV_neg43, hV_neg53, hga]
    dsimp [p']
    rw [hhV, hh', hV_inv]
    field_simp [ha.ne']
    ring

private lemma monotoneOn_slope_le {f : ℝ → ℝ} {u v M : ℝ}
    (huv : u < v) (hM : 0 < M) (hf : MonotoneOn f (Icc u v))
    (hderiv : ∀ x ∈ Ioo u v, DifferentiableAt ℝ f x → M ≤ deriv f x) :
    M * (v - u) ≤ f v - f u := by
  by_contra hlt
  push_neg at hlt
  have hfv : 0 ≤ f v - f u :=
    sub_nonneg.mpr (hf (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv.le)
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  set δ := M * (v - u) - (f v - f u)
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hδ_le : δ ≤ M * (v - u) := by linarith
  set M' := M - δ / (3 * (v - u))
  have hM'_lt : M' < M := by
    have : 0 < δ / (3 * (v - u)) := div_pos hδ_pos (by positivity)
    linarith
  have hM'_pos : 0 < M' := by
    have : δ / (3 * (v - u)) ≤ M / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  set ε := δ / (3 * M')
  have hε_pos : 0 < ε := div_pos hδ_pos (by positivity)
  have hM'_gap : f v - f u < M' * (v - u - ε) := by
    have h1 : M' * (v - u) = M * (v - u) - δ / 3 := by
      dsimp [M']; field_simp [hvu_pos.ne']
    have h2 : M' * ε = δ / 3 := by
      dsimp [ε]; field_simp [hM'_pos.ne']
    linarith
  let f_ext : ℝ → ℝ := fun x ↦ f (max u (min x v))
  have hf_ext_mono : Monotone f_ext := fun x y hxy ↦ by
    apply hf
    · exact ⟨le_max_left _ _, max_le huv.le (min_le_right _ _)⟩
    · exact ⟨le_max_left _ _, max_le huv.le (min_le_right _ _)⟩
    · exact max_le_max_left u (min_le_min_right v hxy)
  have hae : ∀ᵐ x, DifferentiableAt ℝ f_ext x := hf_ext_mono.ae_differentiableAt
  have hf_ext_eq : ∀ x ∈ Ioo u v, f_ext =ᶠ[𝓝 x] f := fun x hx ↦ by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    dsimp [f_ext]
    rw [min_eq_left hy.2.le, max_eq_right hy.1.le]
  let N : Set ℝ := {x ∈ Ioo u v | ¬ DifferentiableAt ℝ f x} ∪ {u}
  have hN_sub : {x ∈ Ioo u v | ¬ DifferentiableAt ℝ f x} ⊆ {x | ¬ DifferentiableAt ℝ f_ext x} := by
    intro x ⟨hx, hnd⟩ hdiff
    exact hnd ((hf_ext_eq x hx).differentiableAt_iff.mp hdiff)
  have hN_null : volume N = 0 :=
    measure_union_null (measure_mono_null hN_sub (ae_iff.mp hae)) (measure_singleton u)
  have hN_lt : volume (toMeasurable volume N) < ENNReal.ofReal ε := by
    rw [measure_toMeasurable, hN_null]
    exact ENNReal.ofReal_pos.mpr hε_pos
  obtain ⟨U, hNU_m, hU_open, hU_lt⟩ :=
    Measure.OuterRegular.outerRegular (measurableSet_toMeasurable volume N) (ENNReal.ofReal ε) hN_lt
  have hNU : N ⊆ U := (subset_toMeasurable volume N).trans hNU_m
  have hU_ne_top : volume U ≠ ⊤ := ne_top_of_lt (hU_lt.trans ENNReal.ofReal_lt_top)
  let ψ : ℝ → ℝ := fun x ↦ M' * (x - u) - M' * (volume (Ioo u x ∩ U)).toReal
  have hfin : ∀ x, volume (Ioo u x ∩ U) ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top hU_ne_top (measure_mono inter_subset_right)
  have hψ_upper : ∀ x y, x ≤ y → ψ y - ψ x ≤ M' * (y - x) := fun x y hxy ↦ by
    have hsub : Ioo u x ∩ U ⊆ Ioo u y ∩ U :=
      inter_subset_inter_left U (Ioo_subset_Ioo_right hxy)
    have hle : (volume (Ioo u x ∩ U)).toReal ≤ (volume (Ioo u y ∩ U)).toReal :=
      ENNReal.toReal_mono (hfin y) (measure_mono hsub)
    dsimp [ψ]
    nlinarith
  have hψ_nonneg : ∀ x y, u ≤ x → x ≤ y → 0 ≤ ψ y - ψ x := fun x y hux hxy ↦ by
    have hsub : Ioo u y ∩ U ⊆ (Ioo u x ∩ U) ∪ Ico x y := by
      intro t ⟨⟨hut, hty⟩, htU⟩
      by_cases htx : t < x
      · exact Or.inl ⟨⟨hut, htx⟩, htU⟩
      · exact Or.inr ⟨not_lt.mp htx, hty⟩
    have hle_m : volume (Ioo u y ∩ U) ≤ volume (Ioo u x ∩ U) + volume (Ico x y) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hIco : volume (Ico x y) = ENNReal.ofReal (y - x) := Real.volume_Ico
    have hle_r : (volume (Ioo u y ∩ U)).toReal ≤ (volume (Ioo u x ∩ U)).toReal + (y - x) := by
      have htop : volume (Ioo u x ∩ U) + volume (Ico x y) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨hfin x, by rw [hIco]; exact ENNReal.ofReal_ne_top⟩
      have h1 := ENNReal.toReal_mono htop hle_m
      rw [ENNReal.toReal_add (hfin x) (by rw [hIco]; exact ENNReal.ofReal_ne_top),
          hIco, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)] at h1
      exact h1
    dsimp [ψ]
    nlinarith
  have hψ_cont : ContinuousOn ψ (Ici u) := by
    rw [Metric.continuousOn_iff]
    intro x hx η hη
    refine ⟨η / M', div_pos hη hM'_pos, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total x y with hxy | hyx
    · have h1 := hψ_nonneg x y hx hxy
      have h2 := hψ_upper x y hxy
      rw [abs_of_nonneg (by linarith)]
      have h3 : y - x < η / M' := by
        rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
        exact hdist
      have h4 : M' * (y - x) < η := (lt_div_iff₀' hM'_pos).mp h3
      linarith
    · have h1 := hψ_nonneg y x hy hyx
      have h2 := hψ_upper y x hyx
      rw [abs_of_nonpos (by linarith)]
      have h3 : x - y < η / M' := by
        rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hdist
        linarith
      have h4 : M' * (x - y) < η := (lt_div_iff₀' hM'_pos).mp h3
      linarith
  have hψ_const : ∀ x y, u ≤ x → x ≤ y → Ioo x y ⊆ U → ψ y = ψ x := fun x y hux hxy hsubU ↦ by
    have hdisj : Disjoint (Ioo u x ∩ U) (Ioo x y) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt.mpr ht1.1.2.le ht2.1
    have h1 : (Ioo u x ∩ U) ∪ Ioo x y ⊆ Ioo u y ∩ U := by
      rintro t (⟨⟨hut, htx⟩, htU⟩ | ⟨hxt, hty⟩)
      · exact ⟨⟨hut, htx.trans_le hxy⟩, htU⟩
      · exact ⟨⟨hux.trans_lt hxt, hty⟩, hsubU ⟨hxt, hty⟩⟩
    have h2 : Ioo u y ∩ U ⊆ ((Ioo u x ∩ U) ∪ Ioo x y) ∪ {x} := by
      intro t ⟨⟨hut, hty⟩, htU⟩
      rcases lt_trichotomy t x with htx | rfl | hxt
      · exact Or.inl (Or.inl ⟨⟨hut, htx⟩, htU⟩)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨hxt, hty⟩)
    have hm_ge : volume (Ioo u x ∩ U) + volume (Ioo x y) ≤ volume (Ioo u y ∩ U) := by
      rw [← measure_union hdisj measurableSet_Ioo]
      exact measure_mono h1
    have hm_le : volume (Ioo u y ∩ U) ≤ volume (Ioo u x ∩ U) + volume (Ioo x y) := by
      calc volume (Ioo u y ∩ U)
          ≤ volume (((Ioo u x ∩ U) ∪ Ioo x y) ∪ {x}) := measure_mono h2
        _ ≤ volume ((Ioo u x ∩ U) ∪ Ioo x y) + volume ({x} : Set ℝ) := measure_union_le _ _
        _ = volume ((Ioo u x ∩ U) ∪ Ioo x y) := by rw [measure_singleton, add_zero]
        _ = volume (Ioo u x ∩ U) + volume (Ioo x y) := measure_union hdisj measurableSet_Ioo
    have hm_eq : volume (Ioo u y ∩ U) = volume (Ioo u x ∩ U) + ENNReal.ofReal (y - x) := by
      rw [le_antisymm hm_le hm_ge, Real.volume_Ioo]
    have hr_eq : (volume (Ioo u y ∩ U)).toReal = (volume (Ioo u x ∩ U)).toReal + (y - x) := by
      rw [hm_eq, ENNReal.toReal_add (hfin x) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
    dsimp [ψ]
    rw [hr_eq]
    ring
  have hψ_u : ψ u = 0 := by
    dsimp [ψ]
    simp
  have hψ_v : f v - f u < ψ v := by
    have hlt_m : volume (Ioo u v ∩ U) < ENNReal.ofReal ε :=
      lt_of_le_of_lt (measure_mono inter_subset_right) hU_lt
    have hlt_r : (volume (Ioo u v ∩ U)).toReal < ε := by
      by_contra hge
      push_neg at hge
      have h1 : ENNReal.ofReal ε ≤ ENNReal.ofReal (volume (Ioo u v ∩ U)).toReal :=
        ENNReal.ofReal_le_ofReal hge
      rw [ENNReal.ofReal_toReal (hfin v)] at h1
      exact not_lt.mpr h1 hlt_m
    dsimp [ψ]
    nlinarith
  let S : Set ℝ := {x ∈ Icc u v | ∀ y ∈ Icc u x, ψ y ≤ f y - f u}
  have huS : u ∈ S := ⟨left_mem_Icc.mpr huv.le, fun y hy ↦ by
    have hyu : y = u := le_antisymm hy.2 hy.1
    rw [hyu, hψ_u, sub_self]⟩
  have hSbdd : BddAbove S := ⟨v, fun x hx ↦ hx.1.2⟩
  set c := sSup S
  have huc : u ≤ c := le_csSup hSbdd huS
  have hcv : c ≤ v := csSup_le ⟨u, huS⟩ (fun x hx ↦ hx.1.2)
  have hIco : ∀ y ∈ Ico u c, ψ y ≤ f y - f u := fun y hy ↦ by
    obtain ⟨x, hxS, hyx⟩ := exists_lt_of_lt_csSup ⟨u, huS⟩ hy.2
    exact hxS.2 y ⟨hy.1, hyx.le⟩
  have hc_le : ψ c ≤ f c - f u := by
    rcases eq_or_lt_of_le huc with huc_eq | huc_lt
    · rw [← huc_eq, hψ_u, sub_self]
    · let seq : ℕ → ℝ := fun n ↦ c - (c - u) / ((n : ℝ) + 2)
      have hseq_mem : ∀ n, seq n ∈ Ico u c := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 : (c - u) / ((n : ℝ) + 2) < c - u := by rw [div_lt_iff₀ hn]; nlinarith
        have h2 : 0 < (c - u) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr huc_lt) hn
        exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
      have hseq_tendsto : Tendsto seq atTop (𝓝 c) := by
        have h0 : Tendsto (fun n : ℕ ↦ (c - u) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
        simpa using tendsto_const_nhds.sub h0
      have hψ_tendsto : Tendsto (fun n ↦ ψ (seq n)) atTop (𝓝 (ψ c)) :=
        (hψ_cont c huc).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_tendsto
            (Eventually.of_forall fun n ↦ (hseq_mem n).1))
      refine le_of_tendsto hψ_tendsto (Eventually.of_forall fun n ↦ ?_)
      have h1 := hIco (seq n) (hseq_mem n)
      have h2 : f (seq n) ≤ f c :=
        hf ⟨(hseq_mem n).1, (hseq_mem n).2.le.trans hcv⟩ ⟨huc, hcv⟩ (hseq_mem n).2.le
      linarith
  have hc_eq_v : c = v := by
    by_contra hne
    have hcv_lt : c < v := lt_of_le_of_ne hcv hne
    have hex : ∃ δ' > 0, c + δ' ≤ v ∧ ∀ y ∈ Icc c (c + δ'), ψ y - ψ c ≤ f y - f c := by
      by_cases hcU : c ∈ U
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open c hcU
        refine ⟨min (r / 2) (v - c), lt_min (half_pos hr_pos) (sub_pos.mpr hcv_lt),
          by linarith [min_le_right (r / 2) (v - c)], fun y hy ↦ ?_⟩
        have hsubU : Ioo c y ⊆ U := fun t ht ↦ hr_sub <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have : y ≤ c + r / 2 := by linarith [hy.2, min_le_left (r / 2) (v - c)]
          linarith [ht.2]
        rw [hψ_const c y huc hy.1 hsubU, sub_self]
        exact sub_nonneg.mpr
          (hf ⟨huc, hcv⟩ ⟨huc.trans hy.1, by linarith [hy.2, min_le_right (r / 2) (v - c)]⟩ hy.1)
      · have hcu_ne : c ≠ u := fun h ↦ hcU (hNU (Or.inr h))
        have huc_lt : u < c := lt_of_le_of_ne huc hcu_ne.symm
        have hdiff : DifferentiableAt ℝ f c := by
          by_contra hnd
          exact hcU (hNU (Or.inl ⟨⟨huc_lt, hcv_lt⟩, hnd⟩))
        have hd_gt : M' < deriv f c := lt_of_lt_of_le hM'_lt (hderiv c ⟨huc_lt, hcv_lt⟩ hdiff)
        have hslp := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
        have hev : {y | M' < slope f c y} ∈ 𝓝[≠] c := hslp.eventually (Ioi_mem_nhds hd_gt)
        obtain ⟨W, hW_open, hcW, hW_sub⟩ := mem_nhdsWithin.mp hev
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open c hcW
        refine ⟨min (r / 2) (v - c), lt_min (half_pos hr_pos) (sub_pos.mpr hcv_lt),
          by linarith [min_le_right (r / 2) (v - c)], fun y hy ↦ ?_⟩
        rcases eq_or_lt_of_le hy.1 with hcy_eq | hcy
        · rw [← hcy_eq, sub_self, sub_self]
        · have hdist : dist y c < r := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hcy)]
            have : y ≤ c + r / 2 := by linarith [hy.2, min_le_left (r / 2) (v - c)]
            linarith
          have hyW : y ∈ W := hr_sub (Metric.mem_ball.mpr hdist)
          have hyne : y ∈ ({c}ᶜ : Set ℝ) := by simp [hcy.ne']
          have hlt_slp : M' < slope f c y := hW_sub ⟨hyW, hyne⟩
          rw [slope_def_field] at hlt_slp
          have hmul : M' * (y - c) < f y - f c := (lt_div_iff₀ (sub_pos.mpr hcy)).mp hlt_slp
          linarith [hψ_upper c y hy.1]
    obtain ⟨δ', hδ'_pos, hcd_le, hstep⟩ := hex
    have hmem : c + δ' ∈ S := by
      refine ⟨⟨by linarith, hcd_le⟩, fun y hy ↦ ?_⟩
      rcases lt_or_ge y c with hyc | hcy
      · exact hIco y ⟨hy.1, hyc⟩
      · linarith [hstep y ⟨hcy, hy.2⟩]
    linarith [le_csSup hSbdd hmem]
  rw [hc_eq_v] at hc_le
  linarith

private lemma antitoneOn_inv_sq_bound {g : ℝ → ℝ} {a₀ C a b : ℝ}
    (ha₀ : 0 < a₀) (hC : 0 < C) (ha : a₀ < a) (hab : a < b)
    (hg : AntitoneOn g (Ioi 0))
    (hderiv : ∀ x, a₀ < x → DifferentiableAt ℝ g x → deriv g x ≤ -C / x ^ 2) :
    C * (1 / a - 1 / b) ≤ g a - g b := by
  have ha_pos : 0 < a := ha₀.trans ha
  have hb_pos : 0 < b := ha_pos.trans hab
  have hstep : ∀ u v, a₀ < u → u < v → (C / v ^ 2) * (v - u) ≤ g u - g v := fun u v hu huv ↦ by
    have hu_pos : 0 < u := ha₀.trans hu
    have hv_pos : 0 < v := hu_pos.trans huv
    have hf_mono : MonotoneOn (fun x ↦ -g x) (Icc u v) := fun x hx y hy hxy ↦
      neg_le_neg (hg (hu_pos.trans_le hx.1) (hu_pos.trans_le hy.1) hxy)
    have hf_deriv : ∀ x ∈ Ioo u v, DifferentiableAt ℝ (fun y ↦ -g y) x →
        C / v ^ 2 ≤ deriv (fun y ↦ -g y) x := fun x hx hdiff ↦ by
      have hdg : DifferentiableAt ℝ g x := by simpa using hdiff.neg
      have hdeq : deriv (fun y ↦ -g y) x = -deriv g x := hdg.hasDerivAt.neg.deriv
      rw [hdeq]
      have h1 : deriv g x ≤ -C / x ^ 2 := hderiv x (hu.trans hx.1) hdg
      have hx_pos : 0 < x := hu_pos.trans hx.1
      have hx2_le : x ^ 2 ≤ v ^ 2 := by nlinarith [hx.2]
      have h2 : C / v ^ 2 ≤ C / x ^ 2 :=
        div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hx_pos) hx2_le
      rw [neg_div] at h1
      linarith
    have hres := monotoneOn_slope_le huv (div_pos hC (sq_pos_of_pos hv_pos)) hf_mono hf_deriv
    linarith
  have hpart : ∀ n : ℕ, (C / (b / a) ^ (1 / ((n : ℝ) + 1))) * (1 / a - 1 / b) ≤ g a - g b := fun n ↦ by
    set m : ℕ := n + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hba_gt : 1 < b / a := (one_lt_div ha_pos).mpr hab
    have hba_pos : 0 < b / a := by linarith
    set r : ℝ := (b / a) ^ (1 / (m : ℝ))
    have hr_gt : 1 < r := Real.one_lt_rpow hba_gt (one_div_pos.mpr hm_pos)
    have hr_pos : 0 < r := by linarith
    have hrm : r ^ m = b / a := by
      rw [← Real.rpow_natCast r m, ← Real.rpow_mul hba_pos.le]
      have : (1 / (m : ℝ)) * (m : ℝ) = 1 := one_div_mul_cancel hm_pos.ne'
      rw [this, Real.rpow_one]
    let x : ℕ → ℝ := fun i ↦ a * r ^ i
    have hind : ∀ j : ℕ, (C / r) * (1 / x 0 - 1 / x j) ≤ g (x 0) - g (x j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1pow : (1 : ℝ) ≤ r ^ j := one_le_pow₀ hr_gt.le
        have hxk_ge : a ≤ x j := by dsimp [x]; nlinarith
        have hxk_pos : 0 < x j := ha_pos.trans_le hxk_ge
        have hxk_lt : x j < x (j + 1) := by
          dsimp [x]
          rw [pow_succ]
          nlinarith [mul_pos ha_pos (pow_pos hr_pos j)]
        have hst := hstep (x j) (x (j + 1)) (ha.trans_le hxk_ge) hxk_lt
        have halg : (C / x (j + 1) ^ 2) * (x (j + 1) - x j) =
            (C / r) * (1 / x j - 1 / x (j + 1)) := by
          have hxsucc : x (j + 1) = x j * r := by dsimp [x]; rw [pow_succ]; ring
          rw [hxsucc]
          field_simp [hxk_pos.ne', hr_pos.ne']
        linarith
    have hres := hind m
    have hx0 : x 0 = a := by simp [x]
    have hxm : x m = b := by dsimp [x]; rw [hrm]; field_simp [ha_pos.ne']
    rw [hx0, hxm] at hres
    simpa [m, r] using hres
  have hba_pos : 0 < b / a := div_pos hb_pos ha_pos
  have hr_tendsto : Tendsto (fun n : ℕ ↦ (b / a) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (b / a) ^ (1 / ((n : ℝ) + 1))) =
        (fun n : ℕ ↦ Real.exp (Real.log (b / a) * (1 / ((n : ℝ) + 1)))) := by
      ext n; exact Real.rpow_def_of_pos hba_pos _
    rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (b / a) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h0
    have h2 : Tendsto (Real.exp ∘ fun n : ℕ ↦ Real.log (b / a) * (1 / ((n : ℝ) + 1)))
        atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp h1
    rw [Real.exp_zero] at h2
    rwa [show (Real.exp ∘ fun n : ℕ ↦ Real.log (b / a) * (1 / ((n : ℝ) + 1))) =
      (fun n : ℕ ↦ Real.exp (Real.log (b / a) * (1 / ((n : ℝ) + 1)))) by
        ext n; exact Function.comp_apply] at h2
  have hL_tendsto : Tendsto (fun n : ℕ ↦ (C / (b / a) ^ (1 / ((n : ℝ) + 1))) * (1 / a - 1 / b))
      atTop (𝓝 (C * (1 / a - 1 / b))) := by
    simpa using (tendsto_const_nhds.div hr_tendsto one_ne_zero).mul tendsto_const_nhds
  exact le_of_tendsto hL_tendsto (Eventually.of_forall hpart)

theorem prove_one_ninth_is_best (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hb : IsBoundedBelow .nonrelativistic sys Ω) (k w : ℝ) (hw : 0 < w)
    (hk : ∀ ϱ K U, IsState sys Ω ϱ → HasEnergies .nonrelativistic sys Ω ϱ K U → k ≤ K)
    (ϱ₀ : MixedState N sys.d) (h₀ : IsState sys Ω ϱ₀) (hE₀ : HasEnergies .nonrelativistic sys Ω ϱ₀ k (-w))
    (c : ℝ) (hc : c < 1 / 9) (V₀ : ℝ) (hV₀ : 0 < V₀) :
    ∃ V B, 0 < V ∧ V < V₀ ∧ DifferentiableAt ℝ (energy .nonrelativistic sys Ω 0) V ∧
      HasDerivAt (fun W ↦ -derivWithin (energy .nonrelativistic sys Ω 0) (Ioi W) W) (-(B / V)) V ∧
      5 / 3 * pressure (energy .nonrelativistic sys Ω 0) V -
        c * ((2 * energy .nonrelativistic sys Ω 0 V - 3 * pressure (energy .nonrelativistic sys Ω 0) V * V) / V) < B := by
  let E := energy .nonrelativistic sys Ω 0
  have hE : ObeysLaw E := prove_matter_obeys_law .nonrelativistic sys Ω hb 0
  have hG_le : ∀ a, 0 < a → E (a ^ (-3 : ℝ)) / a ≤ k * a - w :=
    fun a ha ↦ G_le sys Ω hb k w ϱ₀ h₀ hE₀ ha
  have hG_inc : ∀ a b, 0 < a → a ≤ b →
      k * (b - a) ≤ E (b ^ (-3 : ℝ)) / b - E (a ^ (-3 : ℝ)) / a :=
    fun a b ha hab ↦ G_increment_ge sys Ω hb k w hk ϱ₀ h₀ hE₀ ha hab
  have hk_le : ∀ a, 0 < a → k ≤ leftSlope E a := fun a ha ↦ k_le_leftSlope hE hG_inc ha
  by_contra hcontra
  push_neg at hcontra
  let a₀ := V₀ ^ (-1 / 3 : ℝ)
  have ha₀ : 0 < a₀ := Real.rpow_pos_of_pos hV₀ (-1 / 3 : ℝ)
  have ha₀_neg3 : a₀ ^ (-3 : ℝ) = V₀ := rpow_neg_one_third_neg_three hV₀
  set C := (1 - 9 * c) * w
  have hC : 0 < C := mul_pos (by linarith) hw
  have hg_deriv : ∀ a, a₀ < a → DifferentiableAt ℝ (leftSlope E) a →
      deriv (leftSlope E) a ≤ -C / a ^ 2 := by
    intro a ha_gt hdiff_g
    have ha : 0 < a := ha₀.trans ha_gt
    obtain ⟨hV, hE_deriv, B, hderivp, ha3g⟩ := diff_E_and_p_of_diff_leftSlope hE ha hdiff_g
    let V := a ^ (-3 : ℝ)
    have hV_lt : V < V₀ := by rw [← ha₀_neg3]; exact rpow_neg_three_lt ha₀ ha_gt
    have hp_eq : pressure E V = leftPress E V := by
      unfold pressure
      rw [hE_deriv.deriv, neg_neg]
    have hB : B ≤ 5 / 3 * leftPress E V - c * ((2 * E V - 3 * leftPress E V * V) / V) := by
      have := hcontra V B hV hV_lt hE_deriv.differentiableAt hderivp
      rwa [hp_eq] at this
    have h9BV : 9 * B * V ≤ 15 * leftPress E V * V - 9 * c * (2 * E V - 3 * leftPress E V * V) := by
      have h1 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 9 * V)
      have hV_ne : V ≠ 0 := hV.ne'
      have h2 : 9 * V * (5 / 3 * leftPress E V - c * ((2 * E V - 3 * leftPress E V * V) / V)) =
          15 * leftPress E V * V - 9 * c * (2 * E V - 3 * leftPress E V * V) := by
        calc 9 * V * (5 / 3 * leftPress E V - c * ((2 * E V - 3 * leftPress E V * V) / V))
            = 15 * leftPress E V * V - 9 * c * (((2 * E V - 3 * leftPress E V * V) / V) * V) := by ring
          _ = 15 * leftPress E V * V - 9 * c * (2 * E V - 3 * leftPress E V * V) := by
                rw [div_mul_cancel₀ _ hV_ne]
      linarith
    have hstep1 : a ^ 3 * deriv (leftSlope E) a ≤
        (1 - 9 * c) * (2 * E V - 3 * leftPress E V * V) := by linarith
    have hEV : E V = a * (E V / a) := by field_simp [ha.ne']
    have h3PV : 3 * leftPress E V * V - E V = a ^ 2 * leftSlope E a := by
      change 3 * leftPress E V * V - E V = a ^ 2 * ((3 * leftPress E V * V - E V) / a ^ 2)
      field_simp [ha.ne']
    have h2E3PV : 2 * E V - 3 * leftPress E V * V = a * (E V / a) - a ^ 2 * leftSlope E a := by
      linarith
    have hbound : a * (E V / a) - a ^ 2 * leftSlope E a ≤ -(a * w) := by
      have h1 := hG_le a ha
      have h2 := hk_le a ha
      have h1' : a * (E V / a) ≤ a * (k * a - w) := mul_le_mul_of_nonneg_left h1 ha.le
      have h2' : a ^ 2 * k ≤ a ^ 2 * leftSlope E a :=
        mul_le_mul_of_nonneg_left h2 (sq_pos_of_pos ha).le
      linarith
    have hstep2 : a ^ 3 * deriv (leftSlope E) a ≤ -C * a := by
      have h3 : (1 - 9 * c) * (2 * E V - 3 * leftPress E V * V) ≤ (1 - 9 * c) * (-(a * w)) := by
        rw [h2E3PV]
        exact mul_le_mul_of_nonneg_left hbound (by linarith)
      have h4 : (1 - 9 * c) * (-(a * w)) = -C * a := by dsimp [C]; ring
      linarith
    rw [le_div_iff₀ (sq_pos_of_pos ha)]
    have hmul : a * (deriv (leftSlope E) a * a ^ 2) ≤ a * (-C) := by
      have hL : a * (deriv (leftSlope E) a * a ^ 2) = a ^ 3 * deriv (leftSlope E) a := by ring
      have hR : a * (-C) = -C * a := by ring
      linarith
    exact le_of_mul_le_mul_left hmul ha
  have hg_ge : ∀ a, a₀ < a → k + C / a ≤ leftSlope E a := by
    intro a ha_gt
    by_contra hlt
    push_neg at hlt
    set η := k + C / a - leftSlope E a
    have hη : 0 < η := sub_pos.mpr hlt
    set b := max (a + 1) (2 * C / η)
    have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hb_pos : 0 < b := (ha₀.trans ha_gt).trans hab
    have hCb : C / b ≤ η / 2 := by
      have h1 : 2 * C / η ≤ b := le_max_right _ _
      have h2 : 2 * C ≤ b * η := (div_le_iff₀ hη).mp h1
      rw [div_le_div_iff₀ hb_pos (by positivity)]
      linarith
    have hbound := antitoneOn_inv_sq_bound ha₀ hC ha_gt hab (antitoneOn_leftSlope hE) hg_deriv
    have hgb : k ≤ leftSlope E b := hk_le b hb_pos
    have hmul : C * (1 / a - 1 / b) = C / a - C / b := by ring
    linarith
  let H : ℝ → ℝ := fun x ↦ E (x ^ (-3 : ℝ)) / x - k * x
  let a₁ := a₀ + 1
  have ha₁_gt : a₀ < a₁ := by dsimp [a₁]; linarith
  have ha₁_pos : 0 < a₁ := ha₀.trans ha₁_gt
  have hdouble : ∀ n : ℕ, H a₁ + (n : ℝ) * (C / 2) ≤ H ((2 : ℝ) ^ n * a₁) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      set x := (2 : ℝ) ^ n * a₁
      have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hx_ge : a₁ ≤ x := by dsimp [x]; nlinarith
      have hx_pos : 0 < x := ha₁_pos.trans_le hx_ge
      have h2x_gt : a₀ < 2 * x := by linarith
      have hsec := concave_secant_ge_leftSlope hE hx_pos (by linarith : x < 2 * x)
      have hg2x := hg_ge (2 * x) h2x_gt
      have hmul : (k + C / (2 * x)) * (2 * x - x) ≤ leftSlope E (2 * x) * (2 * x - x) :=
        mul_le_mul_of_nonneg_right hg2x (by linarith)
      have halg : (k + C / (2 * x)) * (2 * x - x) = k * x + C / 2 := by
        field_simp [hx_pos.ne']
        ring
      have hHstep : H x + C / 2 ≤ H (2 * x) := by
        dsimp [H]
        linarith
      have hxsucc : (2 : ℝ) ^ (n + 1) * a₁ = 2 * x := by
        dsimp [x]; rw [pow_succ]; ring
      rw [hxsucc]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((-w - H a₁) / (C / 2))
  have hlarge : -w < H ((2 : ℝ) ^ n * a₁) := by
    have h1 : -w - H a₁ < (n : ℝ) * (C / 2) := (div_lt_iff₀ (half_pos hC)).mp hn
    linarith [hdouble n]
  have hpos_n : 0 < (2 : ℝ) ^ n * a₁ := mul_pos (pow_pos (by norm_num) n) ha₁_pos
  have hupper : H ((2 : ℝ) ^ n * a₁) ≤ -w := by
    dsimp [H]
    linarith [hG_le ((2 : ℝ) ^ n * a₁) hpos_n]
  linarith

end StiffnessLimit
