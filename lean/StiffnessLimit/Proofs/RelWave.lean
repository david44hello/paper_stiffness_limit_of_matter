/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.RelVariational
public import StiffnessLimit.Proofs.SpectralDilation

/-! # The square root of a strained operator -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Two integrals over `s` -/

private lemma hasDerivAt_arctan_sqrt (y : ℝ) (hy : 0 < y) (s : ℝ) (hs : 0 < s) :
    HasDerivAt (fun s : ℝ ↦ Real.arctan (√s / √y)) (√y / (2 * √s * (y + s))) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ √s / √y) ((1 / (2 * √s)) / √y) s := (Real.hasDerivAt_sqrt hs.ne').div_const _
  convert h1.arctan using 1
  have e1 : (√s / √y) ^ 2 = s / y := by rw [div_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hy.le]
  have e2 : √y ^ 2 = y := Real.sq_sqrt hy.le
  have h3 : √y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have h4 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have h5 : y + s ≠ 0 := by positivity
  rw [e1]
  field_simp
  rw [e2]

private lemma tendsto_arctan_sqrt (y : ℝ) (hy : 0 < y) :
    Tendsto (fun s : ℝ ↦ Real.arctan (√s / √y)) atTop (𝓝 (Real.pi / 2)) :=
  (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (Real.tendsto_sqrt_atTop.atTop_div_const (Real.sqrt_pos.2 hy))

private lemma integral_inv_sqrt (y : ℝ) (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ ↦ (√s)⁻¹ * (y / (y + s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (√s)⁻¹ * (y / (y + s)) = Real.pi * √y := by
  rcases hy.eq_or_lt with rfl | hy
  · simp
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ 2 * √y * Real.arctan (√s / √y)) ((√s)⁻¹ * (y / (y + s))) s := by
    intro s hs
    have hs : 0 < s := hs
    convert (hasDerivAt_arctan_sqrt y hy s hs).const_mul (2 * √y) using 1
    have h4 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h5 : y + s ≠ 0 := by positivity
    have e2 : √y * √y = y := Real.mul_self_sqrt hy.le
    field_simp
    rw [pow_two, e2]
  have hc : ContinuousWithinAt (fun s : ℝ ↦ 2 * √y * Real.arctan (√s / √y)) (Ici 0) 0 := by
    have : Continuous (fun s : ℝ ↦ 2 * √y * Real.arctan (√s / √y)) :=
      continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.div_const _))
    exact this.continuousWithinAt
  have hp : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ (√s)⁻¹ * (y / (y + s)) := by
    intro s hs
    have hs : 0 < s := hs
    positivity
  have hl := (tendsto_arctan_sqrt y hy).const_mul (2 * √y)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl]
  simp
  ring

private lemma integral_sqrt_div_sq (y : ℝ) (hy : 0 < y) :
    IntegrableOn (fun s : ℝ ↦ √s / (y + s) ^ 2) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), √s / (y + s) ^ 2 = Real.pi / (2 * √y) := by
  have hy3 : √y ≠ 0 := (Real.sqrt_pos.2 hy).ne'
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s : ℝ ↦ (√y)⁻¹ * Real.arctan (√s / √y) - √s / (y + s))
      (√s / (y + s) ^ 2) s := by
    intro s hs
    have hs : 0 < s := hs
    have h4 : √s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    have h5 : y + s ≠ 0 := by positivity
    have e2 : √s ^ 2 = s := Real.sq_sqrt hs.le
    have h6 : HasDerivAt (fun s : ℝ ↦ (√y)⁻¹ * Real.arctan (√s / √y) - √s / (y + s))
        ((√y)⁻¹ * (√y / (2 * √s * (y + s))) - (1 / (2 * √s) * (y + s) - √s * 1) / (y + s) ^ 2) s :=
      ((hasDerivAt_arctan_sqrt y hy s hs).const_mul (√y)⁻¹).sub
        ((Real.hasDerivAt_sqrt hs.ne').div ((hasDerivAt_id s).const_add y) h5)
    refine h6.congr_deriv ?_
    field_simp
    rw [e2]
    ring
  have hc : ContinuousWithinAt (fun s : ℝ ↦ (√y)⁻¹ * Real.arctan (√s / √y) - √s / (y + s)) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.sub ?_ (ContinuousAt.div Real.continuous_sqrt.continuousAt (by fun_prop) (by simpa using hy.ne'))
    exact (continuous_const.mul (Real.continuous_arctan.comp (Real.continuous_sqrt.div_const _))).continuousAt
  have hp : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ √s / (y + s) ^ 2 := fun s _ ↦ by positivity
  have hz : Tendsto (fun s : ℝ ↦ √s / (y + s)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun s : ℝ ↦ (√s)⁻¹) ?_ ?_ Real.tendsto_sqrt_atTop.inv_tendsto_atTop
    · filter_upwards [eventually_gt_atTop 0] with s hs
      positivity
    · filter_upwards [eventually_gt_atTop 0] with s hs
      have h4 : 0 < √s := Real.sqrt_pos.2 hs
      rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ h4, Real.mul_self_sqrt hs.le]
      linarith
  have hl := ((tendsto_arctan_sqrt y hy).const_mul (√y)⁻¹).sub hz
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hl]
  simp
  field_simp

private lemma rpow_neg_half (s : ℝ) (hs : 0 < s) : s ^ (-(1 / 2) : ℝ) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs.le, Real.sqrt_eq_rpow]

/-- `√y = (1/π) ∫₀^∞ s^(-1/2) y / (y + s) ds`. -/
theorem sqrt_eq_integral (y : ℝ) (hy : 0 ≤ y) :
    IntegrableOn (fun s : ℝ ↦ s ^ (-(1 / 2) : ℝ) * (y / (y + s))) (Ioi 0) ∧
      √y = Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), s ^ (-(1 / 2) : ℝ) * (y / (y + s)) := by
  obtain ⟨h1, h2⟩ := integral_inv_sqrt y hy
  have he : EqOn (fun s : ℝ ↦ (√s)⁻¹ * (y / (y + s))) (fun s : ℝ ↦ s ^ (-(1 / 2) : ℝ) * (y / (y + s))) (Ioi 0) :=
    fun s hs ↦ by simp only [rpow_neg_half s hs]
  refine ⟨h1.congr_fun he measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he, h2, inv_mul_cancel_left₀ Real.pi_ne_zero]

/-! ### Exchange of the integrals over `x` and `s` -/

private lemma ae_nonneg_of (μ : Measure ℝ) (h0 : μ (Iio 0) = 0) : ∀ᵐ x ∂μ, 0 ≤ x := by
  have h : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    simp
  rw [ae_iff, h, h0]

private lemma tonelli_sqrt (μ : Measure ℝ) [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) (b : ℝ)
    (h : Integrable (fun x ↦ √(x + b ^ 2)) μ ∨
      IntegrableOn (fun s : ℝ ↦ ∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂μ) (Ioi 0)) :
    Integrable (fun x ↦ √(x + b ^ 2)) μ ∧
      IntegrableOn (fun s : ℝ ↦ ∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂μ) (Ioi 0) ∧
      ∫ x, √(x + b ^ 2) ∂μ = Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), ∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂μ := by
  have hpos := ae_nonneg_of μ h0
  have hm : Measurable (fun p : ℝ × ℝ ↦ (√p.2)⁻¹ * ((p.1 + b ^ 2) / (p.1 + b ^ 2 + p.2))) := by fun_prop
  have hnn : ∀ x : ℝ, 0 ≤ x → ∀ s : ℝ, 0 < s → 0 ≤ (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) := by
    intro x hx s hs
    positivity
  have hf : Integrable (fun p : ℝ × ℝ ↦ (√p.2)⁻¹ * ((p.1 + b ^ 2) / (p.1 + b ^ 2 + p.2)))
      (μ.prod (volume.restrict (Ioi 0))) := by
    rcases h with h | h
    · refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · filter_upwards [hpos] with x hx
        exact (integral_inv_sqrt (x + b ^ 2) (by positivity)).1
      · refine (h.const_mul Real.pi).congr ?_
        filter_upwards [hpos] with x hx
        rw [← (integral_inv_sqrt (x + b ^ 2) (by positivity)).2]
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        exact (Real.norm_of_nonneg (hnn x hx s hs)).symm
    · refine (integrable_prod_iff' hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
        have hs : 0 < s := hs
        have h1 : Integrable (fun x : ℝ ↦ (x + b ^ 2) / (x + b ^ 2 + s)) μ := by
          refine Integrable.mono' (integrable_const (1 : ℝ))
            (by fun_prop : Measurable fun x : ℝ ↦ (x + b ^ 2) / (x + b ^ 2 + s)).aestronglyMeasurable ?_
          filter_upwards [hpos] with x hx
          rw [Real.norm_of_nonneg (by positivity)]
          exact div_le_one_of_le₀ (by linarith) (by positivity)
        exact h1.const_mul (√s)⁻¹
      · refine h.congr ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_))
        refine integral_congr_ae ?_
        filter_upwards [hpos] with x hx
        exact (Real.norm_of_nonneg (hnn x hx s hs)).symm
  have he : ∀ᵐ x ∂μ, ∫ s in Ioi (0 : ℝ), (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) = Real.pi * √(x + b ^ 2) := by
    filter_upwards [hpos] with x hx
    exact (integral_inv_sqrt (x + b ^ 2) (by positivity)).2
  refine ⟨?_, hf.integral_prod_right, ?_⟩
  · refine (hf.integral_prod_left.const_mul Real.pi⁻¹).congr ?_
    filter_upwards [he] with x hx
    simp only [hx, inv_mul_cancel_left₀ Real.pi_ne_zero]
  · have hs := integral_integral_swap (f := fun x s : ℝ ↦ (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s))) hf
    rw [← hs, integral_congr_ae he, integral_const_mul, inv_mul_cancel_left₀ Real.pi_ne_zero]

private lemma inner_grad (c : ℝ) (hc : 0 ≤ c) (x : ℝ) (hx : 0 ≤ x) :
    IntegrableOn (fun s : ℝ ↦ √s * (x / (x + (c + s)) ^ 2)) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), √s * (x / (x + (c + s)) ^ 2) ≤ Real.pi * √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  obtain ⟨h1, h2⟩ := integral_sqrt_div_sq (x + c) (by positivity)
  have he : (fun s : ℝ ↦ √s * (x / (x + (c + s)) ^ 2)) = fun s : ℝ ↦ x * (√s / (x + c + s) ^ 2) := by
    funext s
    rw [add_assoc]
    ring
  rw [he]
  refine ⟨h1.const_mul x, ?_⟩
  rw [integral_const_mul, h2]
  have hx1 : 0 < √x := Real.sqrt_pos.2 hx
  have hx2 : √x ≤ √(x + c) := Real.sqrt_le_sqrt (by linarith)
  have hx3 : √x * √x = x := Real.mul_self_sqrt hx.le
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  have : x ≤ √x * √(x + c) := by nlinarith
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left this Real.pi_pos.le, mul_pos Real.pi_pos hx]

private lemma tonelli_grad (μ : Measure ℝ) [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) (c : ℝ) (hc : 0 ≤ c)
    (hint : Integrable (fun x ↦ √x) μ) :
    IntegrableOn (fun s : ℝ ↦ ∫ x, √s * (x / (x + (c + s)) ^ 2) ∂μ) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), ∫ x, √s * (x / (x + (c + s)) ^ 2) ∂μ ≤ Real.pi * ∫ x, √x ∂μ := by
  have hpos := ae_nonneg_of μ h0
  have hm : Measurable (fun p : ℝ × ℝ ↦ √p.2 * (p.1 / (p.1 + (c + p.2)) ^ 2)) := by fun_prop
  have hf : Integrable (fun p : ℝ × ℝ ↦ √p.2 * (p.1 / (p.1 + (c + p.2)) ^ 2)) (μ.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hpos] with x hx
      exact (inner_grad c hc x hx).1
    · refine Integrable.mono' (hint.const_mul Real.pi) hm.aestronglyMeasurable.norm.integral_prod_right' ?_
      filter_upwards [hpos] with x hx
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine le_trans (le_of_eq ?_) (inner_grad c hc x hx).2
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      exact Real.norm_of_nonneg (by positivity)
  refine ⟨hf.integral_prod_right, ?_⟩
  have hs := integral_integral_swap (f := fun x s : ℝ ↦ √s * (x / (x + (c + s)) ^ 2)) hf
  rw [← hs, ← integral_const_mul]
  refine integral_mono_ae hf.integral_prod_left (hint.const_mul Real.pi) ?_
  filter_upwards [hpos] with x hx
  exact (inner_grad c hc x hx).2

/-! ### Spectral measures and the matrix of the gradient -/

private lemma spectral_finite (sys : Matter N) (D : Set E3) (i : Fin N) (ψ : Wave N sys.d) (μ : Measure ℝ)
    (hμ : IsSpectralMeasure sys D i ψ μ) : IsFiniteMeasure μ :=
  ⟨by rw [hμ.1]; exact ENNReal.ofReal_lt_top⟩

private lemma strainWave_one (ψ : Wave N d) : strainWave ((1 : ℝ) • (1 : E3 →L[ℝ] E3)) ψ = ψ := by
  funext s x
  have h1 : ((1 : ℝ) • (1 : E3 →L[ℝ] E3)).det = 1 := by
    rw [one_smul]
    simp [ContinuousLinearMap.det]
  simp only [strainWave, h1, inverse_smul_one 1 one_pos]
  simp

private lemma strainForm_smul_one (L : ℝ) (hL : 0 < L) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    strainForm (L • 1) T = (L ^ 2)⁻¹ * ∑ α, T α α := by
  simp [strainForm, inverse_smul_one L hL, Fin.sum_univ_three]
  ring

private lemma ip_self_re (g : Wave N d) : (ip g g).re = normSq g := by
  have h : ∀ s, ∫ x, conj (g s x) * g s x = ((∫ x, ‖g s x‖ ^ 2 : ℝ) : ℂ) := by
    intro s
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  simp only [ip, normSq, h, Complex.re_sum, Complex.ofReal_re]

private lemma ip_re_comm (g h : Wave N d) : (ip g h).re = (ip h g).re := by
  have : ip g h = conj (ip h g) := by
    simp only [ip, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [mul_comm]
  rw [this, Complex.conj_re]

private lemma normSq_nonneg' (g : Wave N d) : 0 ≤ normSq g :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ by positivity

/-- The mean `⟨ψ, u⟩` does not depend on the choice of the resolvent. -/
private lemma resolvent_ip_eq (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (hr : 0 < r) (ψ u u' : Wave N sys.d) (hψ : IsL2 ψ)
    (hu : IsResolvent sys D i r ψ u) (hu' : IsResolvent sys D i r ψ u') : (ip ψ u).re = (ip ψ u').re := by
  have key : ∀ v v' : Wave N sys.d, IsResolvent sys D i r ψ v → IsResolvent sys D i r ψ v' → (ip ψ v).re - (ip ψ v').re ≤ 0 := by
    rintro v v' ⟨g, hg, heq⟩ hv'
    have h := resolvent_strain sys D i r hr ψ v hψ g hg heq ((1 : ℝ) • 1) (det_smul_one_ne_zero 1 one_pos) v'
      (by rw [image_smul_one, one_smul ℝ D, strainWave_one]; exact hv')
    have h4 : strainForm ((1 : ℝ) • 1) (fun β γ ↦ (ip (g β) (g γ)).re) = ∑ α, normSq (g α) := by
      refine (strainForm_smul_one 1 one_pos _).trans ?_
      simp only [ip_self_re, one_pow, inv_one, one_mul]
    rw [strainWave_one, h4, sub_self, mul_zero] at h
    exact h
  linarith [key u u' hu hu', key u' u hu' hu]

private lemma integrable_inv_add (μ : Measure ℝ) [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) :
    Integrable (fun x ↦ (t * x + r)⁻¹) μ := by
  refine Integrable.mono' (integrable_const r⁻¹) (by fun_prop) ?_
  filter_upwards [ae_nonneg_of μ h0] with x hx
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hr (by nlinarith [mul_nonneg ht hx])

/-- `ħ² |∇ (p² + r)⁻¹ ψ|² = ∫ x / (x + r)² dμ(x)`. -/
theorem gradient_eq_integral (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (hr : 0 < r) (ψ u : Wave N sys.d) (hψ : IsL2 ψ)
    (g : Fin 3 → Wave N sys.d) (hg : IsGradient D i u g) (heq : ∀ φ, IsTest D φ →
      (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g α) + (r : ℂ) * ip φ u = ip φ ψ)
    (μ : Measure ℝ) (hμ : IsSpectralMeasure sys D i ψ μ) :
    sys.hbar ^ 2 * ∑ α, normSq (g α) = ∫ x, x / (x + r) ^ 2 ∂μ := by
  have hfin := spectral_finite sys D i ψ μ hμ
  have hpos := ae_nonneg_of μ hμ.2.1
  have hJ : ∫ x, (x + r)⁻¹ ∂μ = (ip ψ u).re := by
    obtain ⟨u', hu', h⟩ := hμ.2.2 r hr
    rw [h]
    exact resolvent_ip_eq sys D i r hr ψ u' u hψ hu' ⟨g, hg, heq⟩
  -- the dilation by `t^(-1/2)`
  have key : ∀ t : ℝ, 0 < t →
      (∫ x, (x + r)⁻¹ ∂μ) - ∫ x, (t * x + r)⁻¹ ∂μ ≤ (t - 1) * (sys.hbar ^ 2 * ∑ α, normSq (g α)) := by
    intro t ht
    have hL : 0 < (√t)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 ht)
    have hL2 : ((√t)⁻¹ ^ 2)⁻¹ = t := by rw [inv_pow, inv_inv, Real.sq_sqrt ht.le]
    obtain ⟨u', hu', h⟩ := (isSpectralMeasure_dilation sys D i (√t)⁻¹ hL ψ μ hμ).2.2 r hr
    have h2 := resolvent_strain sys D i r hr ψ u hψ g hg heq ((√t)⁻¹ • 1) (det_smul_one_ne_zero _ hL) u'
      (by rw [image_smul_one]; exact hu')
    have h3 : ∫ x, (x + r)⁻¹ ∂(μ.map (fun x ↦ x / (√t)⁻¹ ^ 2)) = ∫ x, (t * x + r)⁻¹ ∂μ := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      simp only [div_eq_mul_inv, hL2, mul_comm x t]
    have h4 : strainForm ((√t)⁻¹ • 1) (fun β γ ↦ (ip (g β) (g γ)).re) = t * ∑ α, normSq (g α) := by
      refine (strainForm_smul_one _ hL _).trans ?_
      simp only [ip_self_re, hL2]
    rw [← hJ, ← h, h3, h4] at h2
    linarith
  -- the derivative at `t = 1`
  have hder : HasDerivAt (fun t : ℝ ↦ ∫ x, (t * x + r)⁻¹ ∂μ) (∫ x, -x / (1 * x + r) ^ 2 ∂μ) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x : ℝ ↦ (t * x + r)⁻¹)
      (F' := fun t x : ℝ ↦ -x / (t * x + r) ^ 2) (s := Ioi (1 / 2)) (bound := fun _ ↦ r⁻¹)
      (Ioi_mem_nhds (by norm_num)) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
    · exact Eventually.of_forall fun t ↦ by fun_prop
    · exact integrable_inv_add μ hμ.2.1 1 r zero_le_one hr
    · exact (by fun_prop : Measurable fun x : ℝ ↦ -x / (1 * x + r) ^ 2).aestronglyMeasurable
    · filter_upwards [hpos] with x hx t ht
      have ht : 1 / 2 < t := ht
      have h1 : 0 < t * x + r := by positivity
      rw [norm_div, norm_neg, Real.norm_of_nonneg hx, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity),
        inv_mul_eq_div, le_div_iff₀ hr]
      nlinarith [mul_nonneg (mul_nonneg (sub_pos.2 ht).le hx) hr.le, sq_nonneg (t * x), sq_nonneg r]
    · filter_upwards [hpos] with x hx t ht
      have ht : 1 / 2 < t := ht
      have h1 : t * x + r ≠ 0 := by positivity
      have h2 : HasDerivAt (fun t : ℝ ↦ t * x + r) x t := by
        simpa using ((hasDerivAt_id t).mul_const x).add_const r
      exact h2.inv h1
  have hmin : IsLocalMin (fun t : ℝ ↦ (∫ x, (t * x + r)⁻¹ ∂μ) + t * (sys.hbar ^ 2 * ∑ α, normSq (g α))) 1 := by
    filter_upwards [Ioi_mem_nhds (one_pos : (0 : ℝ) < 1)] with t ht
    have h := key t ht
    simp only [one_mul]
    linarith
  have hz := hmin.hasDerivAt_eq_zero (hder.add ((hasDerivAt_id (1 : ℝ)).mul_const _))
  have hn : ∫ x, -x / (1 * x + r) ^ 2 ∂μ = -∫ x, x / (x + r) ^ 2 ∂μ := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [one_mul, neg_div]
  rw [hn] at hz
  linarith

/-- `s^(-1/2) ∫ y / (y + s) dμ` with `y = x + b²`, in terms of the mass and of the mean of the resolvent. -/
private lemma mass_identity (μ : Measure ℝ) [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) (b s : ℝ) (hs : 0 < s) :
    ∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂μ =
      (√s)⁻¹ * μ.real univ - √s * ∫ x, (x + (b ^ 2 + s))⁻¹ ∂μ := by
  have hi : Integrable (fun x ↦ (x + (b ^ 2 + s))⁻¹) μ := by
    simpa using integrable_inv_add μ h0 1 (b ^ 2 + s) zero_le_one (by positivity)
  have h1 : 0 < √s := Real.sqrt_pos.2 hs
  have h2 : √s ^ 2 = s := Real.sq_sqrt hs.le
  have he : (fun x ↦ (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s))) =ᵐ[μ] fun x ↦ (√s)⁻¹ - √s * (x + (b ^ 2 + s))⁻¹ := by
    filter_upwards [ae_nonneg_of μ h0] with x hx
    have h3 : x + (b ^ 2 + s) ≠ 0 := by positivity
    rw [add_assoc x]
    field_simp
    rw [h2]
    ring
  rw [integral_congr_ae he, integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
    smul_eq_mul, mul_comm (μ.real univ)]

/-- The bound on the square root of the strained operator, for one wave function: with `X² = p² + b²`, `b ≥ 0`, the mean of `X_F - X` is at most
`∑ ((F⁻¹)_{βα} (F⁻¹)_{γα} - δ_{αβ} δ_{αγ}) T_{βγ}` with one matrix `T` for all strains, whose entries are at most the mean of `|p|`. -/
theorem sqrt_strain (sys : Matter N) (D : Set E3) (i : Fin N) (ψ : Wave N sys.d) (hψ : IsL2 ψ) (μ : Measure ℝ)
    (hμ : IsSpectralMeasure sys D i ψ μ) (hint : Integrable (fun x ↦ √x) μ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, T.IsSymm ∧ (∀ β γ, |T β γ| ≤ ∫ x, √x ∂μ) ∧
      ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → ∀ ν, IsSpectralMeasure sys (F '' D) i (strainWave F ψ) ν →
        Integrable (fun x ↦ √x) ν ∧ ∫ x, √(x + b ^ 2) ∂ν ≤ (∫ x, √(x + b ^ 2) ∂μ) + strainForm F T - T.trace := by
  have hfin := spectral_finite sys D i ψ μ hμ
  have hpos := ae_nonneg_of μ hμ.2.1
  -- the resolvents and their gradients
  have hex : ∀ r : ℝ, ∃ (u : Wave N sys.d) (g : Fin 3 → Wave N sys.d), 0 < r → IsGradient D i u g ∧ (∀ φ, IsTest D φ →
      (sys.hbar : ℂ) ^ 2 * ∑ α, ip (partialD i α φ) (g α) + (r : ℂ) * ip φ u = ip φ ψ) ∧
      ∫ x, (x + r)⁻¹ ∂μ = (ip ψ u).re := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨u, ⟨g, hg, heq⟩, hJ⟩ := hμ.2.2 r hr
      exact ⟨u, g, fun _ ↦ ⟨hg, heq, hJ⟩⟩
    · exact ⟨fun _ _ ↦ 0, fun _ _ _ ↦ 0, fun h ↦ absurd h hr⟩
  choose u g hug using hex
  have hr : ∀ s : ℝ, 0 < s → 0 < b ^ 2 + s := fun s hs ↦ by positivity
  -- the entries of the matrix at each `s`
  let E : Fin 3 → Fin 3 → ℝ → ℝ := fun β γ s ↦ √s * (sys.hbar ^ 2 * (ip (g (b ^ 2 + s) β) (g (b ^ 2 + s) γ)).re)
  have hEm : ∀ β γ, AEStronglyMeasurable (E β γ) (volume.restrict (Ioi 0)) := by
    intro β γ
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine Real.continuous_sqrt.continuousOn.mul (continuousOn_const.mul ?_)
    exact (resolvent_continuous sys D i ψ hψ u g (fun r hr ↦ (hug r hr).1) (fun r hr ↦ (hug r hr).2.1) β γ).comp
      (f := fun s : ℝ ↦ b ^ 2 + s) (by fun_prop) (fun s hs ↦ hr s hs)
  obtain ⟨hG1, hG2⟩ := tonelli_grad μ hμ.2.1 (b ^ 2) (by positivity) hint
  have hEb : ∀ β γ, ∀ s ∈ Ioi (0 : ℝ), ‖E β γ s‖ ≤ ∫ x, √s * (x / (x + (b ^ 2 + s)) ^ 2) ∂μ := by
    intro β γ s hs
    obtain ⟨h1, h2, -⟩ := hug (b ^ 2 + s) (hr s hs)
    rw [integral_const_mul, ← gradient_eq_integral sys D i _ (hr s hs) ψ _ hψ _ h1 h2 μ hμ, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg s), abs_of_nonneg (sq_nonneg sys.hbar)]
    gcongr
    refine (abs_ip_re_le _ _ (h1.2.1 β) (h1.2.1 γ)).trans ?_
    have h3 := Finset.single_le_sum (f := fun α ↦ normSq (g (b ^ 2 + s) α)) (fun α _ ↦ normSq_nonneg' _) (Finset.mem_univ β)
    have h4 := Finset.single_le_sum (f := fun α ↦ normSq (g (b ^ 2 + s) α)) (fun α _ ↦ normSq_nonneg' _) (Finset.mem_univ γ)
    linarith
  have hEb' : ∀ β γ, ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ‖E β γ s‖ ≤ ∫ x, √s * (x / (x + (b ^ 2 + s)) ^ 2) ∂μ :=
    fun β γ ↦ (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (hEb β γ))
  have hEi : ∀ β γ, Integrable (E β γ) (volume.restrict (Ioi 0)) := fun β γ ↦ Integrable.mono' hG1 (hEm β γ) (hEb' β γ)
  let T : Matrix (Fin 3) (Fin 3) ℝ := fun β γ ↦ Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), E β γ s
  refine ⟨T, ?_, ?_, ?_⟩
  · ext β γ
    have h1 : E γ β = E β γ := by
      funext s
      simp only [E]
      rw [ip_re_comm]
    change Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), E γ β s = Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), E β γ s
    rw [h1]
  · intro β γ
    have h1 : ‖∫ s in Ioi (0 : ℝ), E β γ s‖ ≤ Real.pi * ∫ x, √x ∂μ := (norm_integral_le_of_norm_le hG1 (hEb' β γ)).trans hG2
    simp only [T]
    rw [abs_mul, abs_of_pos (inv_pos.2 Real.pi_pos), inv_mul_le_iff₀ Real.pi_pos]
    exact h1
  · intro F hF ν hν
    have hfin' := spectral_finite sys (F '' D) i _ ν hν
    have hpos' := ae_nonneg_of ν hν.2.1
    have hmass : ν.real univ = μ.real univ := by
      rw [measureReal_def, measureReal_def, hν.1, hμ.1, normSq_strain F hF]
    -- the change of the integrand
    let S : ℝ → ℝ := fun s ↦ (∑ α, ∑ β, ∑ γ, F.inverse (EuclideanSpace.single α (1 : ℝ)) β *
      F.inverse (EuclideanSpace.single α (1 : ℝ)) γ * E β γ s) - ∑ α, E α α s
    have hSi : Integrable S (volume.restrict (Ioi 0)) :=
      (integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun γ _ ↦
        (hEi β γ).const_mul _).sub (integrable_finsetSum _ fun α _ ↦ hEi α α)
    have hS : Real.pi⁻¹ * ∫ s in Ioi (0 : ℝ), S s = strainForm F T - T.trace := by
      simp only [S]
      rw [integral_sub (integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun γ _ ↦
        (hEi β γ).const_mul _) (integrable_finsetSum _ fun α _ ↦ hEi α α),
        integral_finsetSum _ (fun α _ ↦ integrable_finsetSum _ fun β _ ↦ integrable_finsetSum _ fun γ _ ↦
        (hEi β γ).const_mul _), integral_finsetSum _ (fun α _ ↦ hEi α α), mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1
      simp only [strainForm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [integral_finsetSum _ (fun β _ ↦ integrable_finsetSum _ fun γ _ ↦ (hEi β γ).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [integral_finsetSum _ (fun γ _ ↦ (hEi β γ).const_mul _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [integral_const_mul]
      simp only [T]
      ring
    have hSs : ∀ s, S s = √s * (sys.hbar ^ 2 * (strainForm F (fun β γ ↦ (ip (g (b ^ 2 + s) β) (g (b ^ 2 + s) γ)).re) -
        ∑ α, normSq (g (b ^ 2 + s) α))) := by
      intro s
      simp only [S, E, strainForm, ip_self_re, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
      ring
    have hmain : ∀ s ∈ Ioi (0 : ℝ), ∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂ν ≤
        (∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂μ) + S s := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := hug (b ^ 2 + s) (hr s hs)
      obtain ⟨u', hu', h4⟩ := hν.2.2 (b ^ 2 + s) (hr s hs)
      have h5 := resolvent_strain sys D i _ (hr s hs) ψ _ hψ _ h1 h2 F hF u' hu'
      rw [mass_identity ν hν.2.1 b s hs, mass_identity μ hμ.2.1 b s hs, hmass, h3, h4, hSs]
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg s)
      linarith
    have hint' : Integrable (fun x ↦ √(x + b ^ 2)) μ := by
      refine Integrable.mono' (hint.add (integrable_const b)) (by fun_prop) ?_
      filter_upwards [hpos] with x hx
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg x) hb, ?_⟩
      simp only [Pi.add_apply]
      nlinarith [Real.sq_sqrt hx, mul_nonneg (Real.sqrt_nonneg x) hb]
    obtain ⟨-, hM1, hM2⟩ := tonelli_sqrt μ hμ.2.1 b (Or.inl hint')
    have hν1 : IntegrableOn (fun s : ℝ ↦ ∫ x, (√s)⁻¹ * ((x + b ^ 2) / (x + b ^ 2 + s)) ∂ν) (Ioi 0) := by
      have hm : Measurable (fun p : ℝ × ℝ ↦ (√p.1)⁻¹ * ((p.2 + b ^ 2) / (p.2 + b ^ 2 + p.1))) := by fun_prop
      refine Integrable.mono' (hM1.add hSi) hm.aestronglyMeasurable.integral_prod_right' ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs ↦ ?_)
      have hs' : 0 < s := hs
      rw [Real.norm_of_nonneg]
      · exact hmain s hs
      · refine integral_nonneg_of_ae ?_
        filter_upwards [hpos'] with x hx
        simp only [Pi.zero_apply]
        positivity
    obtain ⟨hN0, -, hN2⟩ := tonelli_sqrt ν hν.2.1 b (Or.inr hν1)
    refine ⟨?_, ?_⟩
    · refine Integrable.mono' hN0 (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg b])
    · rw [hN2, hM2, add_sub_assoc, ← hS, ← mul_add, ← integral_add hM1 hSi]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 Real.pi_pos.le)
      exact setIntegral_mono_on hν1 (hM1.add hSi) measurableSet_Ioi hmain

end StiffnessLimit
