/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.SpectralDilation

/-! # The relativistic kinetic energy under dilations -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private def dtRel (sys : Matter N) (i : Fin N) (a p : ℝ) : ℝ :=
  a * p ^ 2 * sys.c ^ 2 / √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)

private lemma t_rel_nonneg (sys : Matter N) (i : Fin N) (p : ℝ) :
    0 ≤ sys.t .relativistic i p := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  show 0 ≤ √(p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) - sys.m i * sys.c ^ 2
  rw [sub_nonneg]
  calc sys.m i * sys.c ^ 2 = √((sys.m i * sys.c ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ √(p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) := Real.sqrt_le_sqrt (by
        have hsq : (sys.m i * sys.c ^ 2) ^ 2 = sys.m i ^ 2 * sys.c ^ 4 := by ring
        linarith [hsq, show (0 : ℝ) ≤ p ^ 2 * sys.c ^ 2 by positivity])

private lemma t_rel_le (sys : Matter N) (i : Fin N) (p : ℝ) :
    sys.t .relativistic i p ≤ sys.c * |p| := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  show √(p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) - sys.m i * sys.c ^ 2 ≤ sys.c * |p|
  rw [sub_le_iff_le_add]
  calc √(p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)
      ≤ √((sys.c * |p| + sys.m i * sys.c ^ 2) ^ 2) := Real.sqrt_le_sqrt (by
        have hsq : (sys.c * |p| + sys.m i * sys.c ^ 2) ^ 2 =
            p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 + 2 * sys.m i * sys.c ^ 3 * |p| := by
          rw [add_sq, mul_pow, sq_abs]
          ring
        linarith [hsq, show (0 : ℝ) ≤ 2 * sys.m i * sys.c ^ 3 * |p| by positivity])
    _ = sys.c * |p| + sys.m i * sys.c ^ 2 := Real.sqrt_sq (by positivity)

private lemma t_rel_continuous (sys : Matter N) (i : Fin N) :
    Continuous (sys.t .relativistic i) := by
  unfold Matter.t
  exact (Real.continuous_sqrt.comp
    (((continuous_pow 2).mul continuous_const).add continuous_const)).sub continuous_const

private lemma integrable_t_rel_mul (sys : Matter N) (i : Fin N) (ν : Measure ℝ)
    (hint_sqrt : Integrable (fun x ↦ √x) ν) (a : ℝ) :
    Integrable (fun x ↦ sys.t .relativistic i (a * √x)) ν := by
  have hmeas : AEStronglyMeasurable (fun x ↦ sys.t .relativistic i (a * √x)) ν :=
    ((t_rel_continuous sys i).measurable.comp
      (measurable_const.mul Real.continuous_sqrt.measurable)).aestronglyMeasurable
  refine Integrable.mono' (hint_sqrt.const_mul (sys.c * |a|)) hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (t_rel_nonneg sys i (a * √x))]
  calc sys.t .relativistic i (a * √x) ≤ sys.c * |a * √x| := t_rel_le sys i (a * √x)
    _ = sys.c * |a| * √x := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), ← mul_assoc]

private lemma hasDerivAt_t_rel_mul (sys : Matter N) (i : Fin N) (p a : ℝ) :
    HasDerivAt (fun x : ℝ ↦ sys.t .relativistic i (x * p)) (dtRel sys i a p) a := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  have hrad_pos : 0 < (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ (x * p) ^ 2) (2 * a * p ^ 2) a := by
    have h0 : HasDerivAt (fun x : ℝ ↦ x * p) p a := by
      simpa using (hasDerivAt_id a).mul_const p
    convert h0.mul h0 using 1
    · ext x
      simp only [Pi.mul_apply]
      ring
    · ring
  have h1 : HasDerivAt (fun x : ℝ ↦ (x * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)
      (2 * a * p ^ 2 * sys.c ^ 2) a :=
    (hsq.mul_const (sys.c ^ 2)).add_const (sys.m i ^ 2 * sys.c ^ 4)
  have h2 := (h1.sqrt hrad_pos.ne').sub_const (sys.m i * sys.c ^ 2)
  convert h2 using 1
  · ext x
    rfl
  · unfold dtRel
    have hs_ne : √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) ≠ 0 :=
      (Real.sqrt_pos.mpr hrad_pos).ne'
    field_simp

private lemma hasDerivAt_t_rel_div (sys : Matter N) (i : Fin N) (p a : ℝ) (ha : 0 < a) :
    HasDerivAt (fun x : ℝ ↦ sys.t .relativistic i (x * p) / x)
      (sys.m i * p ^ 2 * sys.c ^ 4 /
        (√((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) *
          (√((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) + sys.m i * sys.c ^ 2))) a := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  have hrad_pos : 0 < (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
  set s := √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_sq : s ^ 2 = (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := Real.sq_sqrt hrad_pos.le
  have hdiv := (hasDerivAt_t_rel_mul sys i p a).div (hasDerivAt_id a) ha.ne'
  convert hdiv using 1
  · ext x
    simp only [Pi.div_apply, id_eq]
  · symm
    change (a * p ^ 2 * sys.c ^ 2 / s * a - (s - sys.m i * sys.c ^ 2) * 1) / a ^ 2 =
      sys.m i * p ^ 2 * sys.c ^ 4 / (s * (s + sys.m i * sys.c ^ 2))
    have hdiff_eq : s - sys.m i * sys.c ^ 2 = (a * p) ^ 2 * sys.c ^ 2 / (s + sys.m i * sys.c ^ 2) := by
      rw [eq_div_iff (by positivity)]
      linear_combination hs_sq
    have hnum_eq : a * p ^ 2 * sys.c ^ 2 / s * a - (s - sys.m i * sys.c ^ 2) * 1 =
        sys.m i * sys.c ^ 2 * (s - sys.m i * sys.c ^ 2) / s := by
      rw [mul_one, eq_div_iff hs_pos.ne', sub_mul]
      have hmul_s : a * p ^ 2 * sys.c ^ 2 / s * a * s = a ^ 2 * p ^ 2 * sys.c ^ 2 := by
        have hs_ne : s ≠ 0 := hs_pos.ne'
        field_simp
      rw [hmul_s]
      linear_combination -hs_sq
    calc (a * p ^ 2 * sys.c ^ 2 / s * a - (s - sys.m i * sys.c ^ 2) * 1) / a ^ 2
        = (sys.m i * sys.c ^ 2 * (s - sys.m i * sys.c ^ 2) / s) / a ^ 2 := by rw [hnum_eq]
      _ = (sys.m i * sys.c ^ 2 * ((a * p) ^ 2 * sys.c ^ 2 / (s + sys.m i * sys.c ^ 2)) / s) / a ^ 2 := by
          rw [hdiff_eq]
      _ = sys.m i * p ^ 2 * sys.c ^ 4 / (s * (s + sys.m i * sys.c ^ 2)) := by
          have h1 : a ≠ 0 := ha.ne'
          have h2 : s ≠ 0 := hs_pos.ne'
          have h3 : s + sys.m i * sys.c ^ 2 ≠ 0 := by positivity
          field_simp

private lemma abs_dtRel_le (sys : Matter N) (i : Fin N) (a p : ℝ) (hp : 0 ≤ p) :
    |dtRel sys i a p| ≤ sys.c * p := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  have hrad_pos : 0 < (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
  set s := √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have hs_ge : |a| * p * sys.c ≤ s := by
    calc |a| * p * sys.c = √((|a| * p * sys.c) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ s := Real.sqrt_le_sqrt (by
          have h1 : (|a| * p * sys.c) ^ 2 = (a * p) ^ 2 * sys.c ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs]
            ring
          linarith [h1, show (0 : ℝ) ≤ sys.m i ^ 2 * sys.c ^ 4 by positivity])
  change |a * p ^ 2 * sys.c ^ 2 / s| ≤ sys.c * p
  rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p), abs_of_nonneg (sq_nonneg sys.c)]
  calc |a| * p ^ 2 * sys.c ^ 2 = (sys.c * p) * (|a| * p * sys.c) := by ring
    _ ≤ (sys.c * p) * s := mul_le_mul_of_nonneg_left hs_ge (by positivity)

private lemma dtRel_one_le_two_mul (sys : Matter N) (i : Fin N) (p : ℝ) :
    dtRel sys i 1 p ≤ 2 * sys.t .relativistic i p := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  have hrad : 0 < p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
  set s := √(p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad
  have hs_sq : s ^ 2 = p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := Real.sq_sqrt hrad.le
  unfold dtRel Matter.t
  simp only [one_mul]
  change p ^ 2 * sys.c ^ 2 / s ≤ 2 * (s - sys.m i * sys.c ^ 2)
  rw [div_le_iff₀ hs_pos]
  have hident : 2 * (s - sys.m i * sys.c ^ 2) * s - p ^ 2 * sys.c ^ 2 =
      (s - sys.m i * sys.c ^ 2) ^ 2 + (s ^ 2 - (p ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4)) := by
    ring
  linarith [hident, hs_sq, sq_nonneg (s - sys.m i * sys.c ^ 2)]

private lemma integrable_dtRel (sys : Matter N) (i : Fin N) (ν : Measure ℝ)
    (hint_sqrt : Integrable (fun x ↦ √x) ν) (a : ℝ) :
    Integrable (fun x ↦ dtRel sys i a (√x)) ν := by
  have hcont : Continuous (fun p : ℝ ↦ dtRel sys i a p) := by
    unfold dtRel
    have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
    have hc : 0 < sys.c := sys.c_pos
    exact ((continuous_const.mul (continuous_pow 2)).mul continuous_const).div
      (Real.continuous_sqrt.comp
        ((((continuous_const.mul continuous_id).pow 2).mul continuous_const).add continuous_const))
      fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  refine Integrable.mono' (hint_sqrt.const_mul sys.c)
    (hcont.measurable.comp Real.continuous_sqrt.measurable).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_dtRel_le sys i a (√x) (Real.sqrt_nonneg x)

private lemma abs_integral_dtRel_le (sys : Matter N) (i : Fin N) (ν : Measure ℝ)
    (hint_sqrt : Integrable (fun x ↦ √x) ν) (a : ℝ) :
    |∫ y, dtRel sys i a (√y) ∂ν| ≤ sys.c * ∫ y, √y ∂ν := by
  calc |∫ y, dtRel sys i a (√y) ∂ν|
      = ‖∫ y, dtRel sys i a (√y) ∂ν‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y, ‖dtRel sys i a (√y)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ y, sys.c * √y ∂ν :=
        integral_mono (integrable_dtRel sys i ν hint_sqrt a).norm (hint_sqrt.const_mul sys.c)
          fun y ↦ by rw [Real.norm_eq_abs]; exact abs_dtRel_le sys i a (√y) (Real.sqrt_nonneg y)
    _ = sys.c * ∫ y, √y ∂ν := integral_const_mul _ _

private lemma norm_slope_le_of_hasDerivAt {f f' : ℝ → ℝ} {C : ℝ}
    (hdiff : ∀ a, HasDerivAt f (f' a) a) (hbound : ∀ a, |f' a| ≤ C)
    {a₀ t : ℝ} (ht : t ≠ 0) :
    ‖t⁻¹ * (f (a₀ + t) - f a₀)‖ ≤ C := by
  rw [Real.norm_eq_abs]
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun a ↦ (hdiff a).continuousAt
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a₀ + t < a₀)
      hcont.continuousOn (fun x _ ↦ hdiff x)
    have heq : t⁻¹ * (f (a₀ + t) - f a₀) = f' c := by
      rw [hc, show a₀ - (a₀ + t) = -t by ring, div_neg, ← neg_div, neg_sub, div_eq_inv_mul]
    rw [heq]
    exact hbound c
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : a₀ < a₀ + t)
      hcont.continuousOn (fun x _ ↦ hdiff x)
    have heq : t⁻¹ * (f (a₀ + t) - f a₀) = f' c := by
      rw [hc, add_sub_cancel_left, div_eq_inv_mul]
    rw [heq]
    exact hbound c

private lemma hasDerivAt_integral_t_rel (sys : Matter N) (i : Fin N) (ν : Measure ℝ)
    (hint_sqrt : Integrable (fun x ↦ √x) ν) (a₀ : ℝ) :
    HasDerivAt (fun a ↦ ∫ x, sys.t .relativistic i (a * √x) ∂ν)
      (∫ x, dtRel sys i a₀ (√x) ∂ν) a₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq : (fun t : ℝ ↦ t⁻¹ • (∫ x, sys.t .relativistic i ((a₀ + t) * √x) ∂ν -
      ∫ x, sys.t .relativistic i (a₀ * √x) ∂ν)) =
      fun t : ℝ ↦ ∫ x, t⁻¹ * (sys.t .relativistic i ((a₀ + t) * √x) -
        sys.t .relativistic i (a₀ * √x)) ∂ν := by
    ext t
    rw [smul_eq_mul, ← integral_sub (integrable_t_rel_mul sys i ν hint_sqrt (a₀ + t))
      (integrable_t_rel_mul sys i ν hint_sqrt a₀), ← integral_const_mul]
  rw [hslope_eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ sys.c * √x)
  · exact Eventually.of_forall fun t ↦
      (((integrable_t_rel_mul sys i ν hint_sqrt (a₀ + t)).aestronglyMeasurable.sub
        (integrable_t_rel_mul sys i ν hint_sqrt a₀).aestronglyMeasurable).const_mul t⁻¹)
  · exact eventually_nhdsWithin_of_forall fun t ht ↦ Eventually.of_forall fun x ↦
      norm_slope_le_of_hasDerivAt
        (fun a ↦ hasDerivAt_t_rel_mul sys i (√x) a)
        (fun a ↦ abs_dtRel_le sys i a (√x) (Real.sqrt_nonneg x))
        ht
  · exact hint_sqrt.const_mul sys.c
  · exact Eventually.of_forall fun x ↦ by
      have h := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_t_rel_mul sys i (√x) a₀)
      simpa only [smul_eq_mul] using h

private lemma tendsto_tsum_of_dominated {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → ℕ → ℝ} {f : ℕ → ℝ} {bound : ℕ → ℝ}
    (hbound : Summable bound)
    (hlim : ∀ k, Tendsto (fun t ↦ F t k) l (𝓝 (f k)))
    (hF : ∀ᶠ t in l, ∀ k, ‖F t k‖ ≤ bound k) :
    Tendsto (fun t ↦ ∑' k, F t k) l (𝓝 (∑' k, f k)) := by
  have hf_le : ∀ k, ‖f k‖ ≤ bound k := fun k ↦
    le_of_tendsto (hlim k).norm (hF.mono fun t ht ↦ ht k)
  have hf_norm_sum : Summable (fun k ↦ ‖f k‖) :=
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) hf_le hbound
  have hf_sum : Summable f := hf_norm_sum.of_norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hB : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, bound k) atTop (𝓝 (∑' k, bound k)) :=
    hbound.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB (ε / 3) (by positivity)
  have htail_bound : ∑' k, bound (k + N) < ε / 3 := by
    have hsplit := hbound.sum_add_tsum_nat_add N
    have hdist := hN N le_rfl
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).1, hsplit]
  have hbn : Summable (fun k ↦ bound (k + N)) :=
    hbound.comp_injective fun _ _ h ↦ Nat.add_right_cancel h
  have hf_tail : ‖∑' k, f (k + N)‖ < ε / 3 := by
    have hfn : Summable (fun k ↦ ‖f (k + N)‖) :=
      hf_norm_sum.comp_injective fun _ _ h ↦ Nat.add_right_cancel h
    calc ‖∑' k, f (k + N)‖ ≤ ∑' k, ‖f (k + N)‖ := norm_tsum_le_tsum_norm hfn
      _ ≤ ∑' k, bound (k + N) := hasSum_le (fun k ↦ hf_le (k + N)) hfn.hasSum hbn.hasSum
      _ < ε / 3 := htail_bound
  have hfin : Tendsto (fun t ↦ ∑ k ∈ Finset.range N, F t k) l (𝓝 (∑ k ∈ Finset.range N, f k)) :=
    tendsto_finset_sum (Finset.range N) fun k _ ↦ hlim k
  have hfin_ev : ∀ᶠ t in l,
      dist (∑ k ∈ Finset.range N, F t k) (∑ k ∈ Finset.range N, f k) < ε / 3 :=
    (Metric.tendsto_nhds.mp hfin) (ε / 3) (by positivity)
  filter_upwards [hF, hfin_ev] with t ht hft
  have hFt_norm_sum : Summable (fun k ↦ ‖F t k‖) :=
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) ht hbound
  have hFt_sum : Summable (F t) := hFt_norm_sum.of_norm
  have hFt_tail : ‖∑' k, F t (k + N)‖ < ε / 3 := by
    have hFtn : Summable (fun k ↦ ‖F t (k + N)‖) :=
      hFt_norm_sum.comp_injective fun _ _ h ↦ Nat.add_right_cancel h
    calc ‖∑' k, F t (k + N)‖ ≤ ∑' k, ‖F t (k + N)‖ := norm_tsum_le_tsum_norm hFtn
      _ ≤ ∑' k, bound (k + N) := hasSum_le (fun k ↦ ht (k + N)) hFtn.hasSum hbn.hasSum
      _ < ε / 3 := htail_bound
  rw [dist_eq_norm] at hft ⊢
  rw [← hFt_sum.sum_add_tsum_nat_add N, ← hf_sum.sum_add_tsum_nat_add N]
  have hsplit_eq : ((∑ k ∈ Finset.range N, F t k) + ∑' k, F t (k + N)) -
      ((∑ k ∈ Finset.range N, f k) + ∑' k, f (k + N)) =
      (∑ k ∈ Finset.range N, F t k - ∑ k ∈ Finset.range N, f k) +
      ((∑' k, F t (k + N)) - ∑' k, f (k + N)) := by ring
  rw [hsplit_eq]
  have h1 := norm_add_le (∑ k ∈ Finset.range N, F t k - ∑ k ∈ Finset.range N, f k)
    ((∑' k, F t (k + N)) - ∑' k, f (k + N))
  have h2 := norm_sub_le (∑' k, F t (k + N)) (∑' k, f (k + N))
  linarith

private lemma hasDerivAt_tsum_of_dominated {f f' : ℕ → ℝ → ℝ} {bound : ℕ → ℝ}
    (hdiff : ∀ k a, HasDerivAt (f k) (f' k a) a)
    (hbound : ∀ k a, |f' k a| ≤ bound k)
    (hsum_bound : Summable bound)
    (hsum_f : ∀ a, Summable (fun k ↦ f k a))
    (a₀ : ℝ) :
    HasDerivAt (fun a ↦ ∑' k, f k a) (∑' k, f' k a₀) a₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_eq : (fun t : ℝ ↦ t⁻¹ • ((∑' k, f k (a₀ + t)) - ∑' k, f k a₀)) =
      fun t : ℝ ↦ ∑' k, t⁻¹ * (f k (a₀ + t) - f k a₀) := by
    ext t
    rw [smul_eq_mul]
    exact (((hsum_f (a₀ + t)).hasSum.sub (hsum_f a₀).hasSum).mul_left t⁻¹).tsum_eq.symm
  rw [hslope_eq]
  apply tendsto_tsum_of_dominated hsum_bound
  · intro k
    have h := hasDerivAt_iff_tendsto_slope_zero.mp (hdiff k a₀)
    simpa only [smul_eq_mul] using h
  · exact eventually_nhdsWithin_of_forall fun t ht k ↦
      norm_slope_le_of_hasDerivAt (hdiff k) (hbound k) ht

/-- Step (3) of the proof of Theorem 2.1 in case (R): `a ↦ t(ap)/a` is concave and nondecreasing. -/
theorem t_rel_concave (sys : Matter N) (i : Fin N) (p : ℝ) (hp : 0 ≤ p) :
    ConcaveOn ℝ (Ioi 0) (fun a : ℝ ↦ sys.t .relativistic i (a * p) / a) ∧
      MonotoneOn (fun a : ℝ ↦ sys.t .relativistic i (a * p) / a) (Ioi 0) := by
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hc : 0 < sys.c := sys.c_pos
  let g : ℝ → ℝ := fun a ↦ sys.t .relativistic i (a * p) / a
  have hdiff : DifferentiableOn ℝ g (Ioi 0) :=
    fun a ha ↦ (hasDerivAt_t_rel_div sys i p a ha).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn g (Ioi 0) := hdiff.continuousOn
  have hdiff_int : DifferentiableOn ℝ g (interior (Ioi 0)) := by
    rwa [isOpen_Ioi.interior_eq]
  have hanti : AntitoneOn (deriv g) (interior (Ioi 0)) := by
    rw [isOpen_Ioi.interior_eq]
    intro a ha b hb hab
    rw [(hasDerivAt_t_rel_div sys i p a ha).deriv, (hasDerivAt_t_rel_div sys i p b hb).deriv]
    have ha_pos : 0 < a := ha
    have hb_pos : 0 < b := hb
    have hab_sq : a ^ 2 ≤ b ^ 2 := by nlinarith
    have hrad_a : 0 < (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
    have hrad_b : 0 < (b * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
    have hrad_le : (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 ≤
        (b * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by
      have hdiff_eq : ((b * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) -
          ((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) =
          (b ^ 2 - a ^ 2) * (p ^ 2 * sys.c ^ 2) := by ring
      have hnn : 0 ≤ (b ^ 2 - a ^ 2) * (p ^ 2 * sys.c ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have hsa_pos : 0 < √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) :=
      Real.sqrt_pos.mpr hrad_a
    have hsb_pos : 0 < √((b * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) :=
      Real.sqrt_pos.mpr hrad_b
    have hsa_le_sb : √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) ≤
        √((b * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) :=
      Real.sqrt_le_sqrt hrad_le
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul hsa_le_sb (by linarith) (by positivity) (by positivity)
  refine ⟨hanti.concaveOn_of_deriv (convex_Ioi 0) hcont hdiff_int,
    monotoneOn_of_deriv_nonneg (convex_Ioi 0) hcont hdiff_int ?_⟩
  intro a ha
  rw [isOpen_Ioi.interior_eq] at ha
  rw [(hasDerivAt_t_rel_div sys i p a ha).deriv]
  have hrad_a : 0 < (a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 := by positivity
  have hsa_pos : 0 < √((a * p) ^ 2 * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4) :=
    Real.sqrt_pos.mpr hrad_a
  positivity

theorem kinetic_curve_rel (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (i : Fin N) (K : ℝ)
    (h : IsKineticEnergy .relativistic sys D ϱ i K) :
    ∃ Kf : ℝ → ℝ, Kf 1 = K ∧
      (∀ a : ℝ, 0 < a → IsKineticEnergy .relativistic sys (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) i (Kf a)) ∧
      ConcaveOn ℝ (Ioi 0) (fun a ↦ Kf a / a) ∧ MonotoneOn (fun a ↦ Kf a / a) (Ioi 0) ∧ ∃ pv, HasDerivAt Kf pv 1 ∧ pv ≤ 2 * K := by
  rcases h with ⟨μ, hμ, hint_sqrt, hsum_sqrt, hK⟩
  let Kf : ℝ → ℝ := fun a ↦ ∑' k, ϱ.weight k * ∫ x, sys.t .relativistic i (a * √x) ∂(μ k)
  have hsum_t : ∀ a : ℝ,
      Summable (fun k ↦ ϱ.weight k * ∫ x, sys.t .relativistic i (a * √x) ∂(μ k)) := by
    intro a
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hsum_sqrt.mul_left (sys.c * |a|))
    · exact mul_nonneg (hϱ.weight_nonneg k) (integral_nonneg fun x ↦ t_rel_nonneg sys i (a * √x))
    · have hint_le : ∫ x, sys.t .relativistic i (a * √x) ∂(μ k) ≤
          sys.c * |a| * ∫ x, √x ∂(μ k) := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_t_rel_mul sys i (μ k) (hint_sqrt k) a)
          ((hint_sqrt k).const_mul (sys.c * |a|)) fun x ↦ ?_
        calc sys.t .relativistic i (a * √x) ≤ sys.c * |a * √x| := t_rel_le sys i (a * √x)
          _ = sys.c * |a| * √x := by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg x), ← mul_assoc]
      calc ϱ.weight k * ∫ x, sys.t .relativistic i (a * √x) ∂(μ k)
          ≤ ϱ.weight k * (sys.c * |a| * ∫ x, √x ∂(μ k)) :=
            mul_le_mul_of_nonneg_left hint_le (hϱ.weight_nonneg k)
        _ = sys.c * |a| * (ϱ.weight k * ∫ x, √x ∂(μ k)) := by ring
  have hKf_one : Kf 1 = K := by
    simp only [Kf, one_mul]
    exact hK.tsum_eq
  have hKf_kin : ∀ a : ℝ, 0 < a →
      IsKineticEnergy .relativistic sys (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) i (Kf a) := by
    intro a ha
    have hL : 0 < a⁻¹ := inv_pos.mpr ha
    have hmap_meas : Measurable (fun x : ℝ ↦ x / (a⁻¹) ^ 2) := measurable_id.div_const _
    have hsqrt_map : ∀ x : ℝ, √(x / (a⁻¹) ^ 2) = a * √x := by
      intro x
      rw [show x / (a⁻¹) ^ 2 = a ^ 2 * x by rw [inv_pow, div_inv_eq_mul, mul_comm],
        Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    refine ⟨fun k ↦ (μ k).map (fun x ↦ x / (a⁻¹) ^ 2), ?_, ?_, ?_, ?_⟩
    · intro k
      exact isSpectralMeasure_dilation sys D i a⁻¹ hL (ϱ.wave k) (μ k) (hμ k)
    · intro k
      rw [integrable_map_measure Real.continuous_sqrt.measurable.aestronglyMeasurable
        hmap_meas.aemeasurable]
      simpa only [Function.comp_def, hsqrt_map] using (hint_sqrt k).const_mul a
    · have heq : (fun k ↦ (strainState (a⁻¹ • 1) ϱ).weight k *
          ∫ y, √y ∂((μ k).map (fun x ↦ x / (a⁻¹) ^ 2))) =
          fun k ↦ a * (ϱ.weight k * ∫ x, √x ∂(μ k)) := by
        ext k
        change ϱ.weight k * ∫ y, √y ∂((μ k).map (fun x ↦ x / (a⁻¹) ^ 2)) = _
        rw [integral_map hmap_meas.aemeasurable
          Real.continuous_sqrt.measurable.aestronglyMeasurable]
        simp only [hsqrt_map, integral_const_mul]
        ring
      rw [heq]
      exact hsum_sqrt.mul_left a
    · have heq : (fun k ↦ (strainState (a⁻¹ • 1) ϱ).weight k *
          ∫ y, sys.t .relativistic i (√y) ∂((μ k).map (fun x ↦ x / (a⁻¹) ^ 2))) =
          fun k ↦ ϱ.weight k * ∫ x, sys.t .relativistic i (a * √x) ∂(μ k) := by
        ext k
        change ϱ.weight k * ∫ y, sys.t .relativistic i (√y) ∂((μ k).map (fun x ↦ x / (a⁻¹) ^ 2)) = _
        have hmeas_t : AEStronglyMeasurable (fun y ↦ sys.t .relativistic i (√y))
            ((μ k).map (fun x ↦ x / (a⁻¹) ^ 2)) :=
          ((t_rel_continuous sys i).measurable.comp
            Real.continuous_sqrt.measurable).aestronglyMeasurable
        rw [integral_map hmap_meas.aemeasurable hmeas_t]
        simp only [hsqrt_map]
      rw [heq]
      exact (hsum_t a).hasSum
  have hdiv_hasSum : ∀ a : ℝ, 0 < a →
      HasSum (fun k ↦ ϱ.weight k * ∫ x, sys.t .relativistic i (a * √x) / a ∂(μ k)) (Kf a / a) := by
    intro a _
    have h1 := (hsum_t a).hasSum.mul_right a⁻¹
    rw [← div_eq_mul_inv] at h1
    convert h1 using 1
    ext k
    rw [mul_assoc, ← integral_mul_const]
    simp only [div_eq_mul_inv]
  have hconc : ConcaveOn ℝ (Ioi 0) (fun a ↦ Kf a / a) := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy c₁ c₂ hc₁ hc₂ hc12
    have hxy : c₁ * x + c₂ * y ∈ Ioi (0 : ℝ) := by
      simpa only [smul_eq_mul] using (convex_Ioi (0 : ℝ)) hx hy hc₁ hc₂ hc12
    have hsum_lhs : HasSum
        (fun k ↦ c₁ * (ϱ.weight k * ∫ z, sys.t .relativistic i (x * √z) / x ∂(μ k)) +
          c₂ * (ϱ.weight k * ∫ z, sys.t .relativistic i (y * √z) / y ∂(μ k)))
        (c₁ * (Kf x / x) + c₂ * (Kf y / y)) :=
      ((hdiv_hasSum x hx).mul_left c₁).add ((hdiv_hasSum y hy).mul_left c₂)
    simp only [smul_eq_mul]
    apply hasSum_le _ hsum_lhs (hdiv_hasSum (c₁ * x + c₂ * y) hxy)
    intro k
    have hint_x : Integrable (fun z ↦ sys.t .relativistic i (x * √z) / x) (μ k) :=
      (integrable_t_rel_mul sys i (μ k) (hint_sqrt k) x).div_const x
    have hint_y : Integrable (fun z ↦ sys.t .relativistic i (y * √z) / y) (μ k) :=
      (integrable_t_rel_mul sys i (μ k) (hint_sqrt k) y).div_const y
    have hint_xy : Integrable (fun z ↦ sys.t .relativistic i ((c₁ * x + c₂ * y) * √z) /
        (c₁ * x + c₂ * y)) (μ k) :=
      (integrable_t_rel_mul sys i (μ k) (hint_sqrt k) (c₁ * x + c₂ * y)).div_const _
    calc c₁ * (ϱ.weight k * ∫ z, sys.t .relativistic i (x * √z) / x ∂(μ k)) +
          c₂ * (ϱ.weight k * ∫ z, sys.t .relativistic i (y * √z) / y ∂(μ k))
        = ϱ.weight k * (c₁ * ∫ z, sys.t .relativistic i (x * √z) / x ∂(μ k) +
            c₂ * ∫ z, sys.t .relativistic i (y * √z) / y ∂(μ k)) := by ring
      _ = ϱ.weight k * ∫ z, (c₁ * (sys.t .relativistic i (x * √z) / x) +
            c₂ * (sys.t .relativistic i (y * √z) / y)) ∂(μ k) := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hint_x.const_mul c₁) (hint_y.const_mul c₂)]
      _ ≤ ϱ.weight k * ∫ z, sys.t .relativistic i ((c₁ * x + c₂ * y) * √z) /
            (c₁ * x + c₂ * y) ∂(μ k) := by
          apply mul_le_mul_of_nonneg_left _ (hϱ.weight_nonneg k)
          apply integral_mono ((hint_x.const_mul c₁).add (hint_y.const_mul c₂)) hint_xy
          intro z
          have hz := (t_rel_concave sys i (√z) (Real.sqrt_nonneg z)).1.2 hx hy hc₁ hc₂ hc12
          simp only [smul_eq_mul] at hz
          simp only [Pi.add_apply]
          exact hz
  have hmono : MonotoneOn (fun a ↦ Kf a / a) (Ioi 0) := by
    intro a ha b hb hab
    apply hasSum_le _ (hdiv_hasSum a ha) (hdiv_hasSum b hb)
    intro k
    apply mul_le_mul_of_nonneg_left _ (hϱ.weight_nonneg k)
    exact integral_mono
      ((integrable_t_rel_mul sys i (μ k) (hint_sqrt k) a).div_const a)
      ((integrable_t_rel_mul sys i (μ k) (hint_sqrt k) b).div_const b)
      fun z ↦ (t_rel_concave sys i (√z) (Real.sqrt_nonneg z)).2 ha hb hab
  have hderiv_Kf : HasDerivAt Kf
      (∑' k, ϱ.weight k * ∫ x, dtRel sys i 1 (√x) ∂(μ k)) 1 := by
    apply hasDerivAt_tsum_of_dominated
      (f := fun k a ↦ ϱ.weight k * ∫ x, sys.t .relativistic i (a * √x) ∂(μ k))
      (f' := fun k a ↦ ϱ.weight k * ∫ x, dtRel sys i a (√x) ∂(μ k))
      (bound := fun k ↦ sys.c * (ϱ.weight k * ∫ x, √x ∂(μ k)))
    · intro k a
      exact (hasDerivAt_integral_t_rel sys i (μ k) (hint_sqrt k) a).const_mul (ϱ.weight k)
    · intro k a
      rw [abs_mul, abs_of_nonneg (hϱ.weight_nonneg k)]
      calc ϱ.weight k * |∫ x, dtRel sys i a (√x) ∂(μ k)|
          ≤ ϱ.weight k * (sys.c * ∫ x, √x ∂(μ k)) :=
            mul_le_mul_of_nonneg_left (abs_integral_dtRel_le sys i (μ k) (hint_sqrt k) a)
              (hϱ.weight_nonneg k)
        _ = sys.c * (ϱ.weight k * ∫ x, √x ∂(μ k)) := by ring
    · exact hsum_sqrt.mul_left sys.c
    · exact hsum_t
  have hsum_pv : Summable (fun k ↦ ϱ.weight k * ∫ x, dtRel sys i 1 (√x) ∂(μ k)) := by
    have hnorm : Summable (fun k ↦ ‖ϱ.weight k * ∫ x, dtRel sys i 1 (√x) ∂(μ k)‖) := by
      refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
        (hsum_sqrt.mul_left sys.c)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϱ.weight_nonneg k)]
      calc ϱ.weight k * |∫ x, dtRel sys i 1 (√x) ∂(μ k)|
          ≤ ϱ.weight k * (sys.c * ∫ x, √x ∂(μ k)) :=
            mul_le_mul_of_nonneg_left (abs_integral_dtRel_le sys i (μ k) (hint_sqrt k) 1)
              (hϱ.weight_nonneg k)
        _ = sys.c * (ϱ.weight k * ∫ x, √x ∂(μ k)) := by ring
    exact hnorm.of_norm
  have hpv_le : ∑' k, ϱ.weight k * ∫ x, dtRel sys i 1 (√x) ∂(μ k) ≤ 2 * K := by
    apply hasSum_le _ hsum_pv.hasSum (hK.mul_left 2)
    intro k
    have hint_t1 : Integrable (fun x ↦ sys.t .relativistic i (√x)) (μ k) := by
      simpa only [one_mul] using integrable_t_rel_mul sys i (μ k) (hint_sqrt k) 1
    calc ϱ.weight k * ∫ x, dtRel sys i 1 (√x) ∂(μ k)
        ≤ ϱ.weight k * ∫ x, 2 * sys.t .relativistic i (√x) ∂(μ k) := by
          apply mul_le_mul_of_nonneg_left _ (hϱ.weight_nonneg k)
          exact integral_mono (integrable_dtRel sys i (μ k) (hint_sqrt k) 1)
            (hint_t1.const_mul 2) fun x ↦ dtRel_one_le_two_mul sys i (√x)
      _ = 2 * (ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(μ k)) := by
          rw [integral_const_mul]
          ring
  exact ⟨Kf, hKf_one, hKf_kin, hconc, hmono, _, hderiv_Kf, hpv_le⟩

end StiffnessLimit
