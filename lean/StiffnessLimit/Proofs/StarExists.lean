/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # The Rayleigh quotient of a star is bounded below -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma ae_eq_diff_finset (s : Set ℝ) (T : Finset ℝ) :
    (s \ (T : Set ℝ) : Set ℝ) =ᵐ[volume] s := by
  have hnot : ∀ᵐ x ∂volume, x ∉ T := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ x ∉ T} = (T : Set ℝ) := by ext x; simp
    rw [hsub]
    exact T.finite_toSet.countable.measure_zero volume
  filter_upwards [hnot] with x hx
  exact propext ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩

private lemma ae_not_mem_finset (s : Set ℝ) (T : Finset ℝ) :
    ∀ᵐ r ∂(volume.restrict s), r ∉ T := by
  rw [ae_iff]
  have hsub : {r : ℝ | ¬ r ∉ T} = (T : Set ℝ) := by ext r; simp
  rw [hsub]
  exact le_antisymm ((Measure.restrict_apply_le s (T : Set ℝ)).trans
    (T.finite_toSet.countable.measure_zero volume).le) zero_le

private lemma intervalIntegral_eq_setIntegral_Ioo {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ r in a..b, f r = ∫ r in Ioo a b, f r := by
  rw [intervalIntegral.integral_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma intervalIntegrable_iff_integrableOn_Ioo {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} :
    IntervalIntegrable f volume a b ↔ IntegrableOn f (Ioo a b) volume := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma isLayered_aestronglyMeasurable {f : ℝ → ℝ} {R : ℝ} (hf : IsLayered f R) :
    AEStronglyMeasurable f (volume.restrict (Ioo 0 R)) := by
  obtain ⟨_, _, T, hcont⟩ := hf
  have hs : MeasurableSet (Ioo 0 R \ (T : Set ℝ)) :=
    measurableSet_Ioo.diff T.finite_toSet.isClosed.measurableSet
  have hcont' : ContinuousOn f (Ioo 0 R \ (T : Set ℝ)) :=
    hcont.mono (diff_subset_diff_left Ioo_subset_Ico_self)
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo 0 R \ (T : Set ℝ))) :=
    hcont'.aestronglyMeasurable hs
  rwa [Measure.restrict_congr_set (ae_eq_diff_finset (Ioo 0 R) T)] at hmeas

private lemma integrableOn_Ioo_of_bound {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hmeas : AEStronglyMeasurable f (volume.restrict (Ioo a b)))
    (hbound : ∀ᵐ r ∂(volume.restrict (Ioo a b)), ‖f r‖ ≤ C) :
    IntegrableOn f (Ioo a b) volume := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Ioo a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo hab).mp (continuous_const.intervalIntegrable a b)
  exact hconst.mono' hmeas hbound

private lemma massInside_bounds (st : Star) (h : st.IsEquilibrium) {Cρ : ℝ}
    (hρ_le : ∀ r ∈ Ico 0 st.R, st.ρ r ≤ Cρ) {r : ℝ} (hr : r ∈ Ioo 0 st.R) :
    0 ≤ st.massInside r ∧ st.massInside r ≤ 4 * Real.pi / 3 * Cρ * r ^ 3 := by
  have hρ_pos := h.density.2.1
  have hpi_pos := Real.pi_pos
  have hρ_meas : AEStronglyMeasurable st.ρ (volume.restrict (Ioo 0 r)) :=
    (isLayered_aestronglyMeasurable h.density).mono_measure
      (Measure.restrict_mono (Ioo_subset_Ioo_right hr.2.le) le_rfl)
  have hCρ_pos : 0 < Cρ := lt_of_lt_of_le (hρ_pos 0 ⟨le_rfl, h.R_pos⟩) (hρ_le 0 ⟨le_rfl, h.R_pos⟩)
  have hf_meas : AEStronglyMeasurable (fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s)
      (volume.restrict (Ioo 0 r)) :=
    (show Continuous (fun s : ℝ ↦ 4 * Real.pi * s ^ 2) from
      continuous_const.mul (continuous_pow 2)).aestronglyMeasurable.mul hρ_meas
  have hf_int : IntegrableOn (fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s) (Ioo 0 r) volume := by
    apply integrableOn_Ioo_of_bound hr.1.le hf_meas (C := 4 * Real.pi * r ^ 2 * Cρ)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs_Ico : s ∈ Ico 0 st.R := ⟨hs.1.le, hs.2.trans hr.2⟩
    have hnn : 0 ≤ 4 * Real.pi * s ^ 2 * st.ρ s := by
      have := hρ_pos s hs_Ico
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [hs.1, hs.2]
    have hρs : st.ρ s ≤ Cρ := hρ_le s hs_Ico
    calc 4 * Real.pi * s ^ 2 * st.ρ s
        ≤ 4 * Real.pi * s ^ 2 * Cρ := mul_le_mul_of_nonneg_left hρs (by positivity)
      _ ≤ 4 * Real.pi * r ^ 2 * Cρ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs2 (by positivity)) hCρ_pos.le
  have hg_cont : Continuous (fun s : ℝ ↦ 4 * Real.pi * Cρ * s ^ 2) :=
    continuous_const.mul (continuous_pow 2)
  have hg_int : IntegrableOn (fun s ↦ 4 * Real.pi * Cρ * s ^ 2) (Ioo 0 r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo hr.1.le).mp (hg_cont.intervalIntegrable 0 r)
  rw [Star.massInside, intervalIntegral_eq_setIntegral_Ioo hr.1.le]
  constructor
  · apply setIntegral_nonneg measurableSet_Ioo
    intro s hs
    have := hρ_pos s ⟨hs.1.le, hs.2.trans hr.2⟩
    positivity
  · have hle : ∫ s in Ioo 0 r, 4 * Real.pi * s ^ 2 * st.ρ s ≤
        ∫ s in Ioo 0 r, 4 * Real.pi * Cρ * s ^ 2 := by
      apply integral_mono_ae hf_int hg_int
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hρs : st.ρ s ≤ Cρ := hρ_le s ⟨hs.1.le, hs.2.trans hr.2⟩
      calc 4 * Real.pi * s ^ 2 * st.ρ s
          ≤ 4 * Real.pi * s ^ 2 * Cρ := mul_le_mul_of_nonneg_left hρs (by positivity)
        _ = 4 * Real.pi * Cρ * s ^ 2 := by ring
    have hcalc : ∫ s in Ioo 0 r, 4 * Real.pi * Cρ * s ^ 2 = 4 * Real.pi / 3 * Cρ * r ^ 3 := by
      rw [← intervalIntegral_eq_setIntegral_Ioo hr.1.le]
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
          HasDerivAt (fun t : ℝ ↦ 4 * Real.pi / 3 * Cρ * t ^ 3) (4 * Real.pi * Cρ * s ^ 2) s := by
        intro s _
        have hd := (hasDerivAt_pow 3 s).const_mul (4 * Real.pi / 3 * Cρ)
        convert hd using 1
        push_cast
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 r)]
      ring
    linarith

private lemma displacement_id (st : Star) : st.IsDisplacement (fun r ↦ r) := by
  refine ⟨continuousOn_id, rfl, ⟨∅, fun r _ _ ↦ differentiableAt_id⟩, ?_⟩
  have heq : (fun r : ℝ ↦ (r * deriv (fun s : ℝ ↦ s) r) ^ 2) = fun r ↦ r ^ 2 := by
    ext r
    rw [show deriv (fun s : ℝ ↦ s) r = 1 from (hasDerivAt_id r).deriv]
    ring
  rw [heq]
  exact (continuous_pow 2).intervalIntegrable 0 st.R

private lemma massForm_id_pos (st : Star) (h : st.IsEquilibrium) : 0 < st.massForm (fun r ↦ r) := by
  obtain ⟨Cρ, hρ_le⟩ := h.density.1
  have hρ_pos := h.density.2.1
  obtain ⟨Tρ, hρ_cont⟩ := h.density.2.2
  let g : ℝ → ℝ := fun r ↦ st.ρ r * r ^ 2 * r ^ 2
  have hρ_meas : AEStronglyMeasurable st.ρ (volume.restrict (Ioo 0 st.R)) :=
    isLayered_aestronglyMeasurable h.density
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo 0 st.R)) :=
    (hρ_meas.mul (continuous_pow 2).aestronglyMeasurable).mul
      (continuous_pow 2).aestronglyMeasurable
  have hg_int_Ioo : IntegrableOn g (Ioo 0 st.R) volume := by
    apply integrableOn_Ioo_of_bound h.R_pos.le hg_meas (C := Cρ * st.R ^ 2 * st.R ^ 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr_Ico : r ∈ Ico 0 st.R := Ioo_subset_Ico_self hr
    have hnn : 0 ≤ g r := by
      dsimp only [g]
      have := hρ_pos r hr_Ico
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hr2 : r ^ 2 ≤ st.R ^ 2 := by nlinarith [hr.1, hr.2]
    have hρr : st.ρ r ≤ Cρ := hρ_le r hr_Ico
    have hCρ : 0 ≤ Cρ := (hρ_pos 0 ⟨le_rfl, h.R_pos⟩).le.trans (hρ_le 0 ⟨le_rfl, h.R_pos⟩)
    dsimp only [g]
    calc st.ρ r * r ^ 2 * r ^ 2
        ≤ Cρ * r ^ 2 * r ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρr (sq_nonneg r)) (sq_nonneg r)
      _ ≤ Cρ * st.R ^ 2 * st.R ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr2 hCρ) hr2 (sq_nonneg r)
            (mul_nonneg hCρ (sq_nonneg st.R))
  have hg_int : IntervalIntegrable g volume 0 st.R :=
    (intervalIntegrable_iff_integrableOn_Ioo h.R_pos.le).mpr hg_int_Ioo
  let U : Set ℝ := Ioo 0 st.R \ (Tρ : Set ℝ)
  have hU_open : IsOpen U := isOpen_Ioo.sdiff Tρ.finite_toSet.isClosed
  have hU_ne : U.Nonempty := ((Set.Ioo_infinite h.R_pos).diff Tρ.finite_toSet).nonempty
  obtain ⟨r₀, hr₀⟩ := hU_ne
  have hg_cont_U : ContinuousOn g U :=
    ((hρ_cont.mono (diff_subset_diff_left Ioo_subset_Ico_self)).mul (continuous_pow 2).continuousOn).mul
      (continuous_pow 2).continuousOn
  have hg_contAt : ContinuousAt g r₀ := hg_cont_U.continuousAt (hU_open.mem_nhds hr₀)
  have hg_pos₀ : 0 < g r₀ := by
    dsimp only [g]
    have h1 : 0 < st.ρ r₀ := hρ_pos r₀ (Ioo_subset_Ico_self hr₀.1)
    have h2 : 0 < r₀ := hr₀.1.1
    positivity
  have hmem_Ioi : g r₀ ∈ Ioi (g r₀ / 2) := Set.mem_Ioi.mpr (by linarith)
  have hnhds : U ∩ g ⁻¹' Ioi (g r₀ / 2) ∈ 𝓝 r₀ :=
    Filter.inter_mem (hU_open.mem_nhds hr₀) (hg_contAt (isOpen_Ioi.mem_nhds hmem_Ioi))
  obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let a := r₀ - ε / 2
  let b := r₀ + ε / 2
  have ha_ball : a ∈ Metric.ball r₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a]
    constructor <;> linarith
  have hb_ball : b ∈ Metric.ball r₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [b]
    constructor <;> linarith
  have ha0 : 0 < a := (hball ha_ball).1.1.1
  have hbR : b < st.R := (hball hb_ball).1.1.2
  have hab : a < b := by dsimp only [a, b]; linarith
  have hsub_0a : uIcc 0 a ⊆ uIcc 0 st.R := by
    rw [uIcc_of_le ha0.le, uIcc_of_le h.R_pos.le]
    exact Icc_subset_Icc_right (hab.le.trans hbR.le)
  have hsub_ab : uIcc a b ⊆ uIcc 0 st.R := by
    rw [uIcc_of_le hab.le, uIcc_of_le h.R_pos.le]
    exact Icc_subset_Icc ha0.le hbR.le
  have hsub_bR : uIcc b st.R ⊆ uIcc 0 st.R := by
    rw [uIcc_of_le hbR.le, uIcc_of_le h.R_pos.le]
    exact Icc_subset_Icc_left (ha0.le.trans hab.le)
  have hsub_aR : uIcc a st.R ⊆ uIcc 0 st.R := by
    rw [uIcc_of_le (hab.le.trans hbR.le), uIcc_of_le h.R_pos.le]
    exact Icc_subset_Icc_left ha0.le
  have hsplit1 : (∫ r in (0 : ℝ)..a, g r) + (∫ r in a..st.R, g r) = ∫ r in (0 : ℝ)..st.R, g r :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int.mono_set hsub_0a) (hg_int.mono_set hsub_aR)
  have hsplit2 : (∫ r in a..b, g r) + (∫ r in b..st.R, g r) = ∫ r in a..st.R, g r :=
    intervalIntegral.integral_add_adjacent_intervals (hg_int.mono_set hsub_ab) (hg_int.mono_set hsub_bR)
  have hnn_0a : 0 ≤ ∫ r in (0 : ℝ)..a, g r := by
    rw [intervalIntegral_eq_setIntegral_Ioo ha0.le]
    apply setIntegral_nonneg measurableSet_Ioo
    intro r hr
    dsimp only [g]
    have := hρ_pos r ⟨hr.1.le, hr.2.trans (hab.trans hbR)⟩
    positivity
  have hnn_bR : 0 ≤ ∫ r in b..st.R, g r := by
    rw [intervalIntegral_eq_setIntegral_Ioo hbR.le]
    apply setIntegral_nonneg measurableSet_Ioo
    intro r hr
    dsimp only [g]
    have := hρ_pos r ⟨(ha0.trans hab).le.trans hr.1.le, hr.2⟩
    positivity
  have hpos_ab : (b - a) * (g r₀ / 2) ≤ ∫ r in a..b, g r := by
    have hconst : ∫ _ in a..b, (g r₀ / 2) = (b - a) * (g r₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hconst]
    apply intervalIntegral.integral_mono_on hab.le (continuous_const.intervalIntegrable a b)
      (hg_int.mono_set hsub_ab)
    intro r hr
    have hr_ball : r ∈ Metric.ball r₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have ha_eq : a = r₀ - ε / 2 := rfl
      have hb_eq : b = r₀ + ε / 2 := rfl
      constructor <;> linarith [hr.1, hr.2]
    exact le_of_lt (hball hr_ball).2
  have hstrict : 0 < (b - a) * (g r₀ / 2) := mul_pos (by linarith) (by linarith)
  change 0 < ∫ r in (0 : ℝ)..st.R, g r
  linarith

private lemma massForm_nonneg (st : Star) (h : st.IsEquilibrium) (ξ : ℝ → ℝ) :
    0 ≤ st.massForm ξ := by
  rw [Star.massForm, intervalIntegral_eq_setIntegral_Ioo h.R_pos.le]
  apply setIntegral_nonneg measurableSet_Ioo
  intro r hr
  have := h.density.2.1 r (Ioo_subset_Ico_self hr)
  positivity

private lemma stiffnessForm_ge_mul_massForm (st : Star) (h : st.IsEquilibrium) {Cρ : ℝ}
    (hρ_le : ∀ r ∈ Ico 0 st.R, st.ρ r ≤ Cρ) {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) :
    IntervalIntegrable (fun r ↦ st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ^ 2 + 4 * r * deriv st.P r * ξ r ^ 2 +
      4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2) volume 0 st.R ∧
    -(16 * Real.pi / 3 * st.G * Cρ) * st.massForm ξ ≤ st.stiffnessForm ξ := by
  have hρ_pos := h.density.2.1
  obtain ⟨CB, hB_le⟩ := h.bulk.1
  have hB_pos := h.bulk.2.1
  obtain ⟨TP, hP_deriv⟩ := h.hydrostatic
  obtain ⟨Cμ, hμ_le⟩ := h.shear_bounded
  have hμ_nn := h.shear_nonneg
  have hμ_meas := h.shear_measurable
  obtain ⟨hξ_cont, _, ⟨Tξ, hξ_diff⟩, hξ_int⟩ := hξ
  have hCρ_pos : 0 < Cρ := lt_of_lt_of_le (hρ_pos 0 ⟨le_rfl, h.R_pos⟩) (hρ_le 0 ⟨le_rfl, h.R_pos⟩)
  have hCB_pos : 0 < CB := lt_of_lt_of_le (hB_pos 0 ⟨le_rfl, h.R_pos⟩) (hB_le 0 ⟨le_rfl, h.R_pos⟩)
  have hCμ_nn : 0 ≤ Cμ :=
    (hμ_nn (st.R / 2) ⟨by linarith [h.R_pos], by linarith [h.R_pos]⟩).trans
      (hμ_le (st.R / 2) ⟨by linarith [h.R_pos], by linarith [h.R_pos]⟩)
  obtain ⟨x₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.R_pos.le) (hξ_cont.pow 2)
  let Mξ2 : ℝ := ξ x₀ ^ 2
  have hMξ2_nn : 0 ≤ Mξ2 := sq_nonneg (ξ x₀)
  have hξ2_le : ∀ r ∈ Icc 0 st.R, ξ r ^ 2 ≤ Mξ2 := fun r hr ↦ hmax hr
  have hρ_meas : AEStronglyMeasurable st.ρ (volume.restrict (Ioo 0 st.R)) :=
    isLayered_aestronglyMeasurable h.density
  have hB_meas : AEStronglyMeasurable st.B (volume.restrict (Ioo 0 st.R)) :=
    isLayered_aestronglyMeasurable h.bulk
  have hξ_meas : AEStronglyMeasurable ξ (volume.restrict (Ioo 0 st.R)) :=
    (hξ_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hdξ_meas : AEStronglyMeasurable (deriv ξ) (volume.restrict (Ioo 0 st.R)) :=
    (measurable_deriv ξ).aestronglyMeasurable
  have hdP_meas : AEStronglyMeasurable (deriv st.P) (volume.restrict (Ioo 0 st.R)) :=
    (measurable_deriv st.P).aestronglyMeasurable
  have hrdξ_int : IntegrableOn (fun r ↦ (r * deriv ξ r) ^ 2) (Ioo 0 st.R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo h.R_pos.le).mp hξ_int
  have hmass_meas : AEStronglyMeasurable (fun r ↦ st.ρ r * ξ r ^ 2 * r ^ 2)
      (volume.restrict (Ioo 0 st.R)) :=
    (hρ_meas.mul ((continuous_pow 2).comp_aestronglyMeasurable hξ_meas)).mul
      (continuous_pow 2).aestronglyMeasurable
  have hmass_int : IntegrableOn (fun r ↦ st.ρ r * ξ r ^ 2 * r ^ 2) (Ioo 0 st.R) volume := by
    apply integrableOn_Ioo_of_bound h.R_pos.le hmass_meas (C := Cρ * Mξ2 * st.R ^ 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr_Ico : r ∈ Ico 0 st.R := Ioo_subset_Ico_self hr
    have hnn : 0 ≤ st.ρ r * ξ r ^ 2 * r ^ 2 := by
      have := hρ_pos r hr_Ico
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hr2 : r ^ 2 ≤ st.R ^ 2 := by nlinarith [hr.1, hr.2]
    have hρr : st.ρ r ≤ Cρ := hρ_le r hr_Ico
    have hξr : ξ r ^ 2 ≤ Mξ2 := hξ2_le r (Ioo_subset_Icc_self hr)
    calc st.ρ r * ξ r ^ 2 * r ^ 2
        ≤ Cρ * Mξ2 * r ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hρr hξr (sq_nonneg _) hCρ_pos.le) (sq_nonneg r)
      _ ≤ Cρ * Mξ2 * st.R ^ 2 :=
          mul_le_mul_of_nonneg_left hr2 (mul_nonneg hCρ_pos.le hMξ2_nn)
  let f₁ : ℝ → ℝ := fun r ↦ st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ^ 2
  let f₂ : ℝ → ℝ := fun r ↦ 4 * r * deriv st.P r * ξ r ^ 2
  let f₃ : ℝ → ℝ := fun r ↦ 4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2
  let f₁' : ℝ → ℝ := fun r ↦ st.B r * (2 * ξ r + r * deriv ξ r) ^ 2
  have hf₁'_ae : f₁' =ᵐ[volume.restrict (Ioo 0 st.R)] f₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_not_mem_finset (Ioo 0 st.R) Tξ] with r hr hT
    have hdiff : HasDerivAt (fun s : ℝ ↦ s ^ 2 * ξ s) (2 * r * ξ r + r ^ 2 * deriv ξ r) r := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
        convert hasDerivAt_pow 2 r using 1
        push_cast
        ring
      exact hd1.mul (hξ_diff r hr hT).hasDerivAt
    dsimp only [f₁', f₁]
    rw [hdiff.deriv]
    have hsq : (2 * r * ξ r + r ^ 2 * deriv ξ r) ^ 2 = r ^ 2 * (2 * ξ r + r * deriv ξ r) ^ 2 := by
      ring
    rw [hsq, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hr.1.ne')]
  have hf₁'_meas : AEStronglyMeasurable f₁' (volume.restrict (Ioo 0 st.R)) := by
    have hlin : AEStronglyMeasurable (fun r ↦ 2 * ξ r + r * deriv ξ r)
        (volume.restrict (Ioo 0 st.R)) :=
      ((show Continuous (fun _ : ℝ ↦ (2 : ℝ)) from continuous_const).aestronglyMeasurable.mul
        hξ_meas).add (continuous_id.aestronglyMeasurable.mul hdξ_meas)
    exact hB_meas.mul ((continuous_pow 2).comp_aestronglyMeasurable hlin)
  have hg₁_int : IntegrableOn (fun r ↦ CB * (8 * Mξ2 + 2 * (r * deriv ξ r) ^ 2))
      (Ioo 0 st.R) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ 8 * Mξ2) (Ioo 0 st.R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo h.R_pos.le).mp
        (continuous_const.intervalIntegrable 0 st.R)
    exact (hc.add (hrdξ_int.const_mul 2)).const_mul CB
  have hf₁'_int : IntegrableOn f₁' (Ioo 0 st.R) volume := by
    apply hg₁_int.mono' hf₁'_meas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hB_nn : 0 ≤ st.B r := (hB_pos r (Ioo_subset_Ico_self hr)).le
    have hnn : 0 ≤ f₁' r := mul_nonneg hB_nn (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hsq : (2 * ξ r + r * deriv ξ r) ^ 2 ≤ 8 * ξ r ^ 2 + 2 * (r * deriv ξ r) ^ 2 := by
      nlinarith [sq_nonneg (2 * ξ r - r * deriv ξ r)]
    have hξr : ξ r ^ 2 ≤ Mξ2 := hξ2_le r (Ioo_subset_Icc_self hr)
    have hBr : st.B r ≤ CB := hB_le r (Ioo_subset_Ico_self hr)
    dsimp only [f₁']
    calc st.B r * (2 * ξ r + r * deriv ξ r) ^ 2
        ≤ CB * (2 * ξ r + r * deriv ξ r) ^ 2 := mul_le_mul_of_nonneg_right hBr (sq_nonneg _)
      _ ≤ CB * (8 * Mξ2 + 2 * (r * deriv ξ r) ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hCB_pos.le
  have hf₁_int : IntegrableOn f₁ (Ioo 0 st.R) volume := hf₁'_int.congr hf₁'_ae
  have hf₂_bounds : ∀ r ∈ Ioo 0 st.R, r ∉ TP →
      -(16 * Real.pi / 3 * st.G * Cρ) * (st.ρ r * ξ r ^ 2 * r ^ 2) ≤ f₂ r ∧ f₂ r ≤ 0 := by
    intro r hr hT
    have hdP : deriv st.P r = -(st.G * st.massInside r * st.ρ r / r ^ 2) :=
      (hP_deriv r hr hT).deriv
    obtain ⟨hm_nn, hm_le⟩ := massInside_bounds st h hρ_le hr
    have hρr_pos : 0 < st.ρ r := hρ_pos r (Ioo_subset_Ico_self hr)
    have hr_pos : 0 < r := hr.1
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hf₂_eq : f₂ r = -(4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2 / r) := by
      dsimp only [f₂]
      rw [hdP]
      have hr2 : r ^ 2 = r * r := sq r
      rw [hr2, ← div_div, mul_neg, neg_mul]
      congr 1
      calc 4 * r * (st.G * st.massInside r * st.ρ r / r / r) * ξ r ^ 2
          = 4 * (st.G * st.massInside r * st.ρ r / r / r * r) * ξ r ^ 2 := by ring
        _ = 4 * (st.G * st.massInside r * st.ρ r / r) * ξ r ^ 2 := by rw [div_mul_cancel₀ _ hr_ne]
        _ = 4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2 / r := by ring
    rw [hf₂_eq]
    constructor
    · have h1 : 4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2 / r ≤
          4 * st.G * (4 * Real.pi / 3 * Cρ * r ^ 3) * st.ρ r * ξ r ^ 2 / r := by
        have hfac : 0 ≤ 4 * st.G := by linarith [h.G_pos]
        have hfac2 : 0 ≤ st.ρ r * ξ r ^ 2 := mul_nonneg hρr_pos.le (sq_nonneg _)
        apply div_le_div_of_nonneg_right _ hr_pos.le
        have hm' : 4 * st.G * st.massInside r ≤ 4 * st.G * (4 * Real.pi / 3 * Cρ * r ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hfac
        calc 4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2
            = (4 * st.G * st.massInside r) * (st.ρ r * ξ r ^ 2) := by ring
          _ ≤ (4 * st.G * (4 * Real.pi / 3 * Cρ * r ^ 3)) * (st.ρ r * ξ r ^ 2) :=
              mul_le_mul_of_nonneg_right hm' hfac2
          _ = 4 * st.G * (4 * Real.pi / 3 * Cρ * r ^ 3) * st.ρ r * ξ r ^ 2 := by ring
      have h2 : 4 * st.G * (4 * Real.pi / 3 * Cρ * r ^ 3) * st.ρ r * ξ r ^ 2 / r =
          16 * Real.pi / 3 * st.G * Cρ * (st.ρ r * ξ r ^ 2 * r ^ 2) := by
        calc 4 * st.G * (4 * Real.pi / 3 * Cρ * r ^ 3) * st.ρ r * ξ r ^ 2 / r
            = (16 * Real.pi / 3 * st.G * Cρ * (st.ρ r * ξ r ^ 2 * r ^ 2)) * (r / r) := by ring
          _ = 16 * Real.pi / 3 * st.G * Cρ * (st.ρ r * ξ r ^ 2 * r ^ 2) := by
              rw [div_self hr_ne, mul_one]
      rw [neg_mul]
      linarith
    · have : 0 ≤ 4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2 / r := by
        have := h.G_pos
        positivity
      linarith
  have hf₂_meas : AEStronglyMeasurable f₂ (volume.restrict (Ioo 0 st.R)) :=
    ((show Continuous (fun r : ℝ ↦ 4 * r) from
      continuous_const.mul continuous_id).aestronglyMeasurable.mul hdP_meas).mul
      ((continuous_pow 2).comp_aestronglyMeasurable hξ_meas)
  have hf₂_int : IntegrableOn f₂ (Ioo 0 st.R) volume := by
    apply (hmass_int.const_mul (16 * Real.pi / 3 * st.G * Cρ)).mono' hf₂_meas
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_not_mem_finset (Ioo 0 st.R) TP] with r hr hT
    obtain ⟨hlo, hhi⟩ := hf₂_bounds r hr hT
    rw [neg_mul] at hlo
    rw [Real.norm_eq_abs, abs_of_nonpos hhi]
    linarith
  let f₃' : ℝ → ℝ := fun r ↦ 4 / 3 * st.μ r * (r * deriv ξ r - ξ r) ^ 2
  have hf₃'_ae : f₃' =ᵐ[volume.restrict (Ioo 0 st.R)] f₃ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    dsimp only [f₃', f₃]
    have hsub : r * (deriv ξ r - ξ r / r) = r * deriv ξ r - ξ r := by
      rw [mul_sub, mul_div_cancel₀ _ hr0]
    calc 4 / 3 * st.μ r * (r * deriv ξ r - ξ r) ^ 2
        = 4 / 3 * st.μ r * (r * (deriv ξ r - ξ r / r)) ^ 2 := by rw [hsub]
      _ = 4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2 := by ring
  have hf₃'_meas : AEStronglyMeasurable f₃' (volume.restrict (Ioo 0 st.R)) := by
    have hlin : AEStronglyMeasurable (fun r ↦ r * deriv ξ r - ξ r)
        (volume.restrict (Ioo 0 st.R)) :=
      (continuous_id.aestronglyMeasurable.mul hdξ_meas).sub hξ_meas
    have h1 : AEStronglyMeasurable (fun r ↦ (4 / 3 : ℝ) * st.μ r)
        (volume.restrict (Ioo 0 st.R)) :=
      (show Continuous (fun _ : ℝ ↦ (4 / 3 : ℝ)) from continuous_const).aestronglyMeasurable.mul
        hμ_meas
    exact h1.mul ((continuous_pow 2).comp_aestronglyMeasurable hlin)
  have hg₃_int : IntegrableOn (fun r ↦ 4 / 3 * Cμ * (2 * (r * deriv ξ r) ^ 2 + 2 * Mξ2))
      (Ioo 0 st.R) volume := by
    have hc : IntegrableOn (fun _ : ℝ ↦ 2 * Mξ2) (Ioo 0 st.R) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo h.R_pos.le).mp
        (continuous_const.intervalIntegrable 0 st.R)
    exact ((hrdξ_int.const_mul 2).add hc).const_mul (4 / 3 * Cμ)
  have hf₃'_int : IntegrableOn f₃' (Ioo 0 st.R) volume := by
    apply hg₃_int.mono' hf₃'_meas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hnn : 0 ≤ f₃' r := by
      dsimp only [f₃']
      have := hμ_nn r hr
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hsq : (r * deriv ξ r - ξ r) ^ 2 ≤ 2 * (r * deriv ξ r) ^ 2 + 2 * ξ r ^ 2 := by
      nlinarith [sq_nonneg (r * deriv ξ r + ξ r)]
    have hξr : ξ r ^ 2 ≤ Mξ2 := hξ2_le r (Ioo_subset_Icc_self hr)
    have hμr : st.μ r ≤ Cμ := hμ_le r hr
    dsimp only [f₃']
    calc 4 / 3 * st.μ r * (r * deriv ξ r - ξ r) ^ 2
        ≤ 4 / 3 * Cμ * (r * deriv ξ r - ξ r) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμr (by norm_num)) (sq_nonneg _)
      _ ≤ 4 / 3 * Cμ * (2 * (r * deriv ξ r) ^ 2 + 2 * Mξ2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hf₃_int : IntegrableOn f₃ (Ioo 0 st.R) volume := hf₃'_int.congr hf₃'_ae
  have hF_int : IntegrableOn (fun r ↦ f₁ r + f₂ r + f₃ r) (Ioo 0 st.R) volume :=
    (hf₁_int.add hf₂_int).add hf₃_int
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo h.R_pos.le).mpr hF_int, ?_⟩
  have hG_int : IntegrableOn (fun r ↦ -(16 * Real.pi / 3 * st.G * Cρ) * (st.ρ r * ξ r ^ 2 * r ^ 2))
      (Ioo 0 st.R) volume :=
    hmass_int.const_mul _
  have hle_ae : (fun r ↦ -(16 * Real.pi / 3 * st.G * Cρ) * (st.ρ r * ξ r ^ 2 * r ^ 2))
      ≤ᵐ[volume.restrict (Ioo 0 st.R)] (fun r ↦ f₁ r + f₂ r + f₃ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_not_mem_finset (Ioo 0 st.R) TP] with r hr hT
    have hf₁_nn : 0 ≤ f₁ r := by
      dsimp only [f₁]
      have := hB_pos r (Ioo_subset_Ico_self hr)
      positivity
    have hf₃_nn : 0 ≤ f₃ r := by
      dsimp only [f₃]
      have := hμ_nn r hr
      positivity
    have hf₂_lo := (hf₂_bounds r hr hT).1
    linarith
  have hint_le := integral_mono_ae hG_int hF_int hle_ae
  rw [integral_const_mul] at hint_le
  rw [Star.massForm, Star.stiffnessForm, intervalIntegral_eq_setIntegral_Ioo h.R_pos.le,
    intervalIntegral_eq_setIntegral_Ioo h.R_pos.le]
  exact hint_le

/-- For a star in hydrostatic equilibrium the integral in `Star.stiffnessForm` exists for every displacement. -/
theorem stiffness_integrable (st : Star) (h : st.IsEquilibrium) (ξ : ℝ → ℝ) (hξ : st.IsDisplacement ξ) :
    IntervalIntegrable (fun r ↦ st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ^ 2 + 4 * r * deriv st.P r * ξ r ^ 2 +
      4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2) volume 0 st.R := by
  obtain ⟨Cρ, hρ_le⟩ := h.density.1
  exact (stiffnessForm_ge_mul_massForm st h hρ_le hξ).1

theorem prove_star_frequency_exists (st : Star) (h : st.IsEquilibrium) : ∃ ω2, st.IsLowestFrequencySq ω2 := by
  let S : Set ℝ :=
    {x | ∃ ξ, st.IsDisplacement ξ ∧ st.massForm ξ ≠ 0 ∧ x = st.stiffnessForm ξ / st.massForm ξ}
  have hne : S.Nonempty :=
    ⟨st.stiffnessForm (fun r ↦ r) / st.massForm (fun r ↦ r),
      ⟨fun r ↦ r, displacement_id st, (massForm_id_pos st h).ne', rfl⟩⟩
  obtain ⟨Cρ, hρ_le⟩ := h.density.1
  have hbdd : BddBelow S := by
    refine ⟨-(16 * Real.pi / 3 * st.G * Cρ), ?_⟩
    rintro x ⟨ξ, hξ, hmass_ne, rfl⟩
    have hmass_pos : 0 < st.massForm ξ :=
      lt_of_le_of_ne (massForm_nonneg st h ξ) hmass_ne.symm
    rw [le_div_iff₀ hmass_pos]
    exact (stiffnessForm_ge_mul_massForm st h hρ_le hξ).2
  exact Real.exists_isGLB hne hbdd

end StiffnessLimit
