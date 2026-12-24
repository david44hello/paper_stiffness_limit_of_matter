/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StarExists

/-! # The Rayleigh quotient of a star is bounded below -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma volume_finset_zero (S : Finset ℝ) : volume (S : Set ℝ) = 0 :=
  Finset.induction_on S (by simp) fun a s _ ih ↦ by
    rw [Finset.coe_insert, Set.insert_eq]
    exact measure_union_null (measure_singleton a) ih

private lemma Ioo_diff_finset_ae_eq_Ioc (r : ℝ) (T : Finset ℝ) :
    (Ioo (0 : ℝ) r \ (T : Set ℝ) : Set ℝ) =ᵐ[volume] Ioc 0 r := by
  have hcompl : ∀ᵐ x ∂volume, x ∉ ((insert r T : Finset ℝ) : Set ℝ) := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using volume_finset_zero (insert r T)
  filter_upwards [hcompl] with x hx
  simp only [Finset.mem_coe, Finset.mem_insert, not_or] at hx
  exact propext ⟨fun h ↦ ⟨h.1.1, h.1.2.le⟩,
    fun h ↦ ⟨⟨h.1, lt_of_le_of_ne h.2 hx.1⟩, fun hT ↦ hx.2 (Finset.mem_coe.mp hT)⟩⟩

private lemma integrableOn_Ioc_of_continuousOn_diff_finset {f : ℝ → ℝ} {r M : ℝ} {T : Finset ℝ}
    (hf_cont : ContinuousOn f (Ioo 0 r \ (T : Set ℝ)))
    (hf_bound : ∀ x ∈ Ioo 0 r, ‖f x‖ ≤ M) :
    IntegrableOn f (Ioc 0 r) volume := by
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 r)) := by
    rw [← Measure.restrict_congr_set (Ioo_diff_finset_ae_eq_Ioc r T)]
    exact hf_cont.aestronglyMeasurable (measurableSet_Ioo.diff T.finite_toSet.measurableSet)
  have hbound : ∀ᵐ x ∂volume.restrict (Ioc 0 r), ‖f x‖ ≤ M := by
    rw [← Measure.restrict_congr_set (Ioo_diff_finset_ae_eq_Ioc r ∅)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (∅ : Finset ℝ).finite_toSet.measurableSet)] with x hx
    exact hf_bound x hx.1
  have hconst : IntegrableOn (fun _ : ℝ ↦ M) (Ioc 0 r) volume :=
    ((continuous_const : Continuous (fun _ : ℝ ↦ M)).intervalIntegrable 0 r).1
  exact Integrable.mono' hconst hmeas hbound

private lemma massInside_le (st : Star) (h : st.IsEquilibrium) (C : ℝ)
    (hC : ∀ r ∈ Ico 0 st.R, st.ρ r ≤ C) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ st.R) :
    st.massInside r ≤ 4 * Real.pi / 3 * C * r ^ 3 := by
  rw [Star.massInside, intervalIntegral.integral_of_le hr0]
  obtain ⟨Tρ, hρ_cont⟩ := h.density.2.2
  have hsub : Ioo 0 r \ (Tρ : Set ℝ) ⊆ Ico 0 st.R \ (Tρ : Set ℝ) :=
    fun s hs ↦ ⟨⟨hs.1.1.le, hs.1.2.trans_le hrR⟩, hs.2⟩
  have hcont : ContinuousOn (fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s) (Ioo 0 r \ (Tρ : Set ℝ)) :=
    ((continuous_const.mul (continuous_pow 2)).continuousOn).mul (hρ_cont.mono hsub)
  have hbound : ∀ s ∈ Ioo 0 r, ‖4 * Real.pi * s ^ 2 * st.ρ s‖ ≤ 4 * Real.pi * r ^ 2 * C := by
    intro s hs
    have hs' : s ∈ Ico 0 st.R := ⟨hs.1.le, hs.2.trans_le hrR⟩
    have hρs_pos : 0 < st.ρ s := h.density.2.1 s hs'
    have hρs_le : st.ρ s ≤ C := hC s hs'
    have hpi : 0 ≤ 4 * Real.pi := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hs2 : s ^ 2 ≤ r ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 : 4 * Real.pi * s ^ 2 * st.ρ s ≤ 4 * Real.pi * s ^ 2 * C :=
      mul_le_mul_of_nonneg_left hρs_le (by positivity)
    have h2 : 4 * Real.pi * s ^ 2 * C ≤ 4 * Real.pi * r ^ 2 * C := by
      have hC0 : 0 ≤ C := (hρs_pos.trans_le hρs_le).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 hpi) hC0
    exact h1.trans h2
  have hf_int : IntegrableOn (fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s) (Ioc 0 r) volume :=
    integrableOn_Ioc_of_continuousOn_diff_finset hcont hbound
  have hg_cont : Continuous (fun s : ℝ ↦ 4 * Real.pi * s ^ 2 * C) :=
    (continuous_const.mul (continuous_pow 2)).mul continuous_const
  have hg_int : IntegrableOn (fun s ↦ 4 * Real.pi * s ^ 2 * C) (Ioc 0 r) volume :=
    (hg_cont.intervalIntegrable 0 r).1
  have hae : (fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s) ≤ᵐ[volume.restrict (Ioc 0 r)]
      (fun s ↦ 4 * Real.pi * s ^ 2 * C) := by
    rw [← Measure.restrict_congr_set (Ioo_diff_finset_ae_eq_Ioc r ∅)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (∅ : Finset ℝ).finite_toSet.measurableSet)] with s hs
    have hs' : s ∈ Ico 0 st.R := ⟨hs.1.1.le, hs.1.2.trans_le hrR⟩
    exact mul_le_mul_of_nonneg_left (hC s hs') (by positivity)
  have hle : ∫ s in Ioc 0 r, 4 * Real.pi * s ^ 2 * st.ρ s ≤ ∫ s in Ioc 0 r, 4 * Real.pi * s ^ 2 * C :=
    integral_mono_ae hf_int hg_int hae
  have hcalc : ∫ s in Ioc 0 r, 4 * Real.pi * s ^ 2 * C = 4 * Real.pi / 3 * C * r ^ 3 := by
    rw [← intervalIntegral.integral_of_le hr0]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun x ↦ 4 * Real.pi / 3 * C * x ^ 3) (4 * Real.pi * s ^ 2 * C) s := by
      intro s _
      convert (hasDerivAt_pow 3 s).const_mul (4 * Real.pi / 3 * C) using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 r)]
    ring
  rw [hcalc] at hle
  exact hle

private lemma massForm_integrableOn (st : Star) (h : st.IsEquilibrium) (C : ℝ)
    (hC : ∀ r ∈ Ico 0 st.R, st.ρ r ≤ C) (ξ : ℝ → ℝ) (hξ : st.IsDisplacement ξ) :
    IntegrableOn (fun r ↦ st.ρ r * ξ r ^ 2 * r ^ 2) (Ioc 0 st.R) volume := by
  obtain ⟨Tρ, hρ_cont⟩ := h.density.2.2
  have hsub1 : Ioo 0 st.R \ (Tρ : Set ℝ) ⊆ Ico 0 st.R \ (Tρ : Set ℝ) :=
    fun r hr ↦ ⟨⟨hr.1.1.le, hr.1.2⟩, hr.2⟩
  have hsub2 : Ioo 0 st.R \ (Tρ : Set ℝ) ⊆ Icc 0 st.R :=
    fun r hr ↦ ⟨hr.1.1.le, hr.1.2.le⟩
  have hcont : ContinuousOn (fun r ↦ st.ρ r * ξ r ^ 2 * r ^ 2) (Ioo 0 st.R \ (Tρ : Set ℝ)) :=
    ((hρ_cont.mono hsub1).mul ((hξ.1.mono hsub2).pow 2)).mul (continuous_pow 2).continuousOn
  obtain ⟨r₀, _, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.R_pos.le) (hξ.1.pow 2)
  have hbound : ∀ r ∈ Ioo 0 st.R, ‖st.ρ r * ξ r ^ 2 * r ^ 2‖ ≤ C * ξ r₀ ^ 2 * st.R ^ 2 := by
    intro r hr
    have hr' : r ∈ Ico 0 st.R := ⟨hr.1.le, hr.2⟩
    have hr_cc : r ∈ Icc 0 st.R := ⟨hr.1.le, hr.2.le⟩
    have hρ_pos : 0 < st.ρ r := h.density.2.1 r hr'
    have hρ_le : st.ρ r ≤ C := hC r hr'
    have hC0 : 0 ≤ C := (hρ_pos.trans_le hρ_le).le
    have hξ_le : ξ r ^ 2 ≤ ξ r₀ ^ 2 := hr₀_max hr_cc
    have hr2_le : r ^ 2 ≤ st.R ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : st.ρ r * ξ r ^ 2 ≤ C * ξ r₀ ^ 2 :=
      mul_le_mul hρ_le hξ_le (sq_nonneg _) hC0
    exact mul_le_mul h1 hr2_le (sq_nonneg _) (by positivity)
  exact integrableOn_Ioc_of_continuousOn_diff_finset hcont hbound

private lemma massForm_nonneg (st : Star) (h : st.IsEquilibrium) (ξ : ℝ → ℝ) :
    0 ≤ st.massForm ξ := by
  rw [Star.massForm, intervalIntegral.integral_of_le h.R_pos.le]
  apply integral_nonneg_of_ae
  rw [← Measure.restrict_congr_set (Ioo_diff_finset_ae_eq_Ioc st.R ∅)]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff (∅ : Finset ℝ).finite_toSet.measurableSet)] with r hr
  have hρ : 0 < st.ρ r := h.density.2.1 r ⟨hr.1.1.le, hr.1.2⟩
  show 0 ≤ st.ρ r * ξ r ^ 2 * r ^ 2
  positivity

/-- The Rayleigh quotient of a star is at least `- (16π/3) G C` if `C` is an upper bound of the density. -/
theorem star_quotient_lower (st : Star) (h : st.IsEquilibrium) (C : ℝ) (hC : ∀ r ∈ Ico 0 st.R, st.ρ r ≤ C) (ξ : ℝ → ℝ) (hξ : st.IsDisplacement ξ)
    (hm : st.massForm ξ ≠ 0) : -(16 * Real.pi / 3 * st.G * C) ≤ st.stiffnessForm ξ / st.massForm ξ := by
  have hG : 0 < st.G := h.G_pos
  have hC_pos : 0 < C := lt_of_lt_of_le (h.density.2.1 0 ⟨le_rfl, h.R_pos⟩) (hC 0 ⟨le_rfl, h.R_pos⟩)
  have hK_nonneg : 0 ≤ 16 * Real.pi / 3 * st.G * C := by positivity
  have hm_pos : 0 < st.massForm ξ := lt_of_le_of_ne (massForm_nonneg st h ξ) hm.symm
  rw [le_div_iff₀ hm_pos]
  let F : ℝ → ℝ := fun r ↦ st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ^ 2 +
    4 * r * deriv st.P r * ξ r ^ 2 + 4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2
  have hstiff : st.stiffnessForm ξ = ∫ r in Ioc 0 st.R, F r :=
    intervalIntegral.integral_of_le h.R_pos.le
  rw [hstiff]
  by_cases hF : IntegrableOn F (Ioc 0 st.R) volume
  · have hmass_eq : st.massForm ξ = ∫ r in Ioc 0 st.R, st.ρ r * ξ r ^ 2 * r ^ 2 :=
      intervalIntegral.integral_of_le h.R_pos.le
    rw [hmass_eq, ← integral_const_mul]
    have hmass_int : IntegrableOn (fun r ↦ st.ρ r * ξ r ^ 2 * r ^ 2) (Ioc 0 st.R) volume :=
      massForm_integrableOn st h C hC ξ hξ
    refine integral_mono_ae (Integrable.const_mul hmass_int _) hF ?_
    obtain ⟨TP, hP⟩ := h.hydrostatic
    rw [← Measure.restrict_congr_set (Ioo_diff_finset_ae_eq_Ioc st.R TP)]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.diff TP.finite_toSet.measurableSet)] with r hr
    have hr_oo : r ∈ Ioo 0 st.R := hr.1
    have hr_co : r ∈ Ico 0 st.R := ⟨hr_oo.1.le, hr_oo.2⟩
    have hr_notT : r ∉ TP := fun hT ↦ hr.2 (Finset.mem_coe.mpr hT)
    have hr_pos : 0 < r := hr_oo.1
    have hρ_pos : 0 < st.ρ r := h.density.2.1 r hr_co
    have hB_pos : 0 < st.B r := h.bulk.2.1 r hr_co
    have hμ_nonneg : 0 ≤ st.μ r := h.shear_nonneg r hr_oo
    have hP' : deriv st.P r = -(st.G * st.massInside r * st.ρ r / r ^ 2) :=
      (hP r hr_oo hr_notT).deriv
    have hm_le : st.massInside r ≤ 4 * Real.pi / 3 * C * r ^ 3 :=
      massInside_le st h C hC hr_pos.le hr_oo.2.le
    have hterm1 : 0 ≤ st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * ξ s) r ^ 2 := by positivity
    have hterm3 : 0 ≤ 4 / 3 * st.μ r * r ^ 2 * (deriv ξ r - ξ r / r) ^ 2 := by positivity
    have hcoeff : 0 ≤ 4 * st.G * st.ρ r * ξ r ^ 2 / r := by positivity
    have hterm2_eq : 4 * r * deriv st.P r * ξ r ^ 2 =
        -(4 * st.G * st.ρ r * ξ r ^ 2 / r) * st.massInside r := by
      rw [hP']
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hrr : r / r ^ 2 = 1 / r := by rw [sq, div_mul_eq_div_div, div_self hr0]
      calc 4 * r * -(st.G * st.massInside r * st.ρ r / r ^ 2) * ξ r ^ 2
          = -(4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2) * (r / r ^ 2) := by ring
        _ = -(4 * st.G * st.massInside r * st.ρ r * ξ r ^ 2) * (1 / r) := by rw [hrr]
        _ = -(4 * st.G * st.ρ r * ξ r ^ 2 / r) * st.massInside r := by ring
    have hterm2_ge : -(16 * Real.pi / 3 * st.G * C) * (st.ρ r * ξ r ^ 2 * r ^ 2) ≤
        4 * r * deriv st.P r * ξ r ^ 2 := by
      have hmul : (4 * st.G * st.ρ r * ξ r ^ 2 / r) * st.massInside r ≤
          (4 * st.G * st.ρ r * ξ r ^ 2 / r) * (4 * Real.pi / 3 * C * r ^ 3) :=
        mul_le_mul_of_nonneg_left hm_le hcoeff
      have hsimp : (4 * st.G * st.ρ r * ξ r ^ 2 / r) * (4 * Real.pi / 3 * C * r ^ 3) =
          16 * Real.pi / 3 * st.G * C * (st.ρ r * ξ r ^ 2 * r ^ 2) := by
        have hr0 : r ≠ 0 := hr_pos.ne'
        calc (4 * st.G * st.ρ r * ξ r ^ 2 / r) * (4 * Real.pi / 3 * C * r ^ 3)
            = (16 * Real.pi / 3 * st.G * C * (st.ρ r * ξ r ^ 2 * r ^ 2)) * (r / r) := by ring
          _ = 16 * Real.pi / 3 * st.G * C * (st.ρ r * ξ r ^ 2 * r ^ 2) := by rw [div_self hr0, mul_one]
      rw [hterm2_eq, neg_mul, neg_mul, ← hsimp]
      exact neg_le_neg hmul
    show -(16 * Real.pi / 3 * st.G * C) * (st.ρ r * ξ r ^ 2 * r ^ 2) ≤ F r
    dsimp only [F]
    linarith
  · rw [integral_undef hF, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg hK_nonneg hm_pos.le)

theorem star_frequency_lower (st : Star) (h : st.IsEquilibrium) (ω2 : ℝ) (hω : st.IsLowestFrequencySq ω2) (C : ℝ)
    (hC : ∀ r ∈ Ico 0 st.R, st.ρ r ≤ C) : -(16 * Real.pi / 3 * st.G * C) ≤ ω2 := by
  refine hω.2 ?_
  rintro x ⟨ξ, hξ, hm, rfl⟩
  exact star_quotient_lower st h C hC ξ hξ hm

end StiffnessLimit
