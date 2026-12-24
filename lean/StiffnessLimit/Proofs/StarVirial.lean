/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # The virial theorem of a star and Theorem 3.1 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma ae_eq_Ico_diff_Ioc (R : ℝ) (T : Finset ℝ) :
    (Ico (0 : ℝ) R \ (T : Set ℝ) : Set ℝ) =ᵐ[volume] Ioc 0 R := by
  have hfin : (({0, R} : Set ℝ) ∪ (T : Set ℝ)).Finite :=
    ((Set.finite_singleton R).insert 0).union T.finite_toSet
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({0, R} : Set ℝ) ∪ (T : Set ℝ) := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ∉ ({0, R} : Set ℝ) ∪ (T : Set ℝ)} = ({0, R} : Set ℝ) ∪ (T : Set ℝ) := by
      ext x; exact not_not
    rw [hset]
    exact hfin.measure_zero volume
  filter_upwards [hae] with x hx
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases hx with ⟨⟨hx0, hxR⟩, hxT⟩
  change (x ∈ Ico (0 : ℝ) R \ (T : Set ℝ)) = (x ∈ Ioc (0 : ℝ) R)
  apply propext
  constructor
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hx0), le_of_lt h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨le_of_lt h1, lt_of_le_of_ne h2 hxR⟩, hxT⟩

private lemma ae_Ioc_of_Ioo_diff {a b : ℝ} (T : Finset ℝ) {P : ℝ → Prop}
    (hP : ∀ x ∈ Ioo a b, x ∉ T → P x) :
    ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x := by
  have hfin : (({b} : Set ℝ) ∪ (T : Set ℝ)).Finite :=
    (Set.finite_singleton b).union T.finite_toSet
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({b} : Set ℝ) ∪ (T : Set ℝ) := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬x ∉ ({b} : Set ℝ) ∪ (T : Set ℝ)} = ({b} : Set ℝ) ∪ (T : Set ℝ) := by
      ext x; exact not_not
    rw [hset]
    exact hfin.measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hae] with x hx hxIoc
  simp only [mem_union, mem_singleton_iff, Finset.mem_coe, not_or] at hx
  exact hP x ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx.1⟩ hx.2

private lemma ae_Ioc_of_Ioo {a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ x ∈ Ioo a b, P x) :
    ∀ᵐ x ∂(volume.restrict (Ioc a b)), P x :=
  ae_Ioc_of_Ioo_diff ∅ fun x hx _ ↦ hP x hx

private lemma intervalIntegrable_of_ae_bound {f : ℝ → ℝ} {a b : ℝ} (C : ℝ) (hab : a ≤ b)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc a b)))
    (hb : ∀ᵐ x ∂(volume.restrict (Ioc a b)), ‖f x‖ ≤ C) :
    IntervalIntegrable f volume a b := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact ⟨(integrable_const C).mono' hf hb,
    by rw [Ioc_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty⟩

private lemma intervalIntegral_congr_ae_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ᵐ x ∂(volume.restrict (Ioc a b)), f x = g x) :
    ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_congr_ae h

private lemma intervalIntegral_mono_ae_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ x ∂(volume.restrict (Ioc a b)), f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_mono_ae hf.1 hg.1 h

private lemma intervalIntegrable_congr_ae_Ioc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b)
    (h : ∀ᵐ x ∂(volume.restrict (Ioc a b)), f x = g x) :
    IntervalIntegrable g volume a b :=
  ⟨hf.1.congr h, by rw [Ioc_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty⟩

private lemma continuousOn_intervalIntegrable_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : IntervalIntegrable f volume a b := by
  have hf' : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact hf
  exact hf'.intervalIntegrable

private lemma isLayered_aestronglyMeasurable {f : ℝ → ℝ} {R : ℝ} (hf : IsLayered f R) :
    AEStronglyMeasurable f (volume.restrict (Ioc 0 R)) := by
  rcases hf with ⟨_, _, T, hcont⟩
  have hmeas : MeasurableSet (Ico (0 : ℝ) R \ (T : Set ℝ)) :=
    measurableSet_Ico.diff T.finite_toSet.measurableSet
  have h1 : AEStronglyMeasurable f (volume.restrict (Ico 0 R \ (T : Set ℝ))) :=
    hcont.aestronglyMeasurable hmeas
  rw [Measure.restrict_congr_set (ae_eq_Ico_diff_Ioc R T)] at h1
  exact h1

private lemma deriv_fun_id (r : ℝ) : deriv (fun s : ℝ ↦ s) r = 1 :=
  (hasDerivAt_id r).deriv

private lemma hasDerivAt_cube (r : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * r ^ 2) r := by
  have hfun : (fun s : ℝ ↦ s ^ 3) = fun s : ℝ ↦ (s * s) * s := by ext s; ring
  have hval : (1 * r + r * 1) * r + r * r * 1 = 3 * r ^ 2 := by ring
  rw [hfun, ← hval]
  exact ((hasDerivAt_id r).mul (hasDerivAt_id r)).mul (hasDerivAt_id r)

private lemma deriv_sq_mul_self (r : ℝ) : deriv (fun s : ℝ ↦ s ^ 2 * s) r = 3 * r ^ 2 := by
  have hfun : (fun s : ℝ ↦ s ^ 2 * s) = fun s : ℝ ↦ s ^ 3 := by ext s; ring
  rw [hfun]
  exact (hasDerivAt_cube r).deriv

private lemma integral_eq_sub_of_hasDerivAt_off_finset {f f' : ℝ → ℝ} {a b : ℝ}
    (T : Finset ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, x ∉ T → HasDerivAt f (f' x) x)
    (hint : IntervalIntegrable f' volume a b) :
    ∫ x in a..b, f' x = f b - f a := by
  have hmain : ∀ (S : Finset ℝ) (a b : ℝ), a ≤ b → ContinuousOn f (Icc a b) →
      (∀ x ∈ Ioo a b, x ∉ S → HasDerivAt f (f' x) x) →
      IntervalIntegrable f' volume a b → ∫ x in a..b, f' x = f b - f a := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro a b hab hcont hderiv hint
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
        (fun x hx ↦ hderiv x hx (by simp)) hint
    · intro c s _ ih a b hab hcont hderiv hint
      by_cases hcb : a < c ∧ c < b
      · have hac : a ≤ c := hcb.1.le
        have hcb' : c ≤ b := hcb.2.le
        have hsub1 : uIcc a c ⊆ uIcc a b := by
          rw [uIcc_of_le hac, uIcc_of_le hab]
          exact Icc_subset_Icc_right hcb'
        have hsub2 : uIcc c b ⊆ uIcc a b := by
          rw [uIcc_of_le hcb', uIcc_of_le hab]
          exact Icc_subset_Icc_left hac
        have hint1 : IntervalIntegrable f' volume a c := hint.mono_set hsub1
        have hint2 : IntervalIntegrable f' volume c b := hint.mono_set hsub2
        have ih1 := ih a c hac (hcont.mono (Icc_subset_Icc_right hcb'))
          (fun x hx hxs ↦ hderiv x ⟨hx.1, lt_trans hx.2 hcb.2⟩ fun hmem ↦ by
            rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exact lt_irrefl x hx.2
            · exact hxs hmem) hint1
        have ih2 := ih c b hcb' (hcont.mono (Icc_subset_Icc_left hac))
          (fun x hx hxs ↦ hderiv x ⟨lt_trans hcb.1 hx.1, hx.2⟩ fun hmem ↦ by
            rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exact lt_irrefl x hx.1
            · exact hxs hmem) hint2
        have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        linarith
      · exact ih a b hab hcont
          (fun x hx hxs ↦ hderiv x hx fun hmem ↦ by
            rcases Finset.mem_insert.mp hmem with rfl | hmem
            · exact hcb hx
            · exact hxs hmem) hint
  exact hmain T a b hab hcont hderiv hint

private lemma massInside_lip_and_nonneg (st : Star) (h : st.IsEquilibrium) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ Icc 0 st.R, ∀ y ∈ Icc 0 st.R, x ≤ y →
        0 ≤ st.massInside y - st.massInside x ∧ st.massInside y - st.massInside x ≤ M * (y - x)) := by
  rcases h.density with ⟨⟨Cρ, hCρ⟩, hρ_pos, Tρ, hρ_cont⟩
  have hCρ_nonneg : 0 ≤ Cρ :=
    le_of_lt (lt_of_lt_of_le (hρ_pos 0 ⟨le_rfl, h.R_pos⟩) (hCρ 0 ⟨le_rfl, h.R_pos⟩))
  have hρ_meas : AEStronglyMeasurable st.ρ (volume.restrict (Ioc 0 st.R)) :=
    isLayered_aestronglyMeasurable ⟨⟨Cρ, hCρ⟩, hρ_pos, Tρ, hρ_cont⟩
  let g : ℝ → ℝ := fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s
  let M : ℝ := 4 * Real.pi * st.R ^ 2 * Cρ
  have hM_nonneg : 0 ≤ M := by dsimp only [M]; positivity
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 st.R)) :=
    ((continuous_const.mul (continuous_pow 2) : Continuous (fun s : ℝ ↦ 4 * Real.pi * s ^ 2)).aestronglyMeasurable).mul hρ_meas
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ st.R → IntervalIntegrable g volume a b := by
    intro a b ha hab hb
    have hsub : Ioc a b ⊆ Ioc 0 st.R := Ioc_subset_Ioc ha hb
    refine intervalIntegrable_of_ae_bound M hab
      (hg_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_
    refine ae_Ioc_of_Ioo fun s hs ↦ ?_
    have hs_mem : s ∈ Ico 0 st.R := ⟨le_trans ha hs.1.le, lt_of_lt_of_le hs.2 hb⟩
    have hρs_pos : 0 < st.ρ s := hρ_pos s hs_mem
    have hρs_le : st.ρ s ≤ Cρ := hCρ s hs_mem
    have hs_nonneg : 0 ≤ s := hs_mem.1
    have hs_le : s ≤ st.R := hs_mem.2.le
    have hgs_nonneg : 0 ≤ g s := by dsimp only [g]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hgs_nonneg]
    have hsq : s ^ 2 ≤ st.R ^ 2 := by nlinarith
    have hpi : 0 ≤ 4 * Real.pi := by positivity
    dsimp only [g, M]
    calc 4 * Real.pi * s ^ 2 * st.ρ s ≤ 4 * Real.pi * s ^ 2 * Cρ :=
          mul_le_mul_of_nonneg_left hρs_le (by positivity)
      _ ≤ 4 * Real.pi * st.R ^ 2 * Cρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hpi) hCρ_nonneg
  refine ⟨M, hM_nonneg, fun x hx y hy hxy ↦ ?_⟩
  have hadd : st.massInside x + ∫ s in x..y, g s = st.massInside y :=
    intervalIntegral.integral_add_adjacent_intervals
      (hg_int 0 x le_rfl hx.1 hx.2) (hg_int x y hx.1 hxy hy.2)
  have hdiff : st.massInside y - st.massInside x = ∫ s in x..y, g s := by linarith
  rw [hdiff]
  constructor
  · rw [intervalIntegral.integral_of_le hxy]
    refine integral_nonneg_of_ae (ae_Ioc_of_Ioo fun s hs ↦ ?_)
    have hs_mem : s ∈ Ico 0 st.R := ⟨le_trans hx.1 hs.1.le, lt_of_lt_of_le hs.2 hy.2⟩
    have hρs_pos : 0 < st.ρ s := hρ_pos s hs_mem
    dsimp only [g]; positivity
  · have hconst : ∫ _ in x..y, M = M * (y - x) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine intervalIntegral_mono_ae_Ioc hxy (hg_int x y hx.1 hxy hy.2)
      (continuous_const.intervalIntegrable x y) (ae_Ioc_of_Ioo fun s hs ↦ ?_)
    have hs_mem : s ∈ Ico 0 st.R := ⟨le_trans hx.1 hs.1.le, lt_of_lt_of_le hs.2 hy.2⟩
    have hρs_le : st.ρ s ≤ Cρ := hCρ s hs_mem
    have hs_nonneg : 0 ≤ s := hs_mem.1
    have hs_le : s ≤ st.R := hs_mem.2.le
    have hsq : s ^ 2 ≤ st.R ^ 2 := by nlinarith
    have hpi : 0 ≤ 4 * Real.pi := by positivity
    dsimp only [g, M]
    calc 4 * Real.pi * s ^ 2 * st.ρ s ≤ 4 * Real.pi * s ^ 2 * Cρ :=
          mul_le_mul_of_nonneg_left hρs_le (by positivity)
      _ ≤ 4 * Real.pi * st.R ^ 2 * Cρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hpi) hCρ_nonneg

private lemma massInside_continuousOn (st : Star) (h : st.IsEquilibrium) :
    ContinuousOn st.massInside (Icc 0 st.R) := by
  rcases massInside_lip_and_nonneg st h with ⟨M, hM, hlip⟩
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (M + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have habs : |st.massInside y - st.massInside x| ≤ M * |y - x| := by
    rcases le_total x y with hle | hle
    · have ⟨h1, h2⟩ := hlip x hx y hy hle
      rw [abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h2
    · have ⟨h1, h2⟩ := hlip y hy x hx hle
      rw [abs_sub_comm (st.massInside y), abs_sub_comm y,
        abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h2
  have h1 : 0 ≤ |y - x| := abs_nonneg _
  have h2 : M * |y - x| ≤ (M + 1) * |y - x| := by nlinarith
  have h3 : (M + 1) * |y - x| < (M + 1) * (ε / (M + 1)) :=
    mul_lt_mul_of_pos_left hxy (by linarith)
  have h4 : (M + 1) * (ε / (M + 1)) = ε := by
    have hM1 : M + 1 ≠ 0 := by linarith
    field_simp
  linarith

private lemma massInside_bounds (st : Star) (h : st.IsEquilibrium) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r ∈ Icc 0 st.R, 0 ≤ st.massInside r ∧ st.massInside r ≤ M := by
  rcases massInside_lip_and_nonneg st h with ⟨M, hM, hlip⟩
  have hm0 : st.massInside 0 = 0 := intervalIntegral.integral_same
  refine ⟨M * st.R, mul_nonneg hM h.R_pos.le, fun r hr ↦ ?_⟩
  have ⟨h1, h2⟩ := hlip 0 ⟨le_rfl, h.R_pos.le⟩ r hr hr.1
  simp only [hm0, sub_zero] at h1 h2
  exact ⟨h1, le_trans h2 (mul_le_mul_of_nonneg_left hr.2 hM)⟩

private lemma r3_deriv_P_eq_ae (st : Star) (h : st.IsEquilibrium) :
    ∀ᵐ r ∂(volume.restrict (Ioc 0 st.R)),
      r ^ 3 * deriv st.P r = -(st.G * st.massInside r * st.ρ r * r) := by
  rcases h.hydrostatic with ⟨T, hT⟩
  refine ae_Ioc_of_Ioo_diff T fun r hr hrT ↦ ?_
  have hP := hT r hr hrT
  rw [hP.deriv]
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  field_simp

private lemma r3_deriv_P_integrable (st : Star) (h : st.IsEquilibrium) :
    IntervalIntegrable (fun r ↦ r ^ 3 * deriv st.P r) volume 0 st.R := by
  rcases h.density with ⟨⟨Cρ, hCρ⟩, hρ_pos, Tρ, hρ_cont⟩
  have hCρ_nonneg : 0 ≤ Cρ :=
    le_of_lt (lt_of_lt_of_le (hρ_pos 0 ⟨le_rfl, h.R_pos⟩) (hCρ 0 ⟨le_rfl, h.R_pos⟩))
  have hρ_meas : AEStronglyMeasurable st.ρ (volume.restrict (Ioc 0 st.R)) :=
    isLayered_aestronglyMeasurable ⟨⟨Cρ, hCρ⟩, hρ_pos, Tρ, hρ_cont⟩
  have hm_meas : AEStronglyMeasurable st.massInside (volume.restrict (Ioc 0 st.R)) :=
    ((massInside_continuousOn st h).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  rcases massInside_bounds st h with ⟨M, hM, hm_bound⟩
  let g : ℝ → ℝ := fun r ↦ -(st.G * st.massInside r * st.ρ r * r)
  have hG_meas : AEStronglyMeasurable (fun _ : ℝ ↦ st.G) (volume.restrict (Ioc 0 st.R)) :=
    continuous_const.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioc 0 st.R)) :=
    (((hG_meas.mul hm_meas).mul hρ_meas).mul continuous_id.aestronglyMeasurable).neg
  have hg_int : IntervalIntegrable g volume 0 st.R := by
    refine intervalIntegrable_of_ae_bound (st.G * M * Cρ * st.R) h.R_pos.le hg_meas
      (ae_Ioc_of_Ioo fun r hr ↦ ?_)
    have hr_Ico : r ∈ Ico 0 st.R := ⟨hr.1.le, hr.2⟩
    have hr_Icc : r ∈ Icc 0 st.R := ⟨hr.1.le, hr.2.le⟩
    have hρ_le : st.ρ r ≤ Cρ := hCρ r hr_Ico
    have hρ_p : 0 < st.ρ r := hρ_pos r hr_Ico
    have hm_b := hm_bound r hr_Icc
    have hprod_nonneg : 0 ≤ st.G * st.massInside r * st.ρ r * r := by
      have hG := h.G_pos.le
      have hm0 := hm_b.1
      have hr0 := hr.1.le
      positivity
    dsimp only [g]
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    calc st.G * st.massInside r * st.ρ r * r
        ≤ st.G * M * st.ρ r * r := by
          have h1 : st.G * st.massInside r ≤ st.G * M :=
            mul_le_mul_of_nonneg_left hm_b.2 h.G_pos.le
          have h2 : st.G * st.massInside r * st.ρ r ≤ st.G * M * st.ρ r :=
            mul_le_mul_of_nonneg_right h1 hρ_p.le
          exact mul_le_mul_of_nonneg_right h2 hr.1.le
      _ ≤ st.G * M * Cρ * r := by
          have h1 : st.G * M * st.ρ r ≤ st.G * M * Cρ :=
            mul_le_mul_of_nonneg_left hρ_le (mul_nonneg h.G_pos.le hM)
          exact mul_le_mul_of_nonneg_right h1 hr.1.le
      _ ≤ st.G * M * Cρ * st.R :=
          mul_le_mul_of_nonneg_left hr.2.le (mul_nonneg (mul_nonneg h.G_pos.le hM) hCρ_nonneg)
  refine intervalIntegrable_congr_ae_Ioc h.R_pos.le hg_int ?_
  filter_upwards [r3_deriv_P_eq_ae st h] with r hr
  exact hr.symm

private lemma integral_r3_deriv_P (st : Star) (h : st.IsEquilibrium) :
    ∫ r in (0 : ℝ)..st.R, r ^ 3 * deriv st.P r = -3 * ∫ r in (0 : ℝ)..st.R, r ^ 2 * st.P r := by
  rcases h.hydrostatic with ⟨T, hT⟩
  have hf_cont : ContinuousOn (fun r : ℝ ↦ r ^ 3 * st.P r) (Icc 0 st.R) :=
    (continuous_pow 3).continuousOn.mul h.pressure_continuous
  have h1_int : IntervalIntegrable (fun r : ℝ ↦ 3 * r ^ 2 * st.P r) volume 0 st.R :=
    continuousOn_intervalIntegrable_Icc h.R_pos.le
      (((continuous_const.mul (continuous_pow 2) : Continuous (fun r : ℝ ↦ 3 * r ^ 2)).continuousOn).mul
        h.pressure_continuous)
  have h2_int : IntervalIntegrable (fun r : ℝ ↦ r ^ 3 * deriv st.P r) volume 0 st.R :=
    r3_deriv_P_integrable st h
  have hf_deriv : ∀ r ∈ Ioo 0 st.R, r ∉ T →
      HasDerivAt (fun s : ℝ ↦ s ^ 3 * st.P s) (3 * r ^ 2 * st.P r + r ^ 3 * deriv st.P r) r := by
    intro r hr hrT
    have hP := hT r hr hrT
    have hmul := (hasDerivAt_cube r).mul hP
    rwa [← hP.deriv] at hmul
  have hftc := integral_eq_sub_of_hasDerivAt_off_finset T h.R_pos.le hf_cont hf_deriv (h1_int.add h2_int)
  have hrhs : st.R ^ 3 * st.P st.R - (0 : ℝ) ^ 3 * st.P 0 = 0 := by rw [h.surface]; ring
  rw [hrhs, intervalIntegral.integral_add h1_int h2_int] at hftc
  have hpull : ∫ r in (0 : ℝ)..st.R, 3 * r ^ 2 * st.P r = 3 * ∫ r in (0 : ℝ)..st.R, r ^ 2 * st.P r := by
    have hfun : (fun r : ℝ ↦ 3 * r ^ 2 * st.P r) = fun r ↦ 3 * (r ^ 2 * st.P r) := by ext r; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  linarith

theorem prove_star_virial (st : Star) (h : st.IsEquilibrium) :
    3 * ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) = -st.gravitationalEnergy := by
  unfold Star.gravitationalEnergy
  rw [neg_neg]
  have h1 : (fun r : ℝ ↦ st.P r * (4 * Real.pi * r ^ 2)) = fun r ↦ (4 * Real.pi) * (r ^ 2 * st.P r) := by
    ext r; ring
  rw [h1, intervalIntegral.integral_const_mul]
  have h2 : 3 * (4 * Real.pi * ∫ r in (0 : ℝ)..st.R, r ^ 2 * st.P r) =
      -(4 * Real.pi) * (-3 * ∫ r in (0 : ℝ)..st.R, r ^ 2 * st.P r) := by ring
  rw [h2, ← integral_r3_deriv_P st h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_ae_Ioc h.R_pos.le ?_
  filter_upwards [r3_deriv_P_eq_ae st h,
    ae_Ioc_of_Ioo (a := (0 : ℝ)) (b := st.R) fun r hr ↦ hr.1] with r hr hrpos
  rw [hr]
  have hr0 : r ≠ 0 := ne_of_gt hrpos
  field_simp

theorem prove_thm_star (st : Star) (h : st.IsEquilibrium) (hstiff : ∀ r ∈ Ioo 0 st.R, st.B r ≤ 2 * st.P r - 2 / 9 * st.u r)
    (hu : ∀ r ∈ Ioo 0 st.R, st.u r ≤ 3 * st.P r) (ω2 : ℝ) (hω : st.IsLowestFrequencySq ω2) :
    ω2 ≤ 2 * |st.totalEnergy| / st.inertia ∧ st.totalEnergy ≤ 0 := by
  have hP_int : IntervalIntegrable (fun r : ℝ ↦ st.P r * r ^ 2) volume 0 st.R :=
    continuousOn_intervalIntegrable_Icc h.R_pos.le
      (h.pressure_continuous.mul (continuous_pow 2).continuousOn)
  have hP4_int : IntervalIntegrable (fun r : ℝ ↦ 3 * st.P r * (4 * Real.pi * r ^ 2)) volume 0 st.R := by
    have hfun : (fun r : ℝ ↦ 3 * st.P r * (4 * Real.pi * r ^ 2)) =
        fun r ↦ (12 * Real.pi) * (st.P r * r ^ 2) := by ext r; ring
    rw [hfun]
    exact hP_int.const_mul (12 * Real.pi)
  have hu4_int : IntervalIntegrable (fun r : ℝ ↦ st.u r * (4 * Real.pi * r ^ 2)) volume 0 st.R := by
    have hfun : (fun r : ℝ ↦ st.u r * (4 * Real.pi * r ^ 2)) =
        fun r ↦ (4 * Real.pi) * (st.u r * r ^ 2) := by ext r; ring
    rw [hfun]
    exact h.energy_integrable.const_mul (4 * Real.pi)
  have hvirial := prove_star_virial st h
  have htot_nonpos : st.totalEnergy ≤ 0 := by
    unfold Star.totalEnergy Star.internalEnergy
    have hgrav : st.gravitationalEnergy = -∫ r in (0 : ℝ)..st.R, 3 * st.P r * (4 * Real.pi * r ^ 2) := by
      have hfun : (fun r : ℝ ↦ 3 * st.P r * (4 * Real.pi * r ^ 2)) =
          fun r ↦ 3 * (st.P r * (4 * Real.pi * r ^ 2)) := by ext r; ring
      rw [hfun, intervalIntegral.integral_const_mul]
      linarith
    rw [hgrav]
    have hle : ∫ r in (0 : ℝ)..st.R, st.u r * (4 * Real.pi * r ^ 2) ≤
        ∫ r in (0 : ℝ)..st.R, 3 * st.P r * (4 * Real.pi * r ^ 2) := by
      refine intervalIntegral_mono_ae_Ioc h.R_pos.le hu4_int hP4_int (ae_Ioc_of_Ioo fun r hr ↦ ?_)
      exact mul_le_mul_of_nonneg_right (hu r hr) (by positivity)
    linarith
  have hdisp : st.IsDisplacement (fun r ↦ r) := by
    refine ⟨continuous_id.continuousOn, rfl, ⟨∅, fun r _ _ ↦ differentiableAt_id⟩, ?_⟩
    have hfun : (fun r : ℝ ↦ (r * deriv (fun s : ℝ ↦ s) r) ^ 2) = fun r : ℝ ↦ r ^ 2 := by
      ext r
      rw [deriv_fun_id r, mul_one]
    rw [hfun]
    exact (continuous_pow 2).intervalIntegrable 0 st.R
  have hmass_int : IntervalIntegrable (fun r : ℝ ↦ st.ρ r * r ^ 2 * r ^ 2) volume 0 st.R := by
    rcases h.density with ⟨⟨Cρ, hCρ⟩, hρ_pos, Tρ, hρ_cont⟩
    have hCρ_nonneg : 0 ≤ Cρ :=
      le_of_lt (lt_of_lt_of_le (hρ_pos 0 ⟨le_rfl, h.R_pos⟩) (hCρ 0 ⟨le_rfl, h.R_pos⟩))
    have hρ_meas := isLayered_aestronglyMeasurable ⟨⟨Cρ, hCρ⟩, hρ_pos, Tρ, hρ_cont⟩
    have hf_meas : AEStronglyMeasurable (fun r : ℝ ↦ st.ρ r * r ^ 2 * r ^ 2)
        (volume.restrict (Ioc 0 st.R)) :=
      (hρ_meas.mul (continuous_pow 2).aestronglyMeasurable).mul (continuous_pow 2).aestronglyMeasurable
    refine intervalIntegrable_of_ae_bound (Cρ * st.R ^ 2 * st.R ^ 2) h.R_pos.le hf_meas
      (ae_Ioc_of_Ioo fun r hr ↦ ?_)
    have hr_Ico : r ∈ Ico 0 st.R := ⟨hr.1.le, hr.2⟩
    have hρ_p : 0 < st.ρ r := hρ_pos r hr_Ico
    have hρ_le : st.ρ r ≤ Cρ := hCρ r hr_Ico
    have hnonneg : 0 ≤ st.ρ r * r ^ 2 * r ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hsq : r ^ 2 ≤ st.R ^ 2 := by nlinarith [hr.1, hr.2]
    calc st.ρ r * r ^ 2 * r ^ 2 ≤ Cρ * r ^ 2 * r ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ_le (sq_nonneg r)) (sq_nonneg r)
      _ ≤ Cρ * st.R ^ 2 * st.R ^ 2 := by
          have h1 : Cρ * r ^ 2 ≤ Cρ * st.R ^ 2 := mul_le_mul_of_nonneg_left hsq hCρ_nonneg
          have h2 : Cρ * r ^ 2 * r ^ 2 ≤ Cρ * st.R ^ 2 * r ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
          exact le_trans h2 (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hmass_pos : 0 < st.massForm (fun r ↦ r) := by
    unfold Star.massForm
    rw [intervalIntegral.integral_of_le h.R_pos.le]
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 st.R)] (fun r : ℝ ↦ st.ρ r * r ^ 2 * r ^ 2) :=
      ae_Ioc_of_Ioo fun r hr ↦ by
        have hρ_p : 0 < st.ρ r := h.density.2.1 r ⟨hr.1.le, hr.2⟩
        positivity
    rw [integral_pos_iff_support_of_nonneg_ae hnonneg hmass_int.1]
    have hsub : Ioo (0 : ℝ) st.R ⊆ Function.support (fun r : ℝ ↦ st.ρ r * r ^ 2 * r ^ 2) := by
      intro r hr
      simp only [Function.mem_support]
      have hρ_p : 0 < st.ρ r := h.density.2.1 r ⟨hr.1.le, hr.2⟩
      have hr0 : 0 < r := hr.1
      exact ne_of_gt (by positivity)
    calc (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) st.R) := by
          rw [Real.volume_Ioo]
          exact ENNReal.ofReal_pos.mpr (by linarith [h.R_pos])
      _ = volume (Ioo (0 : ℝ) st.R ∩ Ioc 0 st.R) := by
          rw [inter_eq_left.mpr Ioo_subset_Ioc_self]
      _ = (volume.restrict (Ioc 0 st.R)) (Ioo (0 : ℝ) st.R) := by
          rw [Measure.restrict_apply measurableSet_Ioo]
      _ ≤ (volume.restrict (Ioc 0 st.R)) (Function.support (fun r : ℝ ↦ st.ρ r * r ^ 2 * r ^ 2)) :=
          measure_mono hsub
  have hinertia_eq : st.inertia = (4 * Real.pi) * st.massForm (fun r ↦ r) := by
    unfold Star.inertia Star.massForm
    have hfun : (fun r : ℝ ↦ st.ρ r * r ^ 2 * (4 * Real.pi * r ^ 2)) =
        fun r ↦ (4 * Real.pi) * (st.ρ r * r ^ 2 * r ^ 2) := by ext r; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hB_int : IntervalIntegrable (fun r : ℝ ↦ st.B r * r ^ 2) volume 0 st.R := by
    rcases h.bulk with ⟨⟨CB, hCB⟩, hB_pos, TB, hB_cont⟩
    have hCB_nonneg : 0 ≤ CB :=
      le_of_lt (lt_of_lt_of_le (hB_pos 0 ⟨le_rfl, h.R_pos⟩) (hCB 0 ⟨le_rfl, h.R_pos⟩))
    have hB_meas := isLayered_aestronglyMeasurable ⟨⟨CB, hCB⟩, hB_pos, TB, hB_cont⟩
    refine intervalIntegrable_of_ae_bound (CB * st.R ^ 2) h.R_pos.le
      (hB_meas.mul (continuous_pow 2).aestronglyMeasurable) (ae_Ioc_of_Ioo fun r hr ↦ ?_)
    have hr_Ico : r ∈ Ico 0 st.R := ⟨hr.1.le, hr.2⟩
    have hB_p : 0 < st.B r := hB_pos r hr_Ico
    have hB_le : st.B r ≤ CB := hCB r hr_Ico
    have hnonneg : 0 ≤ st.B r * r ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have hsq : r ^ 2 ≤ st.R ^ 2 := by nlinarith [hr.1, hr.2]
    calc st.B r * r ^ 2 ≤ CB * r ^ 2 := mul_le_mul_of_nonneg_right hB_le (sq_nonneg r)
      _ ≤ CB * st.R ^ 2 := mul_le_mul_of_nonneg_left hsq hCB_nonneg
  have hstiff_eq : st.stiffnessForm (fun r ↦ r) =
      ∫ r in (0 : ℝ)..st.R, (9 * st.B r - 12 * st.P r) * r ^ 2 := by
    unfold Star.stiffnessForm
    have hstep1 : ∫ r in (0 : ℝ)..st.R,
        (st.B r / r ^ 2 * deriv (fun s ↦ s ^ 2 * s) r ^ 2 + 4 * r * deriv st.P r * r ^ 2 +
          4 / 3 * st.μ r * r ^ 2 * (deriv (fun s : ℝ ↦ s) r - r / r) ^ 2) =
        ∫ r in (0 : ℝ)..st.R, (9 * (st.B r * r ^ 2) + 4 * (r ^ 3 * deriv st.P r)) := by
      refine intervalIntegral_congr_ae_Ioc h.R_pos.le (ae_Ioc_of_Ioo fun r hr ↦ ?_)
      have hr0 : r ≠ 0 := ne_of_gt hr.1
      have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
      rw [deriv_sq_mul_self r, deriv_fun_id r, div_self hr0]
      have h1 : st.B r / r ^ 2 * (3 * r ^ 2) ^ 2 = 9 * (st.B r * r ^ 2) := by
        have hsq : (3 * r ^ 2) ^ 2 = r ^ 2 * (9 * r ^ 2) := by ring
        rw [hsq, ← mul_assoc, div_mul_cancel₀ _ hr2]
        ring
      rw [h1]
      ring
    rw [hstep1]
    have h9B_int : IntervalIntegrable (fun r : ℝ ↦ 9 * (st.B r * r ^ 2)) volume 0 st.R :=
      hB_int.const_mul 9
    have h4P'_int : IntervalIntegrable (fun r : ℝ ↦ 4 * (r ^ 3 * deriv st.P r)) volume 0 st.R :=
      (r3_deriv_P_integrable st h).const_mul 4
    rw [intervalIntegral.integral_add h9B_int h4P'_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_r3_deriv_P st h]
    have h12P_int : IntervalIntegrable (fun r : ℝ ↦ 12 * (st.P r * r ^ 2)) volume 0 st.R :=
      hP_int.const_mul 12
    have hfun_rhs : (fun r : ℝ ↦ (9 * st.B r - 12 * st.P r) * r ^ 2) =
        fun r ↦ 9 * (st.B r * r ^ 2) - 12 * (st.P r * r ^ 2) := by ext r; ring
    rw [hfun_rhs, intervalIntegral.integral_sub h9B_int h12P_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hcomm : (fun r : ℝ ↦ r ^ 2 * st.P r) = fun r ↦ st.P r * r ^ 2 := by ext r; ring
    rw [hcomm]
    ring
  have h9B12P_int : IntervalIntegrable (fun r : ℝ ↦ (9 * st.B r - 12 * st.P r) * r ^ 2) volume 0 st.R := by
    have hfun : (fun r : ℝ ↦ (9 * st.B r - 12 * st.P r) * r ^ 2) =
        fun r ↦ 9 * (st.B r * r ^ 2) - 12 * (st.P r * r ^ 2) := by ext r; ring
    rw [hfun]
    exact (hB_int.const_mul 9).sub (hP_int.const_mul 12)
  have h6P2u_int : IntervalIntegrable (fun r : ℝ ↦ (6 * st.P r - 2 * st.u r) * r ^ 2) volume 0 st.R := by
    have hfun : (fun r : ℝ ↦ (6 * st.P r - 2 * st.u r) * r ^ 2) =
        fun r ↦ 6 * (st.P r * r ^ 2) - 2 * (st.u r * r ^ 2) := by ext r; ring
    rw [hfun]
    exact (hP_int.const_mul 6).sub (h.energy_integrable.const_mul 2)
  have hstiff_le1 : st.stiffnessForm (fun r ↦ r) ≤
      ∫ r in (0 : ℝ)..st.R, (6 * st.P r - 2 * st.u r) * r ^ 2 := by
    rw [hstiff_eq]
    refine intervalIntegral_mono_ae_Ioc h.R_pos.le h9B12P_int h6P2u_int (ae_Ioc_of_Ioo fun r hr ↦ ?_)
    have hst : 9 * st.B r - 12 * st.P r ≤ 6 * st.P r - 2 * st.u r := by
      linarith [hstiff r hr]
    exact mul_le_mul_of_nonneg_right hst (sq_nonneg r)
  have hstiff_le2 : (4 * Real.pi) * st.stiffnessForm (fun r ↦ r) ≤ -2 * st.totalEnergy := by
    have hpi : 0 ≤ 4 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_left hstiff_le1 hpi
    have hrhs_eq : (4 * Real.pi) * ∫ r in (0 : ℝ)..st.R, (6 * st.P r - 2 * st.u r) * r ^ 2 =
        -2 * st.totalEnergy := by
      have hfun : (fun r : ℝ ↦ (6 * st.P r - 2 * st.u r) * r ^ 2) =
          fun r ↦ 6 * (st.P r * r ^ 2) - 2 * (st.u r * r ^ 2) := by ext r; ring
      rw [hfun, intervalIntegral.integral_sub (hP_int.const_mul 6) (h.energy_integrable.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hP_scale : ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) =
          (4 * Real.pi) * ∫ r in (0 : ℝ)..st.R, st.P r * r ^ 2 := by
        have hf : (fun r : ℝ ↦ st.P r * (4 * Real.pi * r ^ 2)) =
            fun r ↦ (4 * Real.pi) * (st.P r * r ^ 2) := by ext r; ring
        rw [hf, intervalIntegral.integral_const_mul]
      have hu_scale : st.internalEnergy = (4 * Real.pi) * ∫ r in (0 : ℝ)..st.R, st.u r * r ^ 2 := by
        unfold Star.internalEnergy
        have hf : (fun r : ℝ ↦ st.u r * (4 * Real.pi * r ^ 2)) =
            fun r ↦ (4 * Real.pi) * (st.u r * r ^ 2) := by ext r; ring
        rw [hf, intervalIntegral.integral_const_mul]
      calc (4 * Real.pi) * ((6 * ∫ r in (0 : ℝ)..st.R, st.P r * r ^ 2) -
            (2 * ∫ r in (0 : ℝ)..st.R, st.u r * r ^ 2))
          = 2 * (3 * ((4 * Real.pi) * ∫ r in (0 : ℝ)..st.R, st.P r * r ^ 2)) -
            2 * ((4 * Real.pi) * ∫ r in (0 : ℝ)..st.R, st.u r * r ^ 2) := by ring
        _ = 2 * (3 * ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2)) -
            2 * st.internalEnergy := by rw [← hP_scale, ← hu_scale]
        _ = 2 * (-st.gravitationalEnergy) - 2 * st.internalEnergy := by rw [hvirial]
        _ = -2 * st.totalEnergy := by unfold Star.totalEnergy; ring
    linarith
  have hπ : 0 < 4 * Real.pi := by positivity
  have hinertia_pos : 0 < st.inertia := by rw [hinertia_eq]; positivity
  have hω_le : ω2 ≤ st.stiffnessForm (fun r ↦ r) / st.massForm (fun r ↦ r) :=
    hω.1 ⟨fun r ↦ r, hdisp, ne_of_gt hmass_pos, rfl⟩
  have hbound : (4 * Real.pi) * st.stiffnessForm (fun r ↦ r) ≤ 2 * |st.totalEnergy| := by
    rw [abs_of_nonpos htot_nonpos]
    linarith
  have hω_bound : ω2 ≤ 2 * |st.totalEnergy| / st.inertia := by
    calc ω2 ≤ st.stiffnessForm (fun r ↦ r) / st.massForm (fun r ↦ r) := hω_le
      _ = ((4 * Real.pi) * st.stiffnessForm (fun r ↦ r)) /
          ((4 * Real.pi) * st.massForm (fun r ↦ r)) :=
          (mul_div_mul_left _ _ (ne_of_gt hπ)).symm
      _ = ((4 * Real.pi) * st.stiffnessForm (fun r ↦ r)) / st.inertia := by
          rw [← hinertia_eq]
      _ ≤ 2 * |st.totalEnergy| / st.inertia :=
          div_le_div_of_nonneg_right hbound hinertia_pos.le
  exact ⟨hω_bound, htot_nonpos⟩

end StiffnessLimit
