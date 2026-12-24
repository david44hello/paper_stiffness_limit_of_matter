/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StarVirial

/-! # Modes of a star, and the uniform sphere -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-- A property that holds in the open interval off a finite set holds almost everywhere. -/
private lemma sm_ae {R : ℝ} (T : Finset ℝ) {p : ℝ → Prop} (hp : ∀ x ∈ Ioo 0 R, x ∉ T → p x) :
    ∀ᵐ x ∂(volume.restrict (Ioc 0 R)), p x := by
  have hT : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ((insert R T : Finset ℝ) : Set ℝ) :=
    (insert R T).finite_toSet.countable.ae_notMem volume
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hT] with x hx hxI
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, not_or] at hx
  exact hp x ⟨hxI.1, lt_of_le_of_ne hxI.2 hx.1⟩ hx.2

private lemma sm_integral_congr {R : ℝ} (hR : 0 ≤ R) (T : Finset ℝ) {f g : ℝ → ℝ}
    (hp : ∀ x ∈ Ioo 0 R, x ∉ T → f x = g x) : ∫ x in (0 : ℝ)..R, f x = ∫ x in (0 : ℝ)..R, g x := by
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
  exact integral_congr_ae (sm_ae T hp)

private lemma sm_layered_meas {f : ℝ → ℝ} {R : ℝ} (hf : IsLayered f R) :
    AEStronglyMeasurable f (volume.restrict (Ioc 0 R)) := by
  obtain ⟨_, _, T, hcont⟩ := hf
  have hmeas : MeasurableSet (Ico (0 : ℝ) R \ (T : Set ℝ)) := measurableSet_Ico.diff T.finite_toSet.measurableSet
  have h1 : AEStronglyMeasurable f (volume.restrict (Ico 0 R \ (T : Set ℝ))) := hcont.aestronglyMeasurable hmeas
  have h2 : ∀ᵐ x ∂(volume.restrict (Ioc 0 R)), x ∈ Ico (0 : ℝ) R \ (T : Set ℝ) :=
    sm_ae T fun x hx hxT ↦ ⟨⟨hx.1.le, hx.2⟩, by simpa using hxT⟩
  have h3 : volume.restrict (Ioc 0 R) ≤ volume.restrict (Ico (0 : ℝ) R \ (T : Set ℝ)) := by
    refine Measure.restrict_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioc] at h2
    exact h2
  exact h1.mono_measure h3

private lemma sm_layered_bdd {f : ℝ → ℝ} {R : ℝ} (hf : IsLayered f R) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ Ico 0 R, |f x| ≤ C := by
  obtain ⟨⟨C, hC⟩, hpos, _⟩ := hf
  exact ⟨|C|, abs_nonneg C, fun x hx ↦ by
    rw [abs_of_pos (hpos x hx)]; exact (hC x hx).trans (le_abs_self C)⟩

private lemma sm_bdd_mul {b g : ℝ → ℝ} {R C : ℝ} (hR : 0 ≤ R)
    (hb : AEStronglyMeasurable b (volume.restrict (Ioc 0 R)))
    (hC : ∀ᵐ x ∂(volume.restrict (Ioc 0 R)), |b x| ≤ C) (hg : IntervalIntegrable g volume 0 R) :
    IntervalIntegrable (fun x ↦ b x * g x) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR] at hg ⊢
  exact Integrable.bdd_mul hg hb hC

/-- The quadratic forms `∫ B (a ξ + b r ξ')²` are finite. -/
private lemma sm_quad_int {st : Star} (h : st.IsEquilibrium) {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) (a b : ℝ) :
    IntervalIntegrable (fun r ↦ st.B r * (a * ξ r + b * (r * deriv ξ r)) ^ 2) volume 0 st.R := by
  obtain ⟨hc, -, -, hi⟩ := hξ
  obtain ⟨C, -, hC⟩ := sm_layered_bdd h.bulk
  refine sm_bdd_mul h.R_pos.le (sm_layered_meas h.bulk) (sm_ae ∅ fun x hx _ ↦ hC x ⟨hx.1.le, hx.2⟩) ?_
  have hξm : AEStronglyMeasurable ξ (volume.restrict (Ioc 0 st.R)) :=
    (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hdm : AEStronglyMeasurable (fun r ↦ r * deriv ξ r) (volume.restrict (Ioc 0 st.R)) :=
    (measurable_id.mul (measurable_deriv ξ)).aestronglyMeasurable
  have h1 : IntervalIntegrable (fun r ↦ ξ r ^ 2) volume 0 st.R :=
    ContinuousOn.intervalIntegrable_of_Icc h.R_pos.le (hc.pow 2)
  have h2 : IntervalIntegrable (fun r ↦ 2 * a ^ 2 * ξ r ^ 2 + 2 * b ^ 2 * (r * deriv ξ r) ^ 2) volume 0 st.R :=
    (h1.const_mul _).add (hi.const_mul _)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h.R_pos.le] at h2 ⊢
  refine Integrable.mono' h2 (((hξm.const_mul a).add (hdm.const_mul b)).pow 2) (ae_of_all _ fun r ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (a * ξ r - b * (r * deriv ξ r))]

private lemma sm_mass_int {st : Star} (h : st.IsEquilibrium) {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) :
    IntervalIntegrable (fun r ↦ st.ρ r * (ξ r ^ 2 * r ^ 2)) volume 0 st.R := by
  obtain ⟨C, -, hC⟩ := sm_layered_bdd h.density
  exact sm_bdd_mul h.R_pos.le (sm_layered_meas h.density) (sm_ae ∅ fun x hx _ ↦ hC x ⟨hx.1.le, hx.2⟩)
    (ContinuousOn.intervalIntegrable_of_Icc h.R_pos.le ((hξ.1.pow 2).mul (continuous_pow 2).continuousOn))

/-- `r P'` is bounded, since the mass inside `r` is at most a constant times `r`. -/
private lemma sm_rP_bdd {st : Star} (h : st.IsEquilibrium) :
    ∃ C, ∀ᵐ r ∂(volume.restrict (Ioc 0 st.R)), |r * deriv st.P r| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := sm_layered_bdd h.density
  obtain ⟨T, hT⟩ := h.hydrostatic
  have hpi := Real.pi_pos
  have hG := h.G_pos
  have hR := h.R_pos
  refine ⟨st.G * (4 * Real.pi * st.R ^ 2 * C) * C, sm_ae T fun r hr hrT ↦ ?_⟩
  have hm : |st.massInside r| ≤ 4 * Real.pi * st.R ^ 2 * C * r := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := r)
      (f := fun s ↦ 4 * Real.pi * s ^ 2 * st.ρ s) (C := 4 * Real.pi * st.R ^ 2 * C) (fun s hs ↦ by
        rw [uIoc_of_le hr.1.le] at hs
        have hsR : s < st.R := lt_of_le_of_lt hs.2 hr.2
        have h2 := hC s ⟨hs.1.le, hsR⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi * s ^ 2)]
        have h3 : s ^ 2 ≤ st.R ^ 2 := pow_le_pow_left₀ hs.1.le hsR.le 2
        gcongr)
    rw [sub_zero, abs_of_pos hr.1] at h1
    exact h1
  have hρ := hC r ⟨hr.1.le, hr.2⟩
  have hr0 : 0 < r := hr.1
  rw [(hT r hr hrT).deriv]
  have h4 : r * -(st.G * st.massInside r * st.ρ r / r ^ 2) = -(st.G * (st.massInside r / r) * st.ρ r) := by
    field_simp
  have h5 : |st.massInside r / r| ≤ 4 * Real.pi * st.R ^ 2 * C := by
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    exact hm
  rw [h4, abs_neg, abs_mul, abs_mul, abs_of_pos hG]
  gcongr

private lemma sm_grav_int {st : Star} (h : st.IsEquilibrium) {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) :
    IntervalIntegrable (fun r ↦ r * deriv st.P r * (4 * ξ r ^ 2)) volume 0 st.R := by
  obtain ⟨C, hC⟩ := sm_rP_bdd h
  exact sm_bdd_mul h.R_pos.le (measurable_id.mul (measurable_deriv st.P)).aestronglyMeasurable hC
    (ContinuousOn.intervalIntegrable_of_Icc h.R_pos.le (continuousOn_const.mul (hξ.1.pow 2)))

private lemma sm_hasDerivAt_sq_mul {ξ : ℝ → ℝ} {r : ℝ} (hd : DifferentiableAt ℝ ξ r) :
    HasDerivAt (fun s ↦ s ^ 2 * ξ s) (2 * r * ξ r + r ^ 2 * deriv ξ r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  exact h1.mul hd.hasDerivAt

private lemma sm_form {st : Star} (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0)
    {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) :
    st.stiffnessForm ξ =
      ∫ r in (0 : ℝ)..st.R, (st.B r * (2 * ξ r + 1 * (r * deriv ξ r)) ^ 2 + r * deriv st.P r * (4 * ξ r ^ 2)) := by
  obtain ⟨T, hT⟩ := hξ.2.2.1
  unfold Star.stiffnessForm
  refine sm_integral_congr h.R_pos.le T fun r hr hrT ↦ ?_
  have hr0 : r ≠ 0 := hr.1.ne'
  rw [(sm_hasDerivAt_sq_mul (hT r hr hrT)).deriv, hfluid r hr]
  field_simp
  ring

/-- Partial integration: if `f` vanishes at the centre and at the surface, and `f'` is the integrand of the form minus `ω2` times the one of
the mass minus `B (a ξ + b r ξ')²`, then the form minus `ω2` times the mass is `∫ B (a ξ + b r ξ')²`. -/
private lemma sm_key {st : Star} (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0)
    {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) (ω2 a b : ℝ) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 st.R))
    (hf0 : f 0 = 0) (hfR : f st.R = 0) (T : Finset ℝ)
    (hd : ∀ r ∈ Ioo 0 st.R, r ∉ T → HasDerivAt f
      (st.B r * (2 * ξ r + 1 * (r * deriv ξ r)) ^ 2 + r * deriv st.P r * (4 * ξ r ^ 2)
        - ω2 * (st.ρ r * (ξ r ^ 2 * r ^ 2)) - st.B r * (a * ξ r + b * (r * deriv ξ r)) ^ 2) r) :
    st.stiffnessForm ξ - ω2 * st.massForm ξ = ∫ r in (0 : ℝ)..st.R, st.B r * (a * ξ r + b * (r * deriv ξ r)) ^ 2 := by
  have i1 := (sm_quad_int h hξ 2 1).add (sm_grav_int h hξ)
  have i2 := (sm_mass_int h hξ).const_mul ω2
  have i3 := sm_quad_int h hξ a b
  have hm : st.massForm ξ = ∫ r in (0 : ℝ)..st.R, st.ρ r * (ξ r ^ 2 * r ^ 2) := by
    unfold Star.massForm
    simp only [mul_assoc]
  have key := integral_eq_of_hasDerivAt_off_countable_of_le f _ h.R_pos.le T.countable_toSet hf
    (fun r hr ↦ hd r hr.1 (by simpa using hr.2)) ((i1.sub i2).sub i3)
  rw [hf0, hfR, sub_zero, intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, ← hm, ← sm_form h hfluid hξ] at key
  linarith

private lemma sm_mode_eq {st : Star} (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) {ω2 : ℝ} {ξ : ℝ → ℝ}
    (hξ : st.IsMode ω2 ξ) : st.stiffnessForm ξ - ω2 * st.massForm ξ = 0 := by
  obtain ⟨hdis, -, Q, hQc, hQR, T, hT⟩ := hξ
  obtain ⟨T', hT'⟩ := hdis.2.2.1
  classical
  have key := sm_key h hfluid hdis ω2 0 0 (fun r ↦ Q r * (r ^ 2 * ξ r))
    (hQc.mul ((continuous_pow 2).continuousOn.mul hdis.1)) (by simp) (by simp [hQR]) (T ∪ T') (fun r hr hrT ↦ by
      rw [Finset.mem_union, not_or] at hrT
      have hξd := sm_hasDerivAt_sq_mul (hT' r hr hrT.2)
      obtain ⟨hQ, hQd⟩ := hT r hr hrT.1
      have hr0 : r ≠ 0 := hr.1.ne'
      have h1 := hQd.mul hξd
      rw [hQ, hξd.deriv] at h1
      refine h1.congr_deriv ?_
      field_simp
      ring)
  simpa using key

theorem prove_star_mode (st : Star) (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) (ω2 : ℝ) (ξ : ℝ → ℝ) (hξ : st.IsMode ω2 ξ) :
    ω2 = st.stiffnessForm ξ / st.massForm ξ := by
  rw [eq_div_iff hξ.2.1]
  linarith [sm_mode_eq h hfluid hξ]

/-- The pressure of the uniform sphere. -/
private lemma sm_uniform_P {st : Star} (h : st.IsEquilibrium) {ρ₀ : ℝ} (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀) :
    ∀ r ∈ Icc 0 st.R, st.P r = 2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (st.R ^ 2 - r ^ 2) := by
  obtain ⟨T, hT⟩ := h.hydrostatic
  have hm : ∀ r ∈ Icc 0 st.R, st.massInside r = 4 * Real.pi / 3 * ρ₀ * r ^ 3 := by
    intro r hr
    have h1 : st.massInside r = ∫ s in (0 : ℝ)..r, 4 * Real.pi * ρ₀ * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hr.1] at hs
      simp only [hρ s ⟨hs.1, hs.2.trans hr.2⟩]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  intro r hr
  have key := integral_eq_of_hasDerivAt_off_countable_of_le st.P
    (fun s ↦ 2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (-2) * s ^ 1) hr.2 T.countable_toSet
    (h.pressure_continuous.mono (Icc_subset_Icc_left hr.1)) (fun s hs ↦ by
      have hs0 : 0 < s := lt_of_le_of_lt hr.1 hs.1.1
      have hsI : s ∈ Icc 0 st.R := ⟨hs0.le, hs.1.2.le⟩
      have h1 := hT s ⟨hs0, hs.1.2⟩ (by simpa using hs.2)
      rw [hm s hsI, hρ s hsI] at h1
      refine h1.congr_deriv ?_
      have hs0' : s ≠ 0 := hs0.ne'
      field_simp
      ring) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul, integral_pow, h.surface] at key
  norm_num at key
  linarith

private lemma sm_uniform_dP {st : Star} (h : st.IsEquilibrium) {ρ₀ : ℝ} (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀) :
    ∀ r ∈ Ioo 0 st.R, HasDerivAt st.P (-(4 * Real.pi / 3 * st.G * ρ₀ * ρ₀ * r)) r := by
  intro r hr
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
  have h2 := (h1.const_sub (st.R ^ 2)).const_mul (2 * Real.pi / 3 * st.G * ρ₀ ^ 2)
  have h3 : st.P =ᶠ[𝓝 r] fun s ↦ 2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (st.R ^ 2 - s ^ 2) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
    exact sm_uniform_P h hρ s ⟨hs.1.le, hs.2.le⟩
  exact (h2.congr_of_eventuallyEq h3).congr_deriv (by ring)

private lemma sm_uniform_pos {st : Star} (h : st.IsEquilibrium) {ρ₀ : ℝ} (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀) : 0 < ρ₀ := by
  have h1 := h.density.2.1 0 ⟨le_rfl, h.R_pos⟩
  rwa [hρ 0 ⟨le_rfl, h.R_pos.le⟩] at h1

private lemma sm_id_displacement (st : Star) : st.IsDisplacement (fun r ↦ r) := by
  refine ⟨continuousOn_id, rfl, ⟨∅, fun r _ _ ↦ differentiableAt_id⟩, ?_⟩
  simp only [deriv_id'', mul_one]
  exact (continuous_pow 2).intervalIntegrable _ _

private lemma sm_uniform_mode {st : Star} (h : st.IsEquilibrium) {ρ₀ : ℝ} (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀)
    (hB : ∀ r ∈ Ico 0 st.R, st.B r = 5 / 3 * st.P r) : st.IsMode (4 * Real.pi / 3 * st.G * ρ₀) (fun r ↦ r) := by
  have hρ0 := sm_uniform_pos h hρ
  have hR := h.R_pos
  refine ⟨sm_id_displacement st, ?_, fun r ↦ 5 * st.P r, continuousOn_const.mul h.pressure_continuous, by simp [h.surface], ∅,
    fun r hr _ ↦ ⟨?_, ?_⟩⟩
  · have h1 : st.massForm (fun r ↦ r) = ∫ r in (0 : ℝ)..st.R, ρ₀ * r ^ 4 := by
      unfold Star.massForm
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR.le] at hs
      simp only [hρ s hs]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    exact ⟨hρ0.ne', hR.ne'⟩
  · have hr0 : r ≠ 0 := hr.1.ne'
    have hd := (sm_hasDerivAt_sq_mul (ξ := fun s ↦ s) (r := r) differentiableAt_id).deriv
    simp only [deriv_id''] at hd
    simp only [hd, hB r ⟨hr.1.le, hr.2⟩]
    field_simp
    ring
  · have hr0 : r ≠ 0 := hr.1.ne'
    have hP := sm_uniform_dP h hρ r hr
    refine (hP.const_mul 5).congr_deriv ?_
    rw [hP.deriv, hρ r ⟨hr.1.le, hr.2.le⟩]
    field_simp
    ring

private lemma sm_uniform_lower {st : Star} (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0)
    {ρ₀ : ℝ} (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀) (hB : ∀ r ∈ Ico 0 st.R, st.B r = 5 / 3 * st.P r)
    {ξ : ℝ → ℝ} (hξ : st.IsDisplacement ξ) :
    4 * Real.pi / 3 * st.G * ρ₀ * st.massForm ξ ≤ st.stiffnessForm ξ := by
  obtain ⟨T, hT⟩ := hξ.2.2.1
  have key := sm_key h hfluid hξ (4 * Real.pi / 3 * st.G * ρ₀) (-1) 1 (fun r ↦ 5 * st.P r * (r * ξ r ^ 2))
    ((continuousOn_const.mul h.pressure_continuous).mul (continuousOn_id.mul (hξ.1.pow 2))) (by simp) (by simp [h.surface]) T
    (fun r hr hrT ↦ by
      have hP := sm_uniform_dP h hρ r hr
      have h1 := (hP.const_mul 5).mul ((hasDerivAt_id r).mul ((hT r hr hrT).hasDerivAt.pow 2))
      refine h1.congr_deriv ?_
      rw [hP.deriv, hρ r ⟨hr.1.le, hr.2.le⟩, hB r ⟨hr.1.le, hr.2⟩]
      simp only [id, Pi.pow_apply, Pi.mul_apply]
      push_cast
      ring)
  have hnn : 0 ≤ ∫ r in (0 : ℝ)..st.R, st.B r * (-1 * ξ r + 1 * (r * deriv ξ r)) ^ 2 := by
    rw [intervalIntegral.integral_of_le h.R_pos.le]
    exact integral_nonneg_of_ae (sm_ae ∅ fun r hr _ ↦ mul_nonneg (h.bulk.2.1 r ⟨hr.1.le, hr.2⟩).le (sq_nonneg _))
  linarith

private lemma sm_mass_nonneg {st : Star} (h : st.IsEquilibrium) (ξ : ℝ → ℝ) : 0 ≤ st.massForm ξ := by
  unfold Star.massForm
  rw [intervalIntegral.integral_of_le h.R_pos.le]
  refine integral_nonneg_of_ae (sm_ae ∅ fun r hr _ ↦ ?_)
  have h1 := (h.density.2.1 r ⟨hr.1.le, hr.2⟩).le
  change 0 ≤ st.ρ r * ξ r ^ 2 * r ^ 2
  positivity

/-- The value of the frequency by the virial theorem. -/
private lemma sm_uniform_value {st : Star} (h : st.IsEquilibrium) {ρ₀ : ℝ} (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀)
    (hu : ∀ r ∈ Icc 0 st.R, st.u r = 3 / 2 * st.P r) :
    4 * Real.pi / 3 * st.G * ρ₀ = 2 * |st.totalEnergy| / st.inertia := by
  have hρ0 := sm_uniform_pos h hρ
  have hR := h.R_pos
  have hG := h.G_pos
  have hpi := Real.pi_pos
  have hvir := prove_star_virial st h
  have hint : st.internalEnergy = 3 / 2 * ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) := by
    unfold Star.internalEnergy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hR.le] at hs
    simp only [hu s hs]
    ring
  have hJ : ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) =
      2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (4 * Real.pi) * (2 / 15 * st.R ^ 5) := by
    have h1 : ∫ r in (0 : ℝ)..st.R, st.P r * (4 * Real.pi * r ^ 2) =
        ∫ r in (0 : ℝ)..st.R, (2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (4 * Real.pi) * st.R ^ 2 * r ^ 2 -
          2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (4 * Real.pi) * r ^ 4) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR.le] at hs
      simp only [sm_uniform_P h hρ s hs]
      ring
    rw [h1, intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_pow, integral_pow]
    norm_num
    ring
  have hI : st.inertia = ρ₀ * (4 * Real.pi) * (st.R ^ 5 / 5) := by
    have h1 : st.inertia = ∫ r in (0 : ℝ)..st.R, ρ₀ * (4 * Real.pi) * r ^ 4 := by
      unfold Star.inertia
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hR.le] at hs
      simp only [hρ s hs]
      ring
    rw [h1, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hE : st.totalEnergy = -(3 / 2 * (2 * Real.pi / 3 * st.G * ρ₀ ^ 2 * (4 * Real.pi) * (2 / 15 * st.R ^ 5))) := by
    unfold Star.totalEnergy
    rw [hint, ← hJ]
    linarith
  rw [hE, abs_neg, abs_of_pos (by positivity), hI]
  field_simp
  ring

theorem prove_star_uniform (st : Star) (h : st.IsEquilibrium) (hfluid : ∀ r ∈ Ioo 0 st.R, st.μ r = 0) (ρ₀ : ℝ) (hρ : ∀ r ∈ Icc 0 st.R, st.ρ r = ρ₀)
    (hu : ∀ r ∈ Icc 0 st.R, st.u r = 3 / 2 * st.P r) (hB : ∀ r ∈ Ico 0 st.R, st.B r = 5 / 3 * st.P r) :
    st.IsMode (4 * Real.pi / 3 * st.G * ρ₀) (fun r ↦ r) ∧ st.IsLowestFrequencySq (4 * Real.pi / 3 * st.G * ρ₀) ∧
      4 * Real.pi / 3 * st.G * ρ₀ = 2 * |st.totalEnergy| / st.inertia := by
  have hmode := sm_uniform_mode h hρ hB
  refine ⟨hmode, ⟨?_, fun x hx ↦ hx ⟨_, hmode.1, hmode.2.1, prove_star_mode st h hfluid _ _ hmode⟩⟩, sm_uniform_value h hρ hu⟩
  rintro x ⟨ξ, hξ, hm, rfl⟩
  rw [le_div_iff₀ (lt_of_le_of_ne (sm_mass_nonneg h ξ) (Ne.symm hm))]
  exact sm_uniform_lower h hfluid hρ hB hξ


end StiffnessLimit
