/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Stiff

/-! # The isothermal modulus -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

theorem prove_cor_stiff_isothermal (f : ℝ → ℝ → ℝ) (s : ℝ) (hE : ObeysLaw (bulkEnergy f s))
    (hfin : ∀ v, 0 < v → BddAbove {e | ∃ T : ℝ, 0 < T ∧ e = f T v + T * s}) (T₀ V : ℝ) (hT : 0 < T₀) (hV : 0 < V)
    (heq : bulkEnergy f s V = f T₀ V + T₀ * s) (h2 : TwiceDiffAt (bulkEnergy f s) V) (hf : TwiceDiffAt (f T₀) V) :
    pressure (f T₀) V = pressure (bulkEnergy f s) V ∧ bulkModulus (f T₀) V ≤ bulkModulus (bulkEnergy f s) V ∧
      bulkModulus (f T₀) V ≤ 2 * pressure (f T₀) V - 2 / 9 * (bulkEnergy f s V / V) := by
  let g : ℝ → ℝ := fun W ↦ bulkEnergy f s W - f T₀ W
  have hmin : IsLocalMin g V := by
    show ∀ᶠ W in 𝓝 V, g V ≤ g W
    filter_upwards [Ioi_mem_nhds hV] with W hW
    have hle : f T₀ W + T₀ * s ≤ bulkEnergy f s W := le_csSup (hfin W hW) ⟨T₀, hT, rfl⟩
    change bulkEnergy f s V - f T₀ V ≤ bulkEnergy f s W - f T₀ W
    linarith
  have hderiv0 : deriv g V = 0 := hmin.deriv_eq_zero
  have hg_hasDeriv : HasDerivAt g (deriv (bulkEnergy f s) V - deriv (f T₀) V) V :=
    h2.1.self_of_nhds.hasDerivAt.sub hf.1.self_of_nhds.hasDerivAt
  have hderiv_eq : deriv (bulkEnergy f s) V = deriv (f T₀) V := by
    have hsub : deriv (bulkEnergy f s) V - deriv (f T₀) V = 0 := hg_hasDeriv.deriv.symm.trans hderiv0
    linarith
  have hP : pressure (f T₀) V = pressure (bulkEnergy f s) V := by
    simp only [pressure, hderiv_eq]
  have hg_diff_nhds : ∀ᶠ W in 𝓝 V, DifferentiableAt ℝ g W := by
    filter_upwards [h2.1, hf.1] with W hW1 hW2
    exact hW1.sub hW2
  have hdg_eq : deriv g =ᶠ[𝓝 V] fun W ↦ deriv (bulkEnergy f s) W - deriv (f T₀) W := by
    filter_upwards [h2.1, hf.1] with W hW1 hW2
    exact (hW1.hasDerivAt.sub hW2.hasDerivAt).deriv
  have hdg_hasDeriv : HasDerivAt (deriv g) (deriv (deriv (bulkEnergy f s)) V - deriv (deriv (f T₀)) V) V :=
    (h2.2.hasDerivAt.sub hf.2.hasDerivAt).congr_of_eventuallyEq hdg_eq
  have hd2_nonneg : 0 ≤ deriv (deriv (bulkEnergy f s)) V - deriv (deriv (f T₀)) V := by
    refine le_of_not_gt fun hlt ↦ ?_
    have hsl : ∀ᶠ W in 𝓝 V, W ≠ V → slope (deriv g) V W < 0 :=
      eventually_nhdsWithin_iff.mp ((hasDerivAt_iff_tendsto_slope.mp hdg_hasDeriv).eventually (Iio_mem_nhds hlt))
    have hmin' : ∀ᶠ W in 𝓝 V, g V ≤ g W := hmin
    have hall : {W | g V ≤ g W ∧ DifferentiableAt ℝ g W ∧ (W ≠ V → slope (deriv g) V W < 0)} ∈ 𝓝 V := by
      show ∀ᶠ W in 𝓝 V, g V ≤ g W ∧ DifferentiableAt ℝ g W ∧ (W ≠ V → slope (deriv g) V W < 0)
      filter_upwards [hmin', hg_diff_nhds, hsl] with W h1 h2' h3
      exact ⟨h1, h2', h3⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hall
    have hball' : ∀ x ∈ Metric.ball V δ,
        g V ≤ g x ∧ DifferentiableAt ℝ g x ∧ (x ≠ V → slope (deriv g) V x < 0) :=
      fun x hx ↦ hball hx
    have hmem : ∀ x ∈ Icc V (V + δ / 2), x ∈ Metric.ball V δ := by
      intro x hx
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2]
    have hcont : ContinuousOn g (Icc V (V + δ / 2)) := fun x hx ↦
      (hball' x (hmem x hx)).2.1.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ g (Ioo V (V + δ / 2)) := fun x hx ↦
      (hball' x (hmem x ⟨hx.1.le, hx.2.le⟩)).2.1.differentiableWithinAt
    have hVW : V < V + δ / 2 := by linarith
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hVW hcont hdiff
    have hc_slope : slope (deriv g) V c < 0 :=
      (hball' c (hmem c ⟨hc.1.le, hc.2.le⟩)).2.2 hc.1.ne'
    rw [slope_def_field, hderiv0, sub_zero] at hc_slope
    have hW_ge : g V ≤ g (V + δ / 2) := (hball' (V + δ / 2) (hmem (V + δ / 2) ⟨hVW.le, le_rfl⟩)).1
    have hq_nonneg : 0 ≤ deriv g c := by
      rw [hce]
      exact div_nonneg (sub_nonneg.mpr hW_ge) (sub_pos.mpr hVW).le
    have hslope_nonneg : 0 ≤ deriv g c / (c - V) :=
      div_nonneg hq_nonneg (sub_pos.mpr hc.1).le
    linarith
  have hB_eq : ∀ E : ℝ → ℝ, DifferentiableAt ℝ (deriv E) V → bulkModulus E V = V * deriv (deriv E) V := by
    intro E hE2
    have hdp : HasDerivAt (pressure E) (-deriv (deriv E) V) V := hE2.hasDerivAt.neg
    rw [bulkModulus, hdp.deriv]
    ring
  have hB : bulkModulus (f T₀) V ≤ bulkModulus (bulkEnergy f s) V := by
    rw [hB_eq (f T₀) hf.2, hB_eq (bulkEnergy f s) h2.2]
    exact mul_le_mul_of_nonneg_left (by linarith) hV.le
  refine ⟨hP, hB, ?_⟩
  rw [hP]
  exact le_trans hB (prove_cor_stiff (bulkEnergy f s) hE V hV h2).1

end StiffnessLimit
