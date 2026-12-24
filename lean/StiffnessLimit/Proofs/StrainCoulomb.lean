/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainBasic

/-! # The Coulomb energy of a strained state -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma sc_apply_inverse (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (y : E3) : F (F.inverse y) = y := by
  have h := ContinuousLinearMap.inverse_equiv (F.toContinuousLinearEquivOfDetNeZero hF)
  rw [F.coe_toContinuousLinearEquivOfDetNeZero hF] at h
  rw [h, ContinuousLinearEquiv.coe_coe]
  exact (F.toContinuousLinearEquivOfDetNeZero_apply hF _).symm.trans
    ((F.toContinuousLinearEquivOfDetNeZero hF).apply_symm_apply y)

private lemma sc_inverse_apply (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (y : E3) : F.inverse (F y) = y := by
  have h := ContinuousLinearMap.inverse_equiv (F.toContinuousLinearEquivOfDetNeZero hF)
  rw [F.coe_toContinuousLinearEquivOfDetNeZero hF] at h
  rw [h, ContinuousLinearEquiv.coe_coe]
  exact (F.toContinuousLinearEquivOfDetNeZero hF).symm_apply_apply y

private lemma sc_const (p : ℝ) (hp : 0 < p) (n : ℕ) : (p ^ (-(n : ℝ) / 2)) ^ 2 * p ^ n = 1 := by
  have h1 : (p ^ (-(n : ℝ) / 2)) ^ 2 = p ^ (-(n : ℝ)) := by
    have h2 : -(n : ℝ) / 2 * ((2 : ℕ) : ℝ) = -(n : ℝ) := by
      push_cast
      ring
    rw [← Real.rpow_mul_natCast hp.le, h2]
  rw [h1, Real.rpow_neg hp.le, Real.rpow_natCast]
  exact inv_mul_cancel₀ (pow_ne_zero n hp.ne')

private lemma sc_norm_sq (F : E3 →L[ℝ] E3) (ψ : Wave N d) (s : Fin N → Fin d) (x : Config N) :
    ‖strainWave F ψ s x‖ ^ 2 = (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 * ‖ψ s (fun i ↦ F.inverse (x i))‖ ^ 2 := by
  have h : strainWave F ψ s x =
      ((|F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * ψ s (fun i ↦ F.inverse (x i)) := rfl
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma sc_pair (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (ψ : Wave N d) (s : Fin N → Fin d) (i j : Fin N)
    (x : Config N) :
    ‖strainWave F ψ s x‖ ^ 2 / ‖x i - x j‖ = (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 *
      (‖ψ s (fun l ↦ F.inverse (x l))‖ ^ 2 / ‖F (F.inverse (x i) - F.inverse (x j))‖) := by
  have h : F (F.inverse (x i) - F.inverse (x j)) = x i - x j := by
    rw [map_sub, sc_apply_inverse F hF, sc_apply_inverse F hF]
  rw [h, sc_norm_sq]
  exact mul_div_assoc _ _ _

/-- A nonnegative integrable function stays integrable after the strain of positions. -/
private lemma sc_integrable_comp (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (f : Config N → ℝ) (h0 : ∀ x, 0 ≤ f x)
    (hf : Integrable f) : Integrable (fun x : Config N ↦ f (fun l ↦ F.inverse (x l))) := by
  by_cases h : (∫ x, f x) = 0
  · have h1 : ∀ᵐ x : Config N, f x = 0 := (integral_eq_zero_iff_of_nonneg h0 hf).1 h
    have h2 : ∀ᵐ x : Config N, f (fun l ↦ F.inverse (x l)) = 0 :=
      (quasi_strain F hF).ae (p := fun y ↦ f y = 0) h1
    exact (integrable_zero (Config N) ℝ volume).congr (h2.mono fun x hx ↦ hx.symm)
  · refine Integrable.of_integral_ne_zero ?_
    rw [integral_strain F hF f, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero N (abs_ne_zero.2 hF)) h

private lemma sc_alg (v a n : ℝ) : v / (a⁻¹ * n) = a * (v / n) := by
  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm v a, mul_div_assoc]

theorem pair_integral_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (ψ : Wave N d) (s : Fin N → Fin d) (i j : Fin N) :
    ∫ x : Config N, ‖strainWave F ψ s x‖ ^ 2 / ‖x i - x j‖ = ∫ x : Config N, ‖ψ s x‖ ^ 2 / ‖F (x i - x j)‖ := by
  have h : (∫ x : Config N, ‖ψ s (fun l ↦ F.inverse (x l))‖ ^ 2 / ‖F (F.inverse (x i) - F.inverse (x j))‖) =
      (|F.det| ^ N) • ∫ x : Config N, ‖ψ s x‖ ^ 2 / ‖F (x i - x j)‖ :=
    integral_strain F hF (fun y : Config N ↦ ‖ψ s y‖ ^ 2 / ‖F (y i - y j)‖)
  have h1 : (∫ x : Config N, ‖strainWave F ψ s x‖ ^ 2 / ‖x i - x j‖) =
      ∫ x : Config N, (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 *
        (‖ψ s (fun l ↦ F.inverse (x l))‖ ^ 2 / ‖F (F.inverse (x i) - F.inverse (x j))‖) :=
    integral_congr_ae (Eventually.of_forall fun x ↦ sc_pair F hF ψ s i j x)
  have h2 : (∫ x : Config N, (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 *
        (‖ψ s (fun l ↦ F.inverse (x l))‖ ^ 2 / ‖F (F.inverse (x i) - F.inverse (x j))‖)) =
      (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 *
        ∫ x : Config N, ‖ψ s (fun l ↦ F.inverse (x l))‖ ^ 2 / ‖F (F.inverse (x i) - F.inverse (x j))‖ :=
    integral_const_mul _ _
  rw [h1, h2, h, smul_eq_mul, ← mul_assoc, sc_const _ (abs_pos.2 hF) N, one_mul]

theorem pair_integrable_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (ψ : Wave N d) (s : Fin N → Fin d) (i j : Fin N)
    (h : Integrable (fun x : Config N ↦ ‖ψ s x‖ ^ 2 / ‖x i - x j‖)) :
    Integrable (fun x : Config N ↦ ‖strainWave F ψ s x‖ ^ 2 / ‖x i - x j‖) ∧
      Integrable (fun x : Config N ↦ ‖ψ s x‖ ^ 2 / ‖F (x i - x j)‖) := by
  have hc : Continuous (fun x : Config N ↦ x i - x j) := (continuous_apply i).sub (continuous_apply j)
  have hm1 : Measurable (fun x : Config N ↦ ‖x i - x j‖) := hc.norm.measurable
  have hm2 : Measurable (fun x : Config N ↦ ‖F (x i - x j)‖) := (F.continuous.comp hc).norm.measurable
  have hm3 : Measurable (fun x : Config N ↦ ‖x i - x j‖ / ‖F (x i - x j)‖) := hm1.div hm2
  have hm : AEStronglyMeasurable (fun x : Config N ↦ ‖x i - x j‖ / ‖F (x i - x j)‖) volume :=
    hm3.aestronglyMeasurable
  have hle : ∀ y : E3, ‖y‖ ≤ ‖F.inverse‖ * ‖F y‖ := by
    intro y
    have h1 := F.inverse.le_opNorm (F y)
    rw [sc_inverse_apply F hF y] at h1
    exact h1
  have hb : ∀ᵐ x : Config N, ‖‖x i - x j‖ / ‖F (x i - x j)‖‖ ≤ ‖F.inverse‖ := by
    refine Eventually.of_forall fun x ↦ ?_
    have h0 : 0 ≤ ‖x i - x j‖ / ‖F (x i - x j)‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg h0]
    exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _) (hle _)
  have h2 : Integrable (fun x : Config N ↦ ‖ψ s x‖ ^ 2 / ‖F (x i - x j)‖) := by
    refine (h.mul_bdd hm hb).congr (Eventually.of_forall fun x ↦ ?_)
    show ‖ψ s x‖ ^ 2 / ‖x i - x j‖ * (‖x i - x j‖ / ‖F (x i - x j)‖) = ‖ψ s x‖ ^ 2 / ‖F (x i - x j)‖
    by_cases hx : x i - x j = 0
    · rw [hx, map_zero, norm_zero, div_zero, div_zero, zero_mul]
    · exact div_mul_div_cancel₀ (norm_ne_zero_iff.2 hx)
  refine ⟨?_, h2⟩
  have h3 : Integrable (fun x : Config N ↦
      ‖ψ s (fun l ↦ F.inverse (x l))‖ ^ 2 / ‖F (F.inverse (x i) - F.inverse (x j))‖) :=
    sc_integrable_comp F hF (fun y : Config N ↦ ‖ψ s y‖ ^ 2 / ‖F (y i - y j)‖)
      (fun y ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)) h2
  exact (h3.const_mul ((|F.det| ^ (-(N : ℝ) / 2)) ^ 2)).congr
    (Eventually.of_forall fun x ↦ (sc_pair F hF ψ s i j x).symm)

theorem coulomb_dilation (sys : Matter N) (ϱ : MixedState N sys.d) (U a : ℝ) (ha : 0 < a) (h : IsCoulombEnergy sys ϱ U) :
    IsCoulombEnergy sys (strainState (a⁻¹ • 1) ϱ) (a * U) := by
  obtain ⟨A, hA, hU⟩ := h
  have hdet : (a⁻¹ • (1 : E3 →L[ℝ] E3)).det ≠ 0 := det_smul_one_ne_zero a⁻¹ (inv_pos.2 ha)
  have hdiv : ∀ (v : ℝ) (y : E3), v / ‖(a⁻¹ • (1 : E3 →L[ℝ] E3)) y‖ = a * (v / ‖y‖) := by
    intro v y
    have h1 : (a⁻¹ • (1 : E3 →L[ℝ] E3)) y = a⁻¹ • y := by
      first
        | rfl
        | simp
    rw [h1, norm_smul, Real.norm_of_nonneg (inv_pos.2 ha).le]
    exact sc_alg v a ‖y‖
  refine ⟨fun i j ↦ a * A i j, fun i j hij ↦ ⟨fun k s ↦ ?_, ?_⟩, ?_⟩
  · exact (pair_integrable_strain _ hdet (ϱ.wave k) s i j ((hA i j hij).1 k s)).1
  · have h2 : HasSum (fun k ↦ a * (ϱ.weight k * ∑ s, ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖))
        (a * A i j) := (hA i j hij).2.mul_left a
    have h3 : (fun k ↦ a * (ϱ.weight k * ∑ s, ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖)) =
        fun k ↦ ϱ.weight k * ∑ s, ∫ x : Config N,
          ‖strainWave (a⁻¹ • (1 : E3 →L[ℝ] E3)) (ϱ.wave k) s x‖ ^ 2 / ‖x i - x j‖ := by
      funext k
      have h4 : ∀ s, (∫ x : Config N,
          ‖strainWave (a⁻¹ • (1 : E3 →L[ℝ] E3)) (ϱ.wave k) s x‖ ^ 2 / ‖x i - x j‖) =
          a * ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖ := by
        intro s
        calc (∫ x : Config N, ‖strainWave (a⁻¹ • (1 : E3 →L[ℝ] E3)) (ϱ.wave k) s x‖ ^ 2 / ‖x i - x j‖)
            = ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖(a⁻¹ • (1 : E3 →L[ℝ] E3)) (x i - x j)‖ :=
              pair_integral_strain _ hdet (ϱ.wave k) s i j
          _ = ∫ x : Config N, a * (‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖) :=
              integral_congr_ae (Eventually.of_forall fun x ↦ hdiv _ _)
          _ = a * ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖ := integral_const_mul _ _
      have h5 : (∑ s, ∫ x : Config N,
          ‖strainWave (a⁻¹ • (1 : E3 →L[ℝ] E3)) (ϱ.wave k) s x‖ ^ 2 / ‖x i - x j‖) =
          a * ∑ s, ∫ x : Config N, ‖ϱ.wave k s x‖ ^ 2 / ‖x i - x j‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ h4 s
      rw [h5]
      ring
    rw [h3] at h2
    exact h2
  · rw [hU, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    show a * (sys.coupling i j * A i j) = sys.coupling i j * (a * A i j)
    ring

end StiffnessLimit
