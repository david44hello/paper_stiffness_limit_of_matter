/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainGradient
public import StiffnessLimit.Proofs.StrainNorm

/-! # Resolvents and spectral measures under dilations -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma isTest_const_mul (D : Set E3) (c : ℂ) (φ : Wave N d) (h : IsTest D φ) :
    IsTest D (fun s x ↦ c * φ s x) := by
  intro s
  obtain ⟨hcd, hcs, hts⟩ := h s
  have hsub : tsupport (fun x ↦ c * φ s x) ⊆ tsupport (φ s) :=
    closure_mono fun x hx h0 ↦ hx (by simp [h0])
  exact ⟨contDiff_const.mul hcd, IsCompact.of_isClosed_subset hcs isClosed_closure hsub,
    hsub.trans hts⟩

private lemma partialD_const_mul (D : Set E3) (i : Fin N) (α : Fin 3) (c : ℂ) (φ : Wave N d)
    (h : IsTest D φ) :
    partialD i α (fun s x ↦ c * φ s x) = fun s x ↦ c * partialD i α φ s x := by
  funext s x
  have hdiff : DifferentiableAt ℝ (φ s) x :=
    ((h s).1.differentiable (by first | simp | (norm_cast; simp))) x
  have hf : fderiv ℝ (fun y ↦ c * φ s y) x = c • fderiv ℝ (φ s) x := by
    simpa only [Pi.smul_def, smul_eq_mul] using (hdiff.hasFDerivAt.const_smul c).fderiv
  simp only [partialD, hf, ContinuousLinearMap.smul_apply, smul_eq_mul]

private lemma isL2_const_mul (c : ℂ) (ψ : Wave N d) (h : IsL2 ψ) :
    IsL2 (fun s x ↦ c * ψ s x) := by
  intro s
  dsimp only
  have h1 : c • ψ s = fun x ↦ c * ψ s x := by ext x; simp
  rw [← h1]
  exact (h s).const_smul c

private lemma tendsto_eLpNorm_const_mul (c : ℂ) (f : ℕ → Config N → ℂ) (g : Config N → ℂ)
    (ht : Tendsto (fun n ↦ eLpNorm (f n - g) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm ((fun x ↦ c * f n x) - (fun x ↦ c * g x)) 2 volume) atTop (𝓝 0) := by
  have heq : ∀ n, (fun x ↦ c * f n x) - (fun x ↦ c * g x) = c • (f n - g) := fun n ↦ by
    ext x
    simp [mul_sub]
  simp_rw [heq, eLpNorm_const_smul]
  have hmul : ∀ a : ℝ≥0∞, a ≠ ⊤ →
      Tendsto (fun n ↦ a * eLpNorm (f n - g) 2 volume) atTop (𝓝 0) := fun a ha ↦ by
    have h1 : Tendsto (fun n ↦ a * eLpNorm (f n - g) 2 volume) atTop (𝓝 (a * 0)) :=
      ENNReal.Tendsto.const_mul ht (Or.inr ha)
    simpa [mul_zero] using h1
  exact hmul _ (by simp)

private lemma isGradient_const_mul (D : Set E3) (i : Fin N) (c : ℂ) (ψ : Wave N d) (g : Fin 3 → Wave N d)
    (h : IsGradient D i ψ g) :
    IsGradient D i (fun s x ↦ c * ψ s x) (fun α s x ↦ c * g α s x) := by
  obtain ⟨hψ, hg, φ, htest, hφ, hdφ⟩ := h
  refine ⟨isL2_const_mul c ψ hψ, fun α ↦ isL2_const_mul c (g α) (hg α),
    fun n s x ↦ c * φ n s x, fun n ↦ isTest_const_mul D c (φ n) (htest n), ?_, ?_⟩
  · intro s
    exact tendsto_eLpNorm_const_mul c (fun n ↦ φ n s) (ψ s) (hφ s)
  · intro α s
    have hpd : ∀ n, partialD i α (fun s' x ↦ c * φ n s' x) s = fun x ↦ c * partialD i α (φ n) s x :=
      fun n ↦ congr_fun (partialD_const_mul D i α c (φ n) (htest n)) s
    refine (tendsto_eLpNorm_const_mul c (fun n ↦ partialD i α (φ n) s) (g α s) (hdφ α s)).congr fun n ↦ ?_
    exact congrArg (fun u ↦ eLpNorm (u - fun x ↦ c * g α s x) 2 volume) (hpd n).symm

private lemma ip_const_mul_right (c : ℂ) (φ ψ : Wave N d) :
    ip φ (fun s x ↦ c * ψ s x) = c * ip φ ψ := by
  simp only [ip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc ∫ x, conj (φ s x) * (c * ψ s x)
      = ∫ x, c * (conj (φ s x) * ψ s x) := by congr 1; funext x; ring
    _ = c * ∫ x, conj (φ s x) * ψ s x := integral_const_mul c _

private lemma ip_const_mul_left (c : ℂ) (φ ψ : Wave N d) :
    ip (fun s x ↦ c * φ s x) ψ = conj c * ip φ ψ := by
  simp only [ip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  calc ∫ x, conj (c * φ s x) * ψ s x
      = ∫ x, conj c * (conj (φ s x) * ψ s x) := by congr 1; funext x; rw [map_mul, mul_assoc]
    _ = conj c * ∫ x, conj (φ s x) * ψ s x := integral_const_mul (conj c) _

private lemma strainWave_dilation_inv (L : ℝ) (hL : 0 < L) (φ : Wave N d) :
    strainWave (L • 1) (strainWave (L⁻¹ • 1) φ) = φ := by
  have hdet : (L • (1 : E3 →L[ℝ] E3)).det * (L⁻¹ • (1 : E3 →L[ℝ] E3)).det = 1 := by
    have hmul : (L • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap *
        (L⁻¹ • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap = 1 := by
      have h1 : (L • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap = L • (1 : E3 →ₗ[ℝ] E3) := by
        apply LinearMap.ext
        intro x
        change (L • (1 : E3 →L[ℝ] E3)) x = (L • (1 : E3 →ₗ[ℝ] E3)) x
        simp
      have h2 : (L⁻¹ • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap = L⁻¹ • (1 : E3 →ₗ[ℝ] E3) := by
        apply LinearMap.ext
        intro x
        change (L⁻¹ • (1 : E3 →L[ℝ] E3)) x = (L⁻¹ • (1 : E3 →ₗ[ℝ] E3)) x
        simp
      rw [h1, h2, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    calc (L • (1 : E3 →L[ℝ] E3)).det * (L⁻¹ • (1 : E3 →L[ℝ] E3)).det
        = LinearMap.det ((L • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap *
            (L⁻¹ • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap) :=
          (map_mul LinearMap.det (L • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap
            (L⁻¹ • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3).toLinearMap).symm
      _ = LinearMap.det (1 : E3 →ₗ[ℝ] E3) := by rw [hmul]
      _ = 1 := map_one LinearMap.det
  have hrpow : |(L • (1 : E3 →L[ℝ] E3)).det| ^ (-(N : ℝ) / 2) *
      |(L⁻¹ • (1 : E3 →L[ℝ] E3)).det| ^ (-(N : ℝ) / 2) = 1 := by
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, hdet, abs_one, Real.one_rpow]
  funext s x
  simp only [strainWave]
  rw [← mul_assoc, ← Complex.ofReal_mul, hrpow, Complex.ofReal_one, one_mul]
  congr 1
  funext j
  simp [inverse_smul_one L hL, inverse_smul_one L⁻¹ (inv_pos.mpr hL), smul_smul,
    inv_mul_cancel₀ hL.ne']

private lemma strainGrad_dilation (L : ℝ) (hL : 0 < L) (g : Fin 3 → Wave N d) (α : Fin 3) :
    strainGrad (L • 1) g α = fun s x ↦ ((L⁻¹ : ℝ) : ℂ) * strainWave (L • 1) (g α) s x := by
  funext s x
  simp only [strainGrad, strainWave]
  have hcoord : ∀ β : Fin 3,
      ((L • (1 : E3 →L[ℝ] E3)).inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) =
      if β = α then L⁻¹ else 0 := by
    intro β
    rw [inverse_smul_one L hL]
    by_cases hβα : β = α
    · subst hβα; simp
    · have hαβ : α ≠ β := fun h ↦ hβα h.symm
      simp [hβα, hαβ]
  simp only [hcoord]
  rw [Finset.sum_eq_single α]
  · rw [if_pos rfl]; ring
  · intro β _ hβα; rw [if_neg hβα]; simp
  · intro h; exact absurd (Finset.mem_univ α) h

theorem isResolvent_dilation (sys : Matter N) (D : Set E3) (i : Fin N) (r L : ℝ) (hL : 0 < L) (ψ u : Wave N sys.d)
    (h : IsResolvent sys D i r ψ u) :
    IsResolvent sys (L • D) i (r / L ^ 2) (strainWave (L • 1) ψ) (fun s x ↦ ((L ^ 2 : ℝ) : ℂ) * strainWave (L • 1) u s x) := by
  obtain ⟨g, hg, hres⟩ := h
  have hF : (L • (1 : E3 →L[ℝ] E3)).det ≠ 0 := det_smul_one_ne_zero L hL
  have hF_inv : (L⁻¹ • (1 : E3 →L[ℝ] E3)).det ≠ 0 := det_smul_one_ne_zero L⁻¹ (inv_pos.mpr hL)
  refine ⟨fun α s x ↦ ((L ^ 2 : ℝ) : ℂ) * strainGrad (L • 1) g α s x, ?_, ?_⟩
  · have hg' : IsGradient (L • D) i (strainWave (L • 1) u) (strainGrad (L • 1) g) := by
      rw [← image_smul_one L D]
      exact isGradient_strain D (L • 1) hF i u g hg
    exact isGradient_const_mul (L • D) i ((L ^ 2 : ℝ) : ℂ) (strainWave (L • 1) u) (strainGrad (L • 1) g) hg'
  · intro φ' hφ'
    let φ : Wave N sys.d := strainWave (L⁻¹ • 1) φ'
    have hφ : IsTest D φ := by
      have h1 := isTest_strain (L • D) (L⁻¹ • 1) hF_inv φ' hφ'
      rwa [image_smul_one, smul_smul, inv_mul_cancel₀ hL.ne', one_smul] at h1
    have hφ_eq : strainWave (L • 1) φ = φ' := strainWave_dilation_inv L hL φ'
    have hip_grad : ∀ α : Fin 3,
        ip (partialD i α φ') (fun s x ↦ ((L ^ 2 : ℝ) : ℂ) * strainGrad (L • 1) g α s x) =
        ip (partialD i α φ) (g α) := by
      intro α
      rw [← hφ_eq, partialD_strain D (L • 1) hF φ hφ i α]
      simp only [strainGrad_dilation L hL]
      rw [ip_const_mul_left, ip_const_mul_right, ip_const_mul_right, ip_strain (L • 1) hF,
        Complex.conj_ofReal, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have hcancel : (L⁻¹ : ℝ) * L ^ 2 * L⁻¹ = 1 := by
        rw [sq, inv_mul_cancel_left₀ hL.ne', mul_inv_cancel₀ hL.ne']
      rw [hcancel, Complex.ofReal_one, one_mul]
    have hip_u : ((r / L ^ 2 : ℝ) : ℂ) *
        ip φ' (fun s x ↦ ((L ^ 2 : ℝ) : ℂ) * strainWave (L • 1) u s x) =
        (r : ℂ) * ip φ u := by
      rw [← hφ_eq, ip_const_mul_right, ip_strain (L • 1) hF, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ r (pow_ne_zero 2 hL.ne')]
    have hip_ψ : ip φ' (strainWave (L • 1) ψ) = ip φ ψ := by
      rw [← hφ_eq, ip_strain (L • 1) hF]
    simp_rw [hip_grad]
    rw [hip_u, hip_ψ]
    exact hres φ hφ

theorem isSpectralMeasure_dilation (sys : Matter N) (D : Set E3) (i : Fin N) (L : ℝ) (hL : 0 < L) (ψ : Wave N sys.d) (μ : Measure ℝ)
    (h : IsSpectralMeasure sys D i ψ μ) :
    IsSpectralMeasure sys (L • D) i (strainWave (L • 1) ψ) (μ.map (fun x ↦ x / L ^ 2)) := by
  obtain ⟨hμ_univ, hμ_neg, hμ_res⟩ := h
  have hF : (L • (1 : E3 →L[ℝ] E3)).det ≠ 0 := det_smul_one_ne_zero L hL
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
  have hf_meas : Measurable (fun x : ℝ ↦ x / L ^ 2) := measurable_id.div_const (L ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ, hμ_univ, normSq_strain (L • 1) hF ψ]
  · have hpre : (fun x : ℝ ↦ x / L ^ 2) ⁻¹' Iio 0 = Iio 0 := by
      ext x
      simp [div_lt_iff₀ hL2]
    rw [Measure.map_apply hf_meas measurableSet_Iio, hpre, hμ_neg]
  · intro r' hr'
    obtain ⟨u, hu_res, hu_int⟩ := hμ_res (r' * L ^ 2) (mul_pos hr' hL2)
    refine ⟨fun s x ↦ ((L ^ 2 : ℝ) : ℂ) * strainWave (L • 1) u s x, ?_, ?_⟩
    · have h1 := isResolvent_dilation sys D i (r' * L ^ 2) L hL ψ u hu_res
      rwa [mul_div_cancel_right₀ r' hL2.ne'] at h1
    · have hg_meas : Measurable (fun y : ℝ ↦ (y + r')⁻¹) := (measurable_id.add_const r').inv
      have halg : ∀ x : ℝ, (x / L ^ 2 + r')⁻¹ = L ^ 2 * (x + r' * L ^ 2)⁻¹ := by
        intro x
        have h1 : x / L ^ 2 + r' = (x + r' * L ^ 2) / L ^ 2 := by
          rw [add_div, mul_div_cancel_right₀ r' hL2.ne']
        rw [h1, inv_div, div_eq_mul_inv]
      calc ∫ y, (y + r')⁻¹ ∂μ.map (fun x ↦ x / L ^ 2)
          = ∫ x, (x / L ^ 2 + r')⁻¹ ∂μ :=
            integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable
        _ = ∫ x, L ^ 2 * (x + r' * L ^ 2)⁻¹ ∂μ := by
            congr 1; funext x; exact halg x
        _ = L ^ 2 * ∫ x, (x + r' * L ^ 2)⁻¹ ∂μ := integral_const_mul (L ^ 2) _
        _ = L ^ 2 * (ip ψ u).re := by rw [hu_int]
        _ = (ip (strainWave (L • 1) ψ) (fun s x ↦ ((L ^ 2 : ℝ) : ℂ) * strainWave (L • 1) u s x)).re := by
            rw [ip_const_mul_right, ip_strain (L • 1) hF, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
            ring

end StiffnessLimit
