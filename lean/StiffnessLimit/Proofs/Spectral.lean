/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # The spectral theorem for the Dirichlet operators -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ## Operators in a Hilbert space -/

section Operator

open ContinuousLinearMap in
/-- The operator `F P F†`, with the orthogonal projection `P` on `V`. -/
private def compr {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (F : W →L[ℂ] H) (V : Submodule ℂ W) [V.HasOrthogonalProjection] : H →L[ℂ] H :=
  F ∘L V.starProjection ∘L adjoint F

variable {H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (F : W →L[ℂ] H) (V : Submodule ℂ W) [V.HasOrthogonalProjection]

private lemma compr_apply (χ : H) : compr F V χ = F (V.starProjection (ContinuousLinearMap.adjoint F χ)) := rfl

private lemma compr_nonneg : 0 ≤ compr F V := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have h : (V.starProjection).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    exact (isStarProjection_starProjection (U := V)).nonneg
  exact h.conj_adjoint F

private lemma compr_le_one (hF : ‖F‖ ≤ 1) : compr F V ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (compr_nonneg F V)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun χ ↦ ?_
  have h1 : ‖ContinuousLinearMap.adjoint F‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map]
  calc ‖compr F V χ‖ ≤ 1 * ‖V.starProjection (ContinuousLinearMap.adjoint F χ)‖ :=
        F.le_of_opNorm_le hF _
    _ ≤ 1 * (1 * ‖ContinuousLinearMap.adjoint F χ‖) := by
        gcongr
        exact (V.starProjection).le_of_opNorm_le V.starProjection_norm_le _
    _ ≤ 1 * (1 * (1 * ‖χ‖)) := by
        gcongr
        exact (ContinuousLinearMap.adjoint F).le_of_opNorm_le h1 _
    _ = 1 * ‖χ‖ := by ring

private lemma compr_isSelfAdjoint : IsSelfAdjoint (compr F V) := (compr_nonneg F V).isSelfAdjoint

private lemma spectrum_mem {R : H →L[ℂ] H} (h0 : 0 ≤ R) (h1 : R ≤ 1) {y : ℝ} (hy : y ∈ spectrum ℝ R) : 0 ≤ y ∧ y ≤ 1 :=
  ⟨spectrum_nonneg_of_nonneg h0 hy, (CFC.le_one_iff (R := ℝ) R h0.isSelfAdjoint).1 h1 y hy⟩

private lemma den_pos {r y : ℝ} (hr : 0 < r) (h0 : 0 ≤ y) (h1 : y ≤ 1) : 0 < 1 + (r - 1) * y := by
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  · nlinarith [mul_pos hr h]

private lemma continuousOn_inv_den {R : H →L[ℂ] H} (h0 : 0 ≤ R) (h1 : R ≤ 1) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (fun y : ℝ ↦ (1 + (r - 1) * y)⁻¹) (spectrum ℝ R) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ ?_
  exact (den_pos hr (spectrum_mem h0 h1 hy).1 (spectrum_mem h0 h1 hy).2).ne'

private lemma cfc_mul_inv_den {R : H →L[ℂ] H} (h0 : 0 ≤ R) (h1 : R ≤ 1) {r : ℝ} (hr : 0 < r) :
    cfc (fun y : ℝ ↦ y * (1 + (r - 1) * y)⁻¹) R = R * cfc (fun y : ℝ ↦ (1 + (r - 1) * y)⁻¹) R := by
  have hR : IsSelfAdjoint R := h0.isSelfAdjoint
  rw [cfc_mul (fun y : ℝ ↦ y) _ R continuousOn_id (continuousOn_inv_den h0 h1 hr), cfc_id' ℝ R hR]

private lemma cfc_inv_den {R : H →L[ℂ] H} (h0 : 0 ≤ R) (h1 : R ≤ 1) {r : ℝ} (hr : 0 < r) :
    cfc (fun y : ℝ ↦ (1 + (r - 1) * y)⁻¹) R + (r - 1) • (R * cfc (fun y : ℝ ↦ (1 + (r - 1) * y)⁻¹) R) = 1 := by
  have hR : IsSelfAdjoint R := h0.isSelfAdjoint
  have hc := continuousOn_inv_den h0 h1 hr
  have hc' : ContinuousOn (fun y : ℝ ↦ y * (1 + (r - 1) * y)⁻¹) (spectrum ℝ R) := continuousOn_id.mul hc
  rw [← cfc_mul_inv_den h0 h1 hr, ← cfc_const_mul (r - 1) _ R hc', ← cfc_add R _ _ hc (hc'.const_mul _),
    ← cfc_one ℝ R hR]
  refine cfc_congr fun y hy ↦ ?_
  have := (den_pos hr (spectrum_mem h0 h1 hy).1 (spectrum_mem h0 h1 hy).2).ne'
  simp only [Pi.one_apply]
  field_simp

/-- The weak equation of the resolvent, for a form that is the inner product of the closed subspace `V`. -/
private lemma exists_form_resolvent (hF : ‖F‖ ≤ 1) {r : ℝ} (hr : 0 < r) (ψ : H) :
    ∃ p ∈ V, F p = cfc (fun y : ℝ ↦ y * (1 + (r - 1) * y)⁻¹) (compr F V) ψ ∧
      ∀ q ∈ V, inner ℂ q p + ((r - 1 : ℝ) : ℂ) * inner ℂ (F q) (F p) = inner ℂ (F q) ψ := by
  have h0 := compr_nonneg F V
  have h1 := compr_le_one F V hF
  set χ : H := cfc (fun y : ℝ ↦ (1 + (r - 1) * y)⁻¹) (compr F V) ψ with hχ
  have hsum : χ + (r - 1) • compr F V χ = ψ := by
    simpa using congrArg (fun T : H →L[ℂ] H ↦ T ψ) (cfc_inv_den h0 h1 hr)
  refine ⟨V.starProjection (ContinuousLinearMap.adjoint F χ), V.starProjection_apply_mem _, ?_, fun q hq ↦ ?_⟩
  · rw [cfc_mul_inv_den h0 h1 hr, ← compr_apply]
    rfl
  · rw [← compr_apply, ← V.inner_starProjection_left_eq_right, V.starProjection_eq_self_iff.2 hq,
      ContinuousLinearMap.adjoint_inner_right]
    conv_rhs => rw [← hsum]
    rw [inner_add_right, ← Complex.coe_smul (r - 1), inner_smul_right]

open scoped CompactlySupported in
/-- The spectral measure of a bounded self-adjoint operator in the vector `ψ`. -/
private lemma exists_scalarMeasure (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (ψ : H) :
    ∃ σ : Measure (spectrum ℝ R), IsFiniteMeasure σ ∧ ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ R) →
      ∫ y, f y ∂σ = (inner ℂ ψ (cfc f R ψ)).re := by
  let Λ : C_c(spectrum ℝ R, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ (inner ℂ ψ (cfcHom hR f.toContinuousMap ψ)).re
      map_add' := fun f g ↦ by
        change (inner ℂ ψ (cfcHom hR (f.toContinuousMap + g.toContinuousMap) ψ)).re = _
        rw [map_add, add_apply, inner_add_right, Complex.add_re]
      map_smul' := fun a f ↦ by
        change (inner ℂ ψ (cfcHom hR (a • f.toContinuousMap) ψ)).re = a * _
        rw [map_smul, smul_apply, ← Complex.coe_smul a, inner_smul_right, Complex.re_ofReal_mul]
      monotone' := fun f g hfg ↦ by
        have hp : 0 ≤ cfcHom hR (g.toContinuousMap - f.toContinuousMap) :=
          (cfcHom_nonneg_iff hR).2 fun x ↦ sub_nonneg.2 (hfg x)
        have hn := (ContinuousLinearMap.nonneg_iff_isPositive.1 hp).re_inner_nonneg_right ψ
        rw [map_sub, sub_apply, inner_sub_right] at hn
        exact sub_nonneg.1 (by simpa using hn) }
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun f hf ↦ ?_⟩
  rw [cfc_apply f R hR hf]
  exact RealRMK.integral_rieszMeasure Λ ⟨⟨_, hf.domRestrict⟩, HasCompactSupport.of_compactSpace _⟩

/-- The spectral measure has no mass at zero, if `ψ` is in the closure of the range. -/
private lemma scalarMeasure_zero {R : H →L[ℂ] H} (h0 : 0 ≤ R) (h1 : R ≤ 1) {ψ : H} (hψ : ψ ∈ closure (range R))
    {σ : Measure (spectrum ℝ R)} [IsFiniteMeasure σ]
    (hσ : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ R) → ∫ y, f y ∂σ = (inner ℂ ψ (cfc f R ψ)).re) :
    σ {y | (y : ℝ) = 0} = 0 := by
  have hR : IsSelfAdjoint R := h0.isSelfAdjoint
  have hA : MeasurableSet {y : spectrum ℝ R | (y : ℝ) = 0} := measurable_subtype_coe (measurableSet_singleton 0)
  have hpos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcont (n : ℕ) : ContinuousOn (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) (spectrum ℝ R) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy ↦ ?_
    have := mul_nonneg (hpos n).le (spectrum_mem h0 h1 hy).1
    positivity
  have hle (n : ℕ) : σ.real {y | (y : ℝ) = 0} ≤ ‖ψ‖ * ‖cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R ψ‖ := by
    calc σ.real {y | (y : ℝ) = 0} = ∫ y, ({y | (y : ℝ) = 0} : Set (spectrum ℝ R)).indicator 1 y ∂σ :=
          (integral_indicator_one hA).symm
      _ ≤ ∫ y : spectrum ℝ R, (1 + ((n : ℝ) + 1) * (y : ℝ))⁻¹ ∂σ := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hA) ?_ fun y ↦ ?_
          · refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun y ↦ ?_)
            · exact (hcont n).domRestrict.aestronglyMeasurable
            · have := mul_nonneg (hpos n).le (spectrum_mem h0 h1 y.2).1
              rw [Real.norm_of_nonneg (by positivity)]
              exact inv_le_one_of_one_le₀ (by linarith)
          · have := mul_nonneg (hpos n).le (spectrum_mem h0 h1 y.2).1
            by_cases hy : (y : ℝ) = 0
            · simp [hy]
            · simp only [indicator, mem_ofPred_eq, hy, ite_false]
              positivity
      _ = (inner ℂ ψ (cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R ψ)).re := hσ _ (hcont n)
      _ ≤ _ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hT (n : ℕ) (η : H) : ‖cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R η‖ ≤ ‖η‖ := by
    refine (ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le zero_le_one fun y hy ↦ ?_) η).trans_eq (one_mul _)
    have := mul_nonneg (hpos n).le (spectrum_mem h0 h1 hy).1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hTR (n : ℕ) (η : H) : ‖cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R (R η)‖ ≤ ((n : ℝ) + 1)⁻¹ * ‖η‖ := by
    have hm : cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹ * y) R = cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R * R := by
      rw [cfc_mul _ (fun y : ℝ ↦ y) R (hcont n) continuousOn_id, cfc_id' ℝ R hR]
    change ‖(cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R * R) η‖ ≤ _
    rw [← hm]
    refine ContinuousLinearMap.le_of_opNorm_le _ (norm_cfc_le (by have := hpos n; positivity) fun y hy ↦ ?_) η
    have hy0 := (spectrum_mem h0 h1 hy).1
    have := mul_nonneg (hpos n).le hy0
    rw [Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (hpos n)]
    linarith
  have hε (ε : ℝ) (hε : 0 < ε) : σ.real {y | (y : ℝ) = 0} ≤ ‖ψ‖ * ε := by
    obtain ⟨_, ⟨η, rfl⟩, hη⟩ := Metric.mem_closure_iff.1 hψ ε hε
    rw [dist_eq_norm] at hη
    have hlim : Tendsto (fun n : ℕ ↦ ‖ψ‖ * (ε + ((n : ℝ) + 1)⁻¹ * ‖η‖)) atTop (𝓝 (‖ψ‖ * (ε + 0 * ‖η‖))) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simp only [one_div] at this
      exact ((this.mul_const _).const_add _).const_mul _
    rw [zero_mul, add_zero] at hlim
    refine ge_of_tendsto' hlim fun n ↦ (hle n).trans ?_
    gcongr
    calc _ = ‖cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R (ψ - R η) +
          cfc (fun y : ℝ ↦ (1 + ((n : ℝ) + 1) * y)⁻¹) R (R η)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((hT n _).trans hη.le) (hTR n η))
  have hzero : σ.real {y | (y : ℝ) = 0} ≤ 0 := by
    have hlim : Tendsto (fun ε : ℝ ↦ ‖ψ‖ * ε) (𝓝[>] 0) (𝓝 (‖ψ‖ * 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _
    rw [mul_zero] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε' ↦ hε ε hε')
  exact (measureReal_eq_zero_iff).1 (le_antisymm hzero measureReal_nonneg)

/-- The spectral measure of the form. -/
private lemma exists_form_spectralMeasure (hF : ‖F‖ ≤ 1) (ψ : H)
    (hψ : ∀ χ : H, (∀ q ∈ V, inner ℂ (F q) χ = 0) → inner ℂ χ ψ = 0) :
    ∃ μ : Measure ℝ, μ univ = ENNReal.ofReal (‖ψ‖ ^ 2) ∧ μ (Iio 0) = 0 ∧ ∀ r : ℝ, 0 < r →
      ∫ x, (x + r)⁻¹ ∂μ = (inner ℂ ψ (cfc (fun y : ℝ ↦ y * (1 + (r - 1) * y)⁻¹) (compr F V) ψ)).re := by
  have h0 := compr_nonneg F V
  have h1 := compr_le_one F V hF
  have hR := compr_isSelfAdjoint F V
  have hcl : ψ ∈ closure (range (compr F V)) := by
    have hker : ψ ∈ (compr F V).kerᗮ := by
      rw [Submodule.mem_orthogonal]
      intro χ hχ
      refine hψ χ fun q hq ↦ ?_
      have hχ' : compr F V χ = 0 := hχ
      have hz : V.starProjection (ContinuousLinearMap.adjoint F χ) = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℂ), V.inner_starProjection_left_eq_right,
          V.starProjection_eq_self_iff.2 (V.starProjection_apply_mem _), ContinuousLinearMap.adjoint_inner_left,
          ← compr_apply, hχ', inner_zero_right]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← V.starProjection_eq_self_iff.2 hq,
        V.inner_starProjection_left_eq_right, hz, inner_zero_right]
    rw [ContinuousLinearMap.orthogonal_ker, ← ContinuousLinearMap.star_eq_adjoint, hR.star_eq] at hker
    exact hker
  obtain ⟨σ, hfin, hσ⟩ := exists_scalarMeasure (compr F V) hR ψ
  have hz := scalarMeasure_zero h0 h1 hcl hσ
  have hg : Measurable fun y : spectrum ℝ (compr F V) ↦ (y : ℝ)⁻¹ - 1 := measurable_subtype_coe.inv.sub_const 1
  refine ⟨σ.map fun y : spectrum ℝ (compr F V) ↦ (y : ℝ)⁻¹ - 1, ?_, ?_, fun r hr ↦ ?_⟩
  · rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, ← ofReal_measureReal]
    congr 1
    have h := hσ (fun _ ↦ 1) continuousOn_const
    rw [cfc_const (1 : ℝ) _ hR, map_one, integral_const, smul_eq_mul, mul_one] at h
    rw [h]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) ψ).symm
  · rw [Measure.map_apply hg measurableSet_Iio]
    refine measure_mono_null (fun y hy ↦ ?_) hz
    by_contra hne
    have hy0 : (0 : ℝ) < y := lt_of_le_of_ne (spectrum_mem h0 h1 y.2).1 (Ne.symm hne)
    have := (one_le_inv₀ hy0).2 (spectrum_mem h0 h1 y.2).2
    simp only [mem_preimage, mem_Iio] at hy
    linarith
  · have hm : Measurable fun x : ℝ ↦ (x + r)⁻¹ := (measurable_id.add_const r).inv
    rw [integral_map hg.aemeasurable hm.aestronglyMeasurable,
      ← hσ (fun y : ℝ ↦ y * (1 + (r - 1) * y)⁻¹) (continuousOn_id.mul (continuousOn_inv_den h0 h1 hr))]
    refine integral_congr_ae ?_
    have hae : ∀ᵐ y : spectrum ℝ (compr F V) ∂σ, (y : ℝ) ≠ 0 := by
      rw [ae_iff]
      simpa using hz
    filter_upwards [hae] with y hy
    have hd := (den_pos hr (spectrum_mem h0 h1 y.2).1 (spectrum_mem h0 h1 y.2).2).ne'
    have he : (y : ℝ)⁻¹ - 1 + r = (1 + (r - 1) * y) * (y : ℝ)⁻¹ := by
      field_simp
      ring
    rw [he, mul_inv, inv_inv, mul_comm]

end Operator

/-! ## Wave functions as vectors of a Hilbert space -/

section Waves

/-- The Hilbert space of the wave functions. -/
private abbrev HS (N d : ℕ) := PiLp 2 fun _ : Fin N → Fin d ↦ Lp ℂ 2 (volume : Measure (Config N))

/-- Triples of wave functions, for the gradients. -/
private abbrev HS3 (N d : ℕ) := PiLp 2 fun _ : Fin 3 ↦ HS N d

/-- A wave function together with a gradient. -/
private abbrev WS (N d : ℕ) := WithLp 2 (HS N d × HS3 N d)

/-- The vector `h` is the class of the wave function `ψ`. -/
private def Rep (h : HS N d) (ψ : Wave N d) : Prop := ∀ s, h s =ᵐ[volume] ψ s

private lemma exists_rep {ψ : Wave N d} (hψ : IsL2 ψ) : ∃ h : HS N d, Rep h ψ :=
  ⟨WithLp.toLp 2 fun s ↦ (hψ s).toLp (ψ s), fun s ↦ (hψ s).coeFn_toLp⟩

private lemma rep_self (h : HS N d) : Rep h fun s x ↦ h s x := fun _ ↦ EventuallyEq.rfl

private lemma Rep.isL2 {h : HS N d} {ψ : Wave N d} (hh : Rep h ψ) : IsL2 ψ :=
  fun s ↦ (memLp_congr_ae (hh s)).1 (Lp.memLp (h s))

private lemma Rep.add {h k : HS N d} {φ ψ : Wave N d} (hh : Rep h φ) (hk : Rep k ψ) : Rep (h + k) (φ + ψ) :=
  fun s ↦ (Lp.coeFn_add (h s) (k s)).trans ((hh s).add (hk s))

private lemma Rep.smul {h : HS N d} {ψ : Wave N d} (hh : Rep h ψ) (a : ℂ) : Rep (a • h) (a • ψ) :=
  fun s ↦ (Lp.coeFn_smul a (h s)).trans ((hh s).const_smul a)

private lemma rep_zero : Rep (0 : HS N d) 0 := fun _ ↦ Lp.coeFn_zero _ _ _

private lemma Rep.inner_eq {h k : HS N d} {φ ψ : Wave N d} (hh : Rep h φ) (hk : Rep k ψ) : inner ℂ h k = ip φ ψ := by
  rw [PiLp.inner_apply, ip]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh s, hk s] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

private lemma Rep.norm_sq {h : HS N d} {ψ : Wave N d} (hh : Rep h ψ) : ‖h‖ ^ 2 = normSq ψ := by
  have h1 : ip ψ ψ = ((normSq ψ : ℝ) : ℂ) := by
    rw [ip, normSq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) h, hh.inner_eq hh, h1]
  exact Complex.ofReal_re _

private lemma Rep.tendsto {h : ℕ → HS N d} {φ : ℕ → Wave N d} {k : HS N d} {ψ : Wave N d} (hh : ∀ n, Rep (h n) (φ n))
    (hk : Rep k ψ) (ht : Tendsto h atTop (𝓝 k)) (s : Fin N → Fin d) :
    Tendsto (fun n ↦ eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ h n s) atTop (𝓝 (k s)) := ((PiLp.continuous_apply 2 _ s).tendsto k).comp ht
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h1
  exact h1.congr fun n ↦ eLpNorm_congr_ae ((hh n s).sub (hk s))

/-! ### Test functions -/

private lemma IsTest.add {D : Set E3} {φ ψ : Wave N d} (hφ : IsTest D φ) (hψ : IsTest D ψ) : IsTest D (φ + ψ) :=
  fun s ↦ ⟨(hφ s).1.add (hψ s).1, (hφ s).2.1.add (hψ s).2.1,
    (tsupport_add (φ s) (ψ s)).trans (union_subset (hφ s).2.2 (hψ s).2.2)⟩

private lemma IsTest.smul {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (a : ℂ) : IsTest D (a • φ) := by
  intro s
  have h : tsupport ((a • φ) s) ⊆ tsupport (φ s) := tsupport_smul_subset_right (fun _ ↦ a) (φ s)
  exact ⟨(hφ s).1.const_smul a, (hφ s).2.1.mono' ((subset_tsupport _).trans h), h.trans (hφ s).2.2⟩

private lemma isTest_zero (D : Set E3) : IsTest D (0 : Wave N d) := by
  intro s
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  simp [tsupport]

private lemma IsTest.isL2 {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) : IsL2 φ :=
  fun s ↦ (hφ s).1.continuous.memLp_of_hasCompactSupport (hφ s).2.1

private lemma IsTest.isL2_partialD {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (α : Fin 3) :
    IsL2 (partialD i α φ) :=
  fun s ↦ (((hφ s).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
    ((hφ s).2.1.fderiv_apply ℝ _)

private lemma partialD_add {D : Set E3} {φ ψ : Wave N d} (hφ : IsTest D φ) (hψ : IsTest D ψ) (i : Fin N) (α : Fin 3) :
    partialD i α (φ + ψ) = partialD i α φ + partialD i α ψ := by
  funext s x
  simp only [partialD, Pi.add_apply]
  rw [show (φ s + ψ s : Config N → ℂ) = φ s + ψ s from rfl,
    fderiv_add ((hφ s).1.differentiable (by simp) x) ((hψ s).1.differentiable (by simp) x)]
  rfl

private lemma partialD_smul {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (a : ℂ) (i : Fin N) (α : Fin 3) :
    partialD i α (a • φ) = a • partialD i α φ := by
  funext s x
  simp only [partialD, Pi.smul_apply]
  rw [fderiv_const_smul ((hφ s).1.differentiable (by simp) x)]
  rfl

/-- The pairs `(φ, c ∂φ)` for all test functions `φ`. -/
private def testSpace (D : Set E3) (i : Fin N) (c : ℂ) : Submodule ℂ (WS N d) where
  carrier := {w | ∃ φ : Wave N d, IsTest D φ ∧ Rep w.fst φ ∧ ∀ α, Rep (w.snd α) (c • partialD i α φ)}
  add_mem' := by
    rintro v w ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
    refine ⟨φ + ψ, hφ.add hψ, h1.add h3, fun α ↦ ?_⟩
    rw [partialD_add hφ hψ, smul_add]
    exact (h2 α).add (h4 α)
  zero_mem' := by
    refine ⟨0, isTest_zero D, rep_zero, fun α ↦ ?_⟩
    have h : c • partialD i α (0 : Wave N d) = 0 := by
      have := partialD_smul (isTest_zero (N := N) (d := d) D) 0 i α
      rw [zero_smul, zero_smul] at this
      rw [this, smul_zero]
    rw [h]
    exact rep_zero
  smul_mem' := by
    rintro a w ⟨φ, hφ, h1, h2⟩
    refine ⟨a • φ, hφ.smul a, h1.smul a, fun α ↦ ?_⟩
    rw [partialD_smul hφ, smul_comm]
    exact (h2 α).smul a

private lemma exists_mem_testSpace {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (c : ℂ) :
    ∃ w ∈ testSpace (N := N) (d := d) D i c, Rep w.fst φ ∧ ∀ α, Rep (w.snd α) (c • partialD i α φ) := by
  obtain ⟨h, hh⟩ := exists_rep hφ.isL2
  choose g hg using fun α ↦ exists_rep (hφ.isL2_partialD i α)
  have h1 : ∀ α, Rep (c • g α) (c • partialD i α φ) := fun α ↦ (hg α).smul c
  exact ⟨WithLp.toLp 2 (h, WithLp.toLp 2 fun α ↦ c • g α), ⟨φ, hφ, hh, h1⟩, hh, h1⟩

/-- The elements of the closure are the wave functions in the form domain with their gradients. -/
private lemma isGradient_of_mem_closure {D : Set E3} {i : Fin N} {c : ℂ} (hc : c ≠ 0) {w : WS N d}
    (hw : w ∈ (testSpace D i c).topologicalClosure) :
    IsGradient D i (fun s x ↦ w.fst s x) fun α s x ↦ (c⁻¹ • w.snd α : HS N d) s x := by
  have hw' : w ∈ closure (testSpace (N := N) (d := d) D i c : Set (WS N d)) := hw
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hw'
  choose φ hφ h1 h2 using hv
  refine ⟨(rep_self w.fst).isL2, fun α ↦ (rep_self (c⁻¹ • w.snd α : HS N d)).isL2, φ, hφ, fun s ↦ ?_, fun α s ↦ ?_⟩
  · exact Rep.tendsto h1 (rep_self w.fst) (((WithLp.continuous_fst 2 _ _).tendsto w).comp hlim) s
  · have h3 : ∀ n, Rep (c⁻¹ • (v n).snd α : HS N d) (partialD i α (φ n)) := fun n ↦ by
      have := (h2 n α).smul c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    have h4 : Tendsto (fun n ↦ (v n).snd α) atTop (𝓝 (w.snd α)) :=
      ((PiLp.continuous_apply 2 _ α).tendsto _).comp (((WithLp.continuous_snd 2 _ _).tendsto w).comp hlim)
    exact Rep.tendsto h3 (rep_self (c⁻¹ • w.snd α : HS N d)) (h4.const_smul c⁻¹) s

/-- The weak equation in the Hilbert space is the equation of the resolvent. -/
private lemma isResolvent_of_form {sys : Matter N} {D : Set E3} {i : Fin N} {r : ℝ} {ψ : Wave N sys.d} {h : HS N sys.d}
    (hh : Rep h ψ) {p : WS N sys.d} (hp : p ∈ (testSpace D i (sys.hbar : ℂ)).topologicalClosure)
    (he : ∀ q ∈ (testSpace D i (sys.hbar : ℂ)).topologicalClosure,
      inner ℂ q p + ((r - 1 : ℝ) : ℂ) * inner ℂ q.fst p.fst = inner ℂ q.fst h) :
    IsResolvent sys D i r ψ fun s x ↦ p.fst s x := by
  have hc : (sys.hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 sys.hbar_pos.ne'
  refine ⟨_, isGradient_of_mem_closure hc hp, fun φ hφ ↦ ?_⟩
  obtain ⟨q, hq, h1, h2⟩ := exists_mem_testSpace hφ i (sys.hbar : ℂ)
  have h3 := he q ((testSpace D i (sys.hbar : ℂ)).le_topologicalClosure hq)
  have h4 (α : Fin 3) : (sys.hbar : ℂ) ^ 2 * ip (partialD i α φ) (fun s x ↦ ((sys.hbar : ℂ)⁻¹ • p.snd α : HS N sys.d) s x) =
      inner ℂ (q.snd α) (p.snd α) := by
    have h5 := (h2 α).smul (sys.hbar : ℂ)⁻¹
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h5
    rw [← h5.inner_eq (rep_self _), inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
    field_simp
  have h6 : inner ℂ q p = inner ℂ q.fst p.fst + ∑ α, inner ℂ (q.snd α) (p.snd α) := by
    rw [← PiLp.inner_apply]
    rfl
  rw [h6, h1.inner_eq (rep_self p.fst), h1.inner_eq hh] at h3
  rw [Finset.mul_sum, Finset.sum_congr rfl fun α _ ↦ h4 α, ← h3]
  push_cast
  ring

private lemma norm_fstL_le : ‖WithLp.fstL 2 ℂ (HS N d) (HS3 N d)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ (WithLp.norm_fst_le _ w).trans_eq (one_mul _).symm

private lemma isOpen_box {D : Set E3} (hD : IsOpen D) : IsOpen (box N D) := by
  have h : box N D = ⋂ i, (fun x : Config N ↦ x i) ⁻¹' D := by
    ext x
    simp [box]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ hD.preimage (continuous_apply i)

/-- A vector that is orthogonal to all test functions vanishes in the region. -/
private lemma ae_eq_zero_of_orthogonal {D : Set E3} (hD : IsOpen D) {χ : HS N d}
    (hχ : ∀ φ : Wave N d, IsTest D φ → ip φ (fun s x ↦ χ s x) = 0) (s : Fin N → Fin d) :
    ∀ᵐ x, x ∈ box N D → χ s x = 0 := by
  refine (isOpen_box hD).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (((Lp.memLp (χ s)).locallyIntegrable (by norm_num)).locallyIntegrableOn _) fun g hg hc ht ↦ ?_
  have hφ : IsTest D fun (s' : Fin N → Fin d) (x : Config N) ↦ if s' = s then (g x : ℂ) else 0 := by
    intro s'
    by_cases hs : s' = s
    · have h1 : tsupport (fun x ↦ (g x : ℂ)) ⊆ tsupport g :=
        tsupport_comp_subset (g := fun t : ℝ ↦ (t : ℂ)) Complex.ofReal_zero g
      simp only [hs, ite_true]
      exact ⟨Complex.ofRealCLM.contDiff.comp hg, hc.mono' ((subset_tsupport _).trans h1), h1.trans ht⟩
    · simp only [hs, ite_false]
      exact isTest_zero (N := N) (d := d) D s'
  have h2 := hχ _ hφ
  rw [ip, Finset.sum_eq_single s] at h2
  · simpa using h2
  · intro s' _ hs
    simp [hs]
  · simp

end Waves

/-- The resolvent `(p_i² + r)⁻¹ ψ` exists. -/
theorem exists_resolvent (sys : Matter N) (D : Set E3) (i : Fin N) (r : ℝ) (hr : 0 < r) (ψ : Wave N sys.d) (hψ : IsL2 ψ) :
    ∃ u, IsResolvent sys D i r ψ u := by
  obtain ⟨h, hh⟩ := exists_rep hψ
  obtain ⟨p, hp, -, he⟩ := exists_form_resolvent (WithLp.fstL 2 ℂ (HS N sys.d) (HS3 N sys.d))
    (testSpace D i (sys.hbar : ℂ)).topologicalClosure norm_fstL_le hr h
  exact ⟨_, isResolvent_of_form hh hp he⟩

/-- The spectral theorem for the operators `p_i²` with Dirichlet conditions. -/
theorem prove_spectralTheorem (sys : Matter N) : SpectralTheorem sys := by
  intro D hD _ i ψ hψ hsupp
  obtain ⟨h, hh⟩ := exists_rep hψ
  have horth : ∀ χ : HS N sys.d, (∀ q ∈ (testSpace D i (sys.hbar : ℂ)).topologicalClosure,
      inner ℂ (WithLp.fstL 2 ℂ (HS N sys.d) (HS3 N sys.d) q) χ = 0) → inner ℂ χ h = 0 := by
    intro χ hχ
    have hz := ae_eq_zero_of_orthogonal hD (χ := χ) fun φ hφ ↦ by
      obtain ⟨q, hq, h1, -⟩ := exists_mem_testSpace hφ i (sys.hbar : ℂ)
      rw [← h1.inner_eq (rep_self χ)]
      exact hχ q (Submodule.le_topologicalClosure _ hq)
    rw [(rep_self χ).inner_eq hh, ip]
    refine Finset.sum_eq_zero fun s _ ↦ integral_eq_zero_of_ae ?_
    filter_upwards [hz s, hsupp s] with x h1 h2
    by_cases hx : x ∈ box N D
    · simp [h1 hx]
    · simp [h2 hx]
  obtain ⟨μ, h1, h2, h3⟩ := exists_form_spectralMeasure (WithLp.fstL 2 ℂ (HS N sys.d) (HS3 N sys.d))
    (testSpace D i (sys.hbar : ℂ)).topologicalClosure norm_fstL_le h horth
  refine ⟨μ, by rw [h1, hh.norm_sq], h2, fun r hr ↦ ?_⟩
  obtain ⟨p, hp, hFp, he⟩ := exists_form_resolvent (WithLp.fstL 2 ℂ (HS N sys.d) (HS3 N sys.d))
    (testSpace D i (sys.hbar : ℂ)).topologicalClosure norm_fstL_le hr h
  refine ⟨_, isResolvent_of_form hh hp he, ?_⟩
  rw [h3 r hr, ← hFp, ← hh.inner_eq (rep_self p.fst)]
  rfl


end StiffnessLimit
