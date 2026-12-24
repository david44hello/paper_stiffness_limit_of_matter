/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.LowerBound

/-! # One electron and one proton in the lowest orbital of a cube -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

theorem unitCube_basic : IsOpen unitCube ∧ Bornology.IsBounded unitCube ∧ volume unitCube = 1 := by
  have h0 : unitCube = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' (Set.pi univ fun _ ↦ Ioo (0 : ℝ) 1) := by
    ext x; simp [unitCube]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : unitCube = ⋂ α : Fin 3, (fun x : E3 ↦ x α) ⁻¹' Ioo (0 : ℝ) 1 := by
      ext x; simp [unitCube]
    rw [h1]
    exact isOpen_iInter_of_finite fun α ↦ isOpen_Ioo.preimage (EuclideanSpace.proj α : E3 →L[ℝ] ℝ).continuous
  · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := √3)).subset fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ α, ‖x α‖ ^ 2 ≤ ∑ _α : Fin 3, (1 : ℝ) := by
          refine Finset.sum_le_sum fun α _ ↦ ?_
          have h2 := hx α
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [h2.1, h2.2]
      _ = 3 := by simp
  · rw [h0, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_equiv, Real.volume_pi_Ioo]
    simp

/-! ### Square integrable functions -/

/-- The direction of the coordinate `α` of particle `i`. -/
private def dirc (i : Fin N) (α : Fin 3) : Config N := Pi.single i (EuclideanSpace.single α 1)

private lemma int_sq_eq {f : Config N → ℂ} (hf : MemLp f 2 volume) : ∫ x, ‖f x‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x ↦ by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

private lemma normSq_lim {ψ : Wave N d} {φ : ℕ → Wave N d} (hψ : IsL2 ψ) (hφ : ∀ n, IsL2 (φ n))
    (h : ∀ s, Tendsto (fun n ↦ eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ normSq (φ n)) atTop (𝓝 (normSq ψ)) := by
  refine tendsto_finsetSum _ fun s _ ↦ ?_
  simp only [int_sq_eq (hψ s), fun n ↦ int_sq_eq (hφ n s)]
  refine Tendsto.pow ?_ 2
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ φ n s) (fun n ↦ hφ n s) (ψ s) (hψ s)).2 (h s)
  simpa [Lp.norm_toLp] using h1.norm

private lemma tst_isL2 {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) : IsL2 φ := fun s ↦
  (hφ s).1.continuous.memLp_of_hasCompactSupport (hφ s).2.1

private lemma tst_partialD_isL2 {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (α : Fin 3) :
    IsL2 (partialD i α φ) := fun s ↦
  (((hφ s).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport ((hφ s).2.1.fderiv_apply ℝ _)

/-! ### The sharp Poincaré inequality -/

/-- `π cot (π x)` in the coordinate `α` of particle `i`. -/
private def cotc (i : Fin N) (α : Fin 3) (x : Config N) : ℝ :=
  Real.pi * (Real.cos (Real.pi * x i α) * (Real.sin (Real.pi * x i α))⁻¹)

private lemma coord_hasFDerivAt (i : Fin N) (α : Fin 3) (x : Config N) :
    HasFDerivAt (fun x : Config N ↦ x i α) ((EuclideanSpace.proj α : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i)) x :=
  ((EuclideanSpace.proj α : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : Config N →L[ℝ] E3)).hasFDerivAt

private lemma coord_contDiff (i : Fin N) (α : Fin 3) : ContDiff ℝ ∞ (fun x : Config N ↦ x i α) :=
  ((EuclideanSpace.proj α : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.proj i : Config N →L[ℝ] E3)).contDiff

private lemma sin_pos_of {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < Real.sin (Real.pi * t) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1) (by nlinarith [Real.pi_pos, ht.2])

private lemma cotc_contDiffAt (i : Fin N) (α : Fin 3) {x : Config N} (hx : x i α ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (cotc i α) x := by
  have h1 : ContDiff ℝ ∞ (fun x : Config N ↦ Real.pi * x i α) := contDiff_const.mul (coord_contDiff i α)
  exact contDiffAt_const.mul ((Real.contDiff_cos.comp h1).contDiffAt.mul
    ((Real.contDiff_sin.comp h1).contDiffAt.inv (sin_pos_of hx).ne'))

private lemma cotc_fderiv (i : Fin N) (α : Fin 3) {x : Config N} (hx : x i α ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (cotc i α) x (dirc i α) = -Real.pi ^ 2 - cotc i α x ^ 2 := by
  have hs := (sin_pos_of hx).ne'
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * (Real.cos (Real.pi * t) * (Real.sin (Real.pi * t))⁻¹))
      (-Real.pi ^ 2 - (Real.pi * (Real.cos (Real.pi * x i α) * (Real.sin (Real.pi * x i α))⁻¹)) ^ 2) (x i α) := by
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi (x i α) := by
      simpa using (hasDerivAt_id (x i α)).const_mul Real.pi
    convert (h2.cos.mul (h2.sin.inv hs)).const_mul Real.pi using 1
    simp only [Pi.inv_apply]
    field_simp
    ring
  have h4 := h1.comp_hasFDerivAt x (coord_hasFDerivAt i α x)
  have h5 : HasFDerivAt (cotc i α) _ x := h4
  rw [h5.fderiv]
  simp [dirc, cotc]

private lemma nsq_fderiv {f : Config N → ℂ} (hf : ContDiff ℝ ∞ f) (x v : Config N) :
    fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x v = 2 * inner ℝ (f x) (fderiv ℝ f x v) := by
  have h := ((hf.differentiable (by simp)) x).hasFDerivAt.norm_sq
  rw [h.fderiv]
  simp [two_mul]
  ring

private lemma integral_fderiv_zero {F : Config N → ℝ} (hF : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (v : Config N) :
    ∫ x, fderiv ℝ F x v = 0 := by
  have hd : Continuous fun x ↦ fderiv ℝ F x v := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Config N)))
    (f := fun _ ↦ (1 : ℝ)) (g := F) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ ↦ differentiableAt_const _) (fun x _ ↦ hF.differentiable (by simp) x)
  simpa using this

private lemma poincare_one (i : Fin N) (α : Fin 3) {f : Config N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ box N unitCube) :
    Real.pi ^ 2 * ∫ x, ‖f x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ f x (dirc i α)‖ ^ 2 := by
  set F : Config N → ℝ := fun x ↦ cotc i α x * ‖f x‖ ^ 2 with hFdef
  have hn : ContDiff ℝ ∞ (fun x ↦ ‖f x‖ ^ 2) := hf.norm_sq ℝ
  have hout : ∀ x, x ∉ tsupport f → f =ᶠ[𝓝 x] 0 := fun x hx ↦ notMem_tsupport_iff_eventuallyEq.1 hx
  have hF0 : ∀ x, x ∉ tsupport f → F =ᶠ[𝓝 x] 0 := fun x hx ↦ by
    filter_upwards [hout x hx] with y hy
    simp [hFdef, hy]
  have hF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport f
    · exact (cotc_contDiffAt i α (hs hx i α)).mul hn.contDiffAt
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hF0 x hx)
  have hFc : HasCompactSupport F := by
    refine hc.mono fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [hFdef, h0])
  have hdf : Continuous fun x ↦ fderiv ℝ f x (dirc i α) := (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdF : Continuous fun x ↦ fderiv ℝ F x (dirc i α) := (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : Integrable fun x ↦ ‖fderiv ℝ f x (dirc i α)‖ ^ 2 := by
    have h0 : HasCompactSupport fun x ↦ fderiv ℝ f x (dirc i α) := hc.fderiv_apply ℝ (dirc i α)
    exact (hdf.memLp_of_hasCompactSupport (p := 2) (μ := volume) h0).norm.integrable_sq
  have i2 : Integrable fun x ↦ fderiv ℝ F x (dirc i α) := hdF.integrable_of_hasCompactSupport (hFc.fderiv_apply ℝ _)
  have i3 : Integrable fun x ↦ ‖f x‖ ^ 2 := by
    exact (hf.continuous.memLp_of_hasCompactSupport (p := 2) (μ := volume) hc).norm.integrable_sq
  have key : ∀ x, Real.pi ^ 2 * ‖f x‖ ^ 2 ≤ ‖fderiv ℝ f x (dirc i α)‖ ^ 2 - fderiv ℝ F x (dirc i α) := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have hxi := hs hx i α
      have h1 : fderiv ℝ F x (dirc i α) = cotc i α x * (2 * inner ℝ (f x) (fderiv ℝ f x (dirc i α))) +
          ‖f x‖ ^ 2 * (-Real.pi ^ 2 - cotc i α x ^ 2) := by
        have h2 := ((cotc_contDiffAt i α hxi).differentiableAt (by simp)).hasFDerivAt.mul
          (hn.differentiable (by simp) x).hasFDerivAt
        have h3 : HasFDerivAt F _ x := h2
        rw [h3.fderiv, ← nsq_fderiv hf, ← cotc_fderiv i α hxi]
        simp
      have h4 : 0 ≤ ‖fderiv ℝ f x (dirc i α) - cotc i α x • f x‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm] at h4
      rw [h1]
      nlinarith
    · have h1 : f x = 0 := (hout x hx).eq_of_nhds
      have h2 : fderiv ℝ F x = 0 := by
        rw [(hF0 x hx).fderiv_eq]; exact fderiv_const_apply _
      rw [h1, h2]
      simp
  have h5 := integral_mono (i3.const_mul (Real.pi ^ 2)) (i1.sub i2) key
  rw [integral_const_mul, integral_sub' i1 i2, integral_fderiv_zero hF hFc, sub_zero] at h5
  exact h5

/-- The sharp Poincaré inequality in the cube: `π² |ψ|² ≤ |∂_α ψ|²` for each coordinate. -/
theorem poincare_cube (i : Fin N) (ψ : Wave N d) (g : Fin 3 → Wave N d) (h : IsGradient unitCube i ψ g) (α : Fin 3) :
    Real.pi ^ 2 * normSq ψ ≤ normSq (g α) := by
  obtain ⟨hψ, hg, φ, hφ, h1, h2⟩ := h
  have h3 := (normSq_lim hψ (fun n ↦ tst_isL2 (hφ n)) h1).const_mul (Real.pi ^ 2)
  have h4 := normSq_lim (hg α) (fun n ↦ tst_partialD_isL2 (hφ n) i α) (h2 α)
  refine le_of_tendsto_of_tendsto' h3 h4 fun n ↦ ?_
  unfold normSq
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦ poincare_one i α (hφ n s).1 (hφ n s).2.1 (hφ n s).2.2

/-! ### The orbital of one coordinate and its approximation -/

/-- The lowest orbital `√2 sin (π t)` of the interval, zero outside. -/
private def orb : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun t ↦ √2 * Real.sin (Real.pi * t)

/-- Its derivative inside the interval, zero outside. -/
private def dorb : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun t ↦ √2 * (Real.pi * Real.cos (Real.pi * t))

/-- The argument of the cut-off. -/
private def cutArg (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ) + 1) * (t * (1 - t)) - 1

/-- A smooth function with compact support in the interval, near `orb`. -/
private def orbN (n : ℕ) (t : ℝ) : ℝ := √2 * Real.sin (Real.pi * t) * Real.smoothTransition (cutArg n t)

/-- The derivative of `orbN`. -/
private def dorbN (n : ℕ) (t : ℝ) : ℝ :=
  √2 * (Real.pi * Real.cos (Real.pi * t)) * Real.smoothTransition (cutArg n t) +
    √2 * Real.sin (Real.pi * t) * (deriv Real.smoothTransition (cutArg n t) * (((n : ℝ) + 1) * (1 - 2 * t)))

private lemma st_deriv_lt {u : ℝ} (hu : u < 0) : deriv Real.smoothTransition u = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ 0 := by
    filter_upwards [Iio_mem_nhds hu] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq]; simp

private lemma st_deriv_gt {u : ℝ} (hu : 1 < u) : deriv Real.smoothTransition u = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 u] fun _ ↦ 1 := by
    filter_upwards [Ioi_mem_nhds hu] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq]; simp

private lemma st_deriv_cont : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)

private lemma st_deriv_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |deriv Real.smoothTransition u| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn st_deriv_cont.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M, hM0, fun u ↦ ?_⟩
  rcases lt_or_ge u 0 with h | h
  · simpa [st_deriv_lt h] using hM0
  rcases lt_or_ge 1 u with h' | h'
  · simpa [st_deriv_gt h'] using hM0
  exact hM u ⟨h, h'⟩

private lemma cutArg_contDiff (n : ℕ) : ContDiff ℝ ∞ (cutArg n) := by
  unfold cutArg; fun_prop

private lemma cutArg_hasDerivAt (n : ℕ) (t : ℝ) : HasDerivAt (cutArg n) (((n : ℝ) + 1) * (1 - 2 * t)) t := by
  have h := (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul ((n : ℝ) + 1)).sub_const 1
  exact h.congr_deriv (by simp only [id]; ring)

private lemma sinpi_hasDerivAt (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ √2 * Real.sin (Real.pi * t)) (√2 * (Real.pi * Real.cos (Real.pi * t))) t := by
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi t := by simpa using (hasDerivAt_id t).const_mul Real.pi
  convert h2.sin.const_mul √2 using 1
  ring

private lemma orbN_contDiff (n : ℕ) : ContDiff ℝ ∞ (orbN n) := by
  unfold orbN
  refine ContDiff.mul ?_ (Real.smoothTransition.contDiff.comp (cutArg_contDiff n))
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma orbN_hasDerivAt (n : ℕ) (t : ℝ) : HasDerivAt (orbN n) (dorbN n t) t := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (cutArg n t)) (cutArg n t) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  exact (sinpi_hasDerivAt t).mul (h1.comp t (cutArg_hasDerivAt n t))

private lemma orbN_zero {n : ℕ} {t : ℝ} (h : cutArg n t ≤ 0) : orbN n t = 0 := by
  simp [orbN, Real.smoothTransition.zero_of_nonpos h]

private lemma dorbN_zero {n : ℕ} {t : ℝ} (h : cutArg n t < 0) : dorbN n t = 0 := by
  simp [dorbN, Real.smoothTransition.zero_of_nonpos h.le, st_deriv_lt h]

private lemma cutArg_neg {n : ℕ} {t : ℝ} (h : t ∉ Ioo (0 : ℝ) 1) : cutArg n t < 0 := by
  have h1 : t * (1 - t) ≤ 0 := by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h <;> nlinarith
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  unfold cutArg
  nlinarith [mul_nonneg h2.le (neg_nonneg.2 h1)]

private lemma sin_le_two {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : |Real.sin (Real.pi * t)| ≤ 2 * Real.pi * (t * (1 - t)) := by
  have hp := Real.pi_pos
  rw [abs_of_pos (sin_pos_of ht)]
  rcases le_total t (1 / 2) with h | h
  · have h1 : Real.sin (Real.pi * t) ≤ Real.pi * t := Real.sin_le (mul_pos hp ht.1).le
    nlinarith [mul_nonneg (mul_pos hp ht.1).le (sub_nonneg.2 h)]
  · have h1 : Real.sin (Real.pi * (1 - t)) ≤ Real.pi * (1 - t) := Real.sin_le (mul_pos hp (sub_pos.2 ht.2)).le
    have h2 : Real.sin (Real.pi * (1 - t)) = Real.sin (Real.pi * t) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [h2] at h1
    nlinarith [mul_nonneg (mul_pos hp (sub_pos.2 ht.2)).le (sub_nonneg.2 h)]

private lemma orb_bounds : ∃ C : ℝ, 0 ≤ C ∧ (∀ n t, |orbN n t| ≤ C) ∧ (∀ n t, |dorbN n t| ≤ C) ∧ (∀ t, |orb t| ≤ C) ∧ ∀ t, |dorb t| ≤ C := by
  obtain ⟨M, hM0, hM⟩ := st_deriv_bound
  have hp := Real.pi_pos
  have hs2 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hst : ∀ u, |Real.smoothTransition u| ≤ 1 := fun u ↦ by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg u)]; exact Real.smoothTransition.le_one u
  have hsin : ∀ t : ℝ, |√2 * Real.sin (Real.pi * t)| ≤ √2 := fun t ↦ by
    rw [abs_mul, abs_of_nonneg hs2]
    exact mul_le_of_le_one_right hs2 (Real.abs_sin_le_one _)
  have hcos : ∀ t : ℝ, |√2 * (Real.pi * Real.cos (Real.pi * t))| ≤ √2 * Real.pi := fun t ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg hs2, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hp.le (Real.abs_cos_le_one _)) hs2
  have hC1 : √2 ≤ √2 + √2 * Real.pi + √2 * (4 * Real.pi * M) := by
    have : 0 ≤ √2 * Real.pi := by positivity
    have : 0 ≤ √2 * (4 * Real.pi * M) := by positivity
    linarith
  have hC2 : √2 * Real.pi ≤ √2 + √2 * Real.pi + √2 * (4 * Real.pi * M) := by
    have : 0 ≤ √2 * (4 * Real.pi * M) := by positivity
    linarith
  refine ⟨√2 + √2 * Real.pi + √2 * (4 * Real.pi * M), by positivity, fun n t ↦ ?_, fun n t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · refine le_trans ?_ hC1
    rw [orbN, abs_mul]
    exact (mul_le_mul (hsin t) (hst _) (abs_nonneg _) hs2).trans_eq (mul_one _)
  · by_cases ht : t ∈ Ioo (0 : ℝ) 1
    swap
    · rw [dorbN_zero (cutArg_neg ht), abs_zero]; positivity
    have h1 : |√2 * (Real.pi * Real.cos (Real.pi * t)) * Real.smoothTransition (cutArg n t)| ≤ √2 * Real.pi := by
      rw [abs_mul]
      exact (mul_le_mul (hcos t) (hst _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
    have h2 : |√2 * Real.sin (Real.pi * t) * (deriv Real.smoothTransition (cutArg n t) * (((n : ℝ) + 1) * (1 - 2 * t)))| ≤
        √2 * (4 * Real.pi * M) := by
      by_cases hc : 1 < cutArg n t
      · rw [st_deriv_gt hc]; simp; positivity
      rw [not_lt] at hc
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h3 : ((n : ℝ) + 1) * (t * (1 - t)) ≤ 2 := by unfold cutArg at hc; linarith
      have h4 : |1 - 2 * t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have h5 := sin_le_two ht
      have h6 : 0 ≤ t * (1 - t) := mul_nonneg ht.1.le (sub_nonneg.2 ht.2.le)
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hs2, abs_of_pos hn]
      calc √2 * |Real.sin (Real.pi * t)| * (|deriv Real.smoothTransition (cutArg n t)| * (((n : ℝ) + 1) * |1 - 2 * t|))
          ≤ √2 * (2 * Real.pi * (t * (1 - t))) * (M * (((n : ℝ) + 1) * 1)) := by
            gcongr
            exact hM _
        _ = √2 * (2 * Real.pi * M) * (((n : ℝ) + 1) * (t * (1 - t))) := by ring
        _ ≤ √2 * (2 * Real.pi * M) * 2 := by gcongr
        _ = _ := by ring
    calc |dorbN n t| ≤ √2 * Real.pi + √2 * (4 * Real.pi * M) := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by linarith
  · unfold orb
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]; exact (hsin t).trans hC1
    · rw [indicator_of_notMem ht, abs_zero]; positivity
  · unfold dorb
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht]; exact (hcos t).trans hC2
    · rw [indicator_of_notMem ht, abs_zero]; positivity

private lemma cutArg_large {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∀ᶠ n : ℕ in atTop, 1 < cutArg n t := by
  have h6 : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.2 ht.2)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 / (t * (1 - t)))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have h1 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ h6] at hn₀
  unfold cutArg
  nlinarith

private lemma orbN_tendsto (t : ℝ) : Tendsto (fun n ↦ orbN n t) atTop (𝓝 (orb t)) := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutArg_large ht] with n hn
    rw [orb, indicator_of_mem ht, orbN, Real.smoothTransition.one_of_one_le hn.le, mul_one]
  · simp only [orb, indicator_of_notMem ht, orbN_zero (cutArg_neg ht).le]
    exact tendsto_const_nhds

private lemma dorbN_tendsto (t : ℝ) : Tendsto (fun n ↦ dorbN n t) atTop (𝓝 (dorb t)) := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [cutArg_large ht] with n hn
    rw [dorb, indicator_of_mem ht, dorbN, Real.smoothTransition.one_of_one_le hn.le, st_deriv_gt hn]
    ring
  · simp only [dorb, indicator_of_notMem ht, dorbN_zero (cutArg_neg ht)]
    exact tendsto_const_nhds

private lemma orb_measurable : Measurable orb := by
  refine Measurable.indicator ?_ measurableSet_Ioo
  fun_prop

private lemma dorb_measurable : Measurable dorb := by
  refine Measurable.indicator ?_ measurableSet_Ioo
  fun_prop

private lemma dorbN_continuous (n : ℕ) : Continuous (dorbN n) := by
  have h1 : Continuous (cutArg n) := (cutArg_contDiff n).continuous
  have h2 : Continuous fun t ↦ Real.smoothTransition (cutArg n t) := Real.smoothTransition.continuous.comp h1
  have h3 : Continuous fun t ↦ deriv Real.smoothTransition (cutArg n t) := st_deriv_cont.comp h1
  unfold dorbN
  fun_prop

private lemma orb_integral : ∫ t, orb t ^ 2 = 1 := by
  have h1 : (fun t ↦ orb t ^ 2) = (Ioo (0 : ℝ) 1).indicator fun t ↦ 2 * Real.sin (Real.pi * t) ^ 2 := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp [orb, indicator_of_mem ht, mul_pow]
    · simp [orb, indicator_of_notMem ht]
  have hp := Real.pi_pos.ne'
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ t - Real.sin (Real.pi * t) * Real.cos (Real.pi * t) / Real.pi)]
  · simp
  · intro t _
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi t := by simpa using (hasDerivAt_id t).const_mul Real.pi
    refine ((hasDerivAt_id t).sub ((h2.sin.mul h2.cos).div_const Real.pi)).congr_deriv ?_
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * t)
    field_simp
    linear_combination -h3
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma dorb_integral : ∫ t, dorb t ^ 2 = Real.pi ^ 2 := by
  have h1 : (fun t ↦ dorb t ^ 2) = (Ioo (0 : ℝ) 1).indicator fun t ↦ 2 * Real.pi ^ 2 * Real.cos (Real.pi * t) ^ 2 := by
    ext t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp [dorb, indicator_of_mem ht, mul_pow, mul_assoc]
    · simp [dorb, indicator_of_notMem ht]
  rw [h1, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ Real.pi ^ 2 * t + Real.pi * (Real.sin (Real.pi * t) * Real.cos (Real.pi * t)))]
  · simp
  · intro t _
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi t := by simpa using (hasDerivAt_id t).const_mul Real.pi
    refine (((hasDerivAt_id t).const_mul (Real.pi ^ 2)).add ((h2.sin.mul h2.cos).const_mul Real.pi)).congr_deriv ?_
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * t)
    linear_combination (-Real.pi ^ 2) * h3
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### Products over all coordinates -/

/-- The product of functions of the single coordinates. -/
private def prodF (h : Fin N × Fin 3 → ℝ → ℝ) (x : Config N) : ℝ := ∏ p, h p (x p.1 p.2)

/-- The wave function with the spin label `s₀` and the given product of functions of the single coordinates. -/
private def wv (s₀ : Fin N → Fin d) (h : Fin N × Fin 3 → ℝ → ℝ) : Wave N d :=
  fun s x ↦ if s = s₀ then ((prodF h x : ℝ) : ℂ) else 0

private lemma box_open : IsOpen (box N unitCube) := by
  have h : box N unitCube = ⋂ i : Fin N, (fun x : Config N ↦ x i) ⁻¹' unitCube := by ext x; simp [box]
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦ unitCube_basic.1.preimage (continuous_apply i)

private lemma box_bounded : Bornology.IsBounded (box N unitCube) := by
  have h : box N unitCube = Set.pi univ fun _ ↦ unitCube := by ext x; simp [box]
  rw [h]
  exact Bornology.IsBounded.pi fun _ ↦ unitCube_basic.2.1

private lemma prodF_zero {h : Fin N × Fin 3 → ℝ → ℝ} (h0 : ∀ p t, t ∉ Ioo (0 : ℝ) 1 → h p t = 0) {x : Config N}
    (hx : x ∉ box N unitCube) : prodF h x = 0 := by
  simp only [box, unitCube, mem_ofPred_eq, not_forall] at hx
  obtain ⟨i, α, hx⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ (i, α)) (h0 (i, α) _ hx)

private lemma prodF_measurable {h : Fin N × Fin 3 → ℝ → ℝ} (hm : ∀ p, Measurable (h p)) : Measurable (prodF h) := by
  unfold prodF
  exact Finset.measurable_prod _ fun p _ ↦ (hm p).comp (coord_contDiff p.1 p.2).continuous.measurable

private lemma prodF_bound {h : Fin N × Fin 3 → ℝ → ℝ} {C : ℝ} (hb : ∀ p t, |h p t| ≤ C)
    (h0 : ∀ p t, t ∉ Ioo (0 : ℝ) 1 → h p t = 0) (x : Config N) :
    |prodF h x| ≤ (box N unitCube).indicator (fun _ ↦ C ^ Fintype.card (Fin N × Fin 3)) x := by
  by_cases hx : x ∈ box N unitCube
  · rw [indicator_of_mem hx, prodF, Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun p _ ↦ abs_nonneg _) fun p _ ↦ hb p _).trans_eq ?_
    simp
  · rw [indicator_of_notMem hx, prodF_zero h0 hx, abs_zero]

private lemma prodF_integral (h : Fin N × Fin 3 → ℝ → ℝ) : ∫ x : Config N, prodF h x ^ 2 = ∏ p, ∫ t, h p t ^ 2 := by
  have h1 : ∀ x : Config N, prodF h x ^ 2 = ∏ i, ∏ α, h (i, α) (x i α) ^ 2 := fun x ↦ by
    rw [prodF, ← Finset.prod_pow, Fintype.prod_prod_type]
  simp only [h1]
  rw [integral_fintype_prod_volume_eq_prod (fun (i : Fin N) (y : E3) ↦ ∏ α, h (i, α) (y α) ^ 2), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← integral_fintype_prod_volume_eq_prod (fun (α : Fin 3) (t : ℝ) ↦ h (i, α) t ^ 2)]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun y : Fin 3 → ℝ ↦ ∏ α, h (i, α) (y α) ^ 2)

private lemma wv_normSq (s₀ : Fin N → Fin d) (h : Fin N × Fin 3 → ℝ → ℝ) : normSq (wv s₀ h) = ∏ p, ∫ t, h p t ^ 2 := by
  rw [← prodF_integral, normSq, Finset.sum_eq_single s₀]
  · simp [wv]
  · intro s _ hs; simp [wv, hs]
  · simp

private lemma bounded_memLp {f : Config N → ℂ} {C : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ x, ‖f x‖ ≤ (box N unitCube).indicator (fun _ ↦ C) x) : MemLp f 2 volume := by
  have h1 : MemLp ((box N unitCube).indicator fun _ ↦ C) 2 (volume : Measure (Config N)) :=
    memLp_indicator_const 2 box_open.measurableSet.nullMeasurableSet C (Or.inr box_bounded.measure_lt_top.ne)
  exact h1.mono hf (Eventually.of_forall fun x ↦ (hb x).trans (le_abs_self _))

private lemma l2_lim {F : ℕ → Config N → ℂ} {f : Config N → ℂ} {C : ℝ} (hF : ∀ n, AEStronglyMeasurable (F n) volume)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ n x, ‖F n x‖ ≤ (box N unitCube).indicator (fun _ ↦ C) x)
    (hb' : ∀ x, ‖f x‖ ≤ (box N unitCube).indicator (fun _ ↦ C) x) (hl : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ eLpNorm (F n - f) 2 volume) atTop (𝓝 0) := by
  have h1 : MemLp ((box N unitCube).indicator fun _ ↦ C) 2 (volume : Measure (Config N)) :=
    memLp_indicator_const 2 box_open.measurableSet.nullMeasurableSet C (Or.inr box_bounded.measure_lt_top.ne)
  have h2 : ∀ n, MemLp (F n - f) 2 volume := fun n ↦ (bounded_memLp (hF n) (hb n)).sub (bounded_memLp hf hb')
  have h3 : Tendsto (fun n ↦ ∫ x, ‖(F n - f) x‖ ^ 2) atTop (𝓝 (∫ _x : Config N, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * (box N unitCube).indicator (fun _ ↦ C) x ^ 2)
      (fun n ↦ (h2 n).norm.integrable_sq.aestronglyMeasurable) (h1.integrable_sq.const_mul 4) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have h4 : ‖(F n - f) x‖ ≤ 2 * (box N unitCube).indicator (fun _ ↦ C) x := by
        refine (norm_sub_le _ _).trans ?_
        linarith [hb n x, hb' x]
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖(F n - f) x‖ ^ 2 ≤ (2 * (box N unitCube).indicator (fun _ ↦ C) x) ^ 2 := by gcongr
        _ = _ := by ring
    · have h5 := ((hl x).sub_const (f x)).norm.pow 2
      simpa using h5
  have h6 : ∀ n, eLpNorm (F n - f) 2 volume = ENNReal.ofReal (√(∫ x, ‖(F n - f) x‖ ^ 2)) := fun n ↦ by
    rw [int_sq_eq (h2 n), Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (h2 n).ne]
  simp only [h6]
  simpa using ENNReal.tendsto_ofReal h3.sqrt

/-- The lowest orbital, and its gradient, are limits of test functions. -/
private lemma wv_lim (s₀ : Fin N → Fin d) {hn : ℕ → Fin N × Fin 3 → ℝ → ℝ} {h : Fin N × Fin 3 → ℝ → ℝ} {C : ℝ}
    (hmn : ∀ n p, Measurable (hn n p)) (hm : ∀ p, Measurable (h p)) (hbn : ∀ n p t, |hn n p t| ≤ C) (hb : ∀ p t, |h p t| ≤ C)
    (h0n : ∀ n p t, t ∉ Ioo (0 : ℝ) 1 → hn n p t = 0) (h0 : ∀ p t, t ∉ Ioo (0 : ℝ) 1 → h p t = 0)
    (hl : ∀ p t, Tendsto (fun n ↦ hn n p t) atTop (𝓝 (h p t))) (s : Fin N → Fin d) :
    MemLp (wv s₀ h s) 2 volume ∧ Tendsto (fun n ↦ eLpNorm (wv s₀ (hn n) s - wv s₀ h s) 2 volume) atTop (𝓝 0) := by
  by_cases hs : s = s₀
  swap
  · have h1 : ∀ h : Fin N × Fin 3 → ℝ → ℝ, (wv s₀ h : Wave N d) s = 0 := fun h ↦ by ext x; simp [wv, hs]
    simp [h1]
  have h1 : ∀ h : Fin N × Fin 3 → ℝ → ℝ, (wv s₀ h : Wave N d) s = fun x ↦ ((prodF h x : ℝ) : ℂ) := fun h ↦ by ext x; simp [wv, hs]
  simp only [h1]
  have h2 : ∀ {h : Fin N × Fin 3 → ℝ → ℝ}, (∀ p, Measurable (h p)) →
      AEStronglyMeasurable (fun x : Config N ↦ ((prodF h x : ℝ) : ℂ)) volume := fun hm ↦
    (Complex.measurable_ofReal.comp (prodF_measurable hm)).aestronglyMeasurable
  have h3 : ∀ {h : Fin N × Fin 3 → ℝ → ℝ}, (∀ p t, |h p t| ≤ C) → (∀ p t, t ∉ Ioo (0 : ℝ) 1 → h p t = 0) → ∀ x : Config N,
      ‖((prodF h x : ℝ) : ℂ)‖ ≤ (box N unitCube).indicator (fun _ ↦ C ^ Fintype.card (Fin N × Fin 3)) x := fun hb h0 x ↦ by
    rw [Complex.norm_real]; exact prodF_bound hb h0 x
  refine ⟨bounded_memLp (h2 hm) (h3 hb h0), l2_lim (fun n ↦ h2 (hmn n)) (h2 hm) (fun n ↦ h3 (hbn n) (h0n n)) (h3 hb h0) fun x ↦ ?_⟩
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  exact tendsto_finsetProd _ fun p _ ↦ hl p _

private lemma prodF_contDiff {h : Fin N × Fin 3 → ℝ → ℝ} (hc : ∀ p, ContDiff ℝ ∞ (h p)) :
    ContDiff ℝ ∞ (fun x : Config N ↦ ((prodF h x : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ ∞ (fun x : Config N ↦ ∏ p, h p (x p.1 p.2)) :=
    contDiff_prod fun p _ ↦ (hc p).comp (coord_contDiff p.1 p.2)
  exact Complex.ofRealCLM.contDiff.comp h1

private lemma prodF_line (a : ℝ → ℝ) (i : Fin N) (α : Fin 3) (x : Config N) (t : ℝ) :
    prodF (fun _ ↦ a) (x + t • dirc i α) = a (x i α + t) * ∏ p ∈ Finset.univ.erase (i, α), a (x p.1 p.2) := by
  rw [prodF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, α))]
  congr 1
  · simp [dirc]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hne : p ≠ (i, α) := Finset.ne_of_mem_erase hp
    obtain ⟨j, β⟩ := p
    congr 1
    by_cases hi : j = i
    · subst hi
      have hα : β ≠ α := fun h ↦ hne (by rw [h])
      simp [dirc, hα]
    · simp [dirc, Pi.single_eq_of_ne hi]

private lemma prodF_fderiv {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ∀ t, HasDerivAt a (b t) t) (i : Fin N) (α : Fin 3) (x : Config N) :
    fderiv ℝ (fun x : Config N ↦ ((prodF (fun _ ↦ a) x : ℝ) : ℂ)) x (dirc i α) =
      ((prodF (Function.update (fun _ ↦ a) (i, α) b) x : ℝ) : ℂ) := by
  have hd : DifferentiableAt ℝ (fun x : Config N ↦ ((prodF (fun _ ↦ a) x : ℝ) : ℂ)) x :=
    (prodF_contDiff fun _ ↦ ha).differentiable (by simp) x
  rw [← hd.lineDeriv_eq_fderiv]
  have h2 : HasDerivAt (fun t : ℝ ↦ ((prodF (fun _ ↦ a) (x + t • dirc i α) : ℝ) : ℂ))
      ((b (x i α) * ∏ p ∈ Finset.univ.erase (i, α), a (x p.1 p.2) : ℝ) : ℂ) 0 := by
    simp only [prodF_line]
    refine HasDerivAt.ofReal_comp ?_
    have h3 : HasDerivAt (fun t : ℝ ↦ x i α + t) 1 0 := (hasDerivAt_id 0).const_add _
    have h4 : HasDerivAt a (b (x i α)) (x i α + 0) := by simpa using hb (x i α)
    simpa using (h4.comp 0 h3).mul_const _
  rw [lineDeriv, h2.deriv, prodF, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, α))]
  simp only [Function.update_self]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]

private lemma prodF_support (n : ℕ) :
    ∃ K : Set (Config N), IsCompact K ∧ K ⊆ box N unitCube ∧ Function.support (prodF (N := N) fun _ ↦ orbN n) ⊆ K := by
  have hsub : {x : Config N | ∀ i α, 0 ≤ cutArg n (x i α)} ⊆ box N unitCube := by
    intro x hx i α
    by_contra hc
    exact absurd (hx i α) (not_le.2 (cutArg_neg hc))
  refine ⟨{x | ∀ i α, 0 ≤ cutArg n (x i α)}, Metric.isCompact_of_isClosed_isBounded ?_ (box_bounded.subset hsub), hsub, fun x hx ↦ ?_⟩
  · have h1 : {x : Config N | ∀ i α, 0 ≤ cutArg n (x i α)} = ⋂ i, ⋂ α, (fun x : Config N ↦ cutArg n (x i α)) ⁻¹' Ici 0 := by
      ext x; simp
    rw [h1]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun α ↦
      isClosed_Ici.preimage ((cutArg_contDiff n).continuous.comp (coord_contDiff i α).continuous)
  · by_contra hc
    simp only [mem_ofPred_eq, not_forall, not_le] at hc
    obtain ⟨i, α, hc⟩ := hc
    exact hx (Finset.prod_eq_zero (Finset.mem_univ (i, α)) (orbN_zero hc.le))

private lemma wv_self (s₀ : Fin N → Fin d) (h : Fin N × Fin 3 → ℝ → ℝ) :
    (wv s₀ h : Wave N d) s₀ = fun x ↦ ((prodF h x : ℝ) : ℂ) := by
  ext x; simp [wv]

private lemma wv_other {s₀ s : Fin N → Fin d} (hs : s ≠ s₀) (h : Fin N × Fin 3 → ℝ → ℝ) : (wv s₀ h : Wave N d) s = fun _ ↦ 0 := by
  ext x; simp [wv, hs]

private lemma wv_test (s₀ : Fin N → Fin d) (n : ℕ) : IsTest unitCube (wv s₀ (fun _ ↦ orbN n) : Wave N d) := by
  intro s
  by_cases hs : s = s₀
  · subst hs
    rw [wv_self]
    obtain ⟨K, hK, hKb, hsK⟩ := prodF_support (N := N) n
    have h2 : Function.support (fun x : Config N ↦ ((prodF (fun _ ↦ orbN n) x : ℝ) : ℂ)) ⊆ K := fun x hx ↦
      hsK (by simpa [Function.mem_support] using hx)
    exact ⟨prodF_contDiff fun _ ↦ orbN_contDiff n, HasCompactSupport.of_support_subset_isCompact hK h2,
      (closure_minimal h2 hK.isClosed).trans hKb⟩
  · rw [wv_other hs]
    refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
    have h3 : tsupport (fun _ : Config N ↦ (0 : ℂ)) = ∅ := tsupport_eq_empty_iff.2 rfl
    rw [h3]; exact empty_subset _

private lemma wv_partialD (s₀ : Fin N → Fin d) (n : ℕ) (i : Fin N) (α : Fin 3) :
    partialD i α (wv s₀ (fun _ ↦ orbN n) : Wave N d) = wv s₀ (Function.update (fun _ ↦ orbN n) (i, α) (dorbN n)) := by
  funext s x
  by_cases hs : s = s₀
  · subst hs
    rw [partialD, wv_self, wv_self]
    exact prodF_fderiv (orbN_contDiff n) (orbN_hasDerivAt n) i α x
  · rw [partialD, wv_other hs, wv_other hs]
    simp

private lemma upd_all {ι : Type*} [DecidableEq ι] {P : (ℝ → ℝ) → Prop} {a b : ℝ → ℝ} (ha : P a) (hb : P b) (q p : ι) :
    P (Function.update (fun _ ↦ a) q b p) := by
  by_cases h : p = q
  · subst h; rwa [Function.update_self]
  · rwa [Function.update_of_ne h]

private lemma orb_out {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : orb t = 0 := indicator_of_notMem ht _

private lemma dorb_out {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) : dorb t = 0 := indicator_of_notMem ht _

/-- The lowest orbital is in the form domain. -/
private lemma orbital_gradient (s₀ : Fin N → Fin d) (i : Fin N) :
    IsGradient unitCube i (wv s₀ (fun _ ↦ orb) : Wave N d) (fun α ↦ wv s₀ (Function.update (fun _ ↦ orb) (i, α) dorb)) := by
  obtain ⟨C, hC, b1, b2, b3, b4⟩ := orb_bounds
  have l1 := fun s ↦ wv_lim (N := N) (d := d) s₀ (hn := fun n _ ↦ orbN n) (h := fun _ ↦ orb) (C := C)
    (fun n _ ↦ (orbN_contDiff n).continuous.measurable) (fun _ ↦ orb_measurable) (fun n _ ↦ b1 n) (fun _ ↦ b3)
    (fun n _ t ht ↦ orbN_zero (cutArg_neg ht).le) (fun _ t ht ↦ orb_out ht) (fun _ ↦ orbN_tendsto) s
  have l2 := fun α s ↦ wv_lim (N := N) (d := d) s₀ (hn := fun n ↦ Function.update (fun _ ↦ orbN n) (i, α) (dorbN n))
    (h := Function.update (fun _ ↦ orb) (i, α) dorb) (C := C)
    (fun n ↦ upd_all (P := Measurable) (orbN_contDiff n).continuous.measurable (dorbN_continuous n).measurable _)
    (upd_all (P := Measurable) orb_measurable dorb_measurable _)
    (fun n ↦ upd_all (P := fun a ↦ ∀ t, |a t| ≤ C) (b1 n) (b2 n) _) (upd_all (P := fun a ↦ ∀ t, |a t| ≤ C) b3 b4 _)
    (fun n ↦ upd_all (P := fun a ↦ ∀ t, t ∉ Ioo (0 : ℝ) 1 → a t = 0) (fun t ht ↦ orbN_zero (cutArg_neg ht).le)
      (fun t ht ↦ dorbN_zero (cutArg_neg ht)) _)
    (upd_all (P := fun a ↦ ∀ t, t ∉ Ioo (0 : ℝ) 1 → a t = 0) (fun t ht ↦ orb_out ht) (fun t ht ↦ dorb_out ht) _)
    (fun p t ↦ by
      by_cases h : p = (i, α)
      · subst h; simpa only [Function.update_self] using dorbN_tendsto t
      · simpa only [Function.update_of_ne h] using orbN_tendsto t) s
  refine ⟨fun s ↦ (l1 s).1, fun α s ↦ (l2 α s).1, fun n ↦ wv s₀ (fun _ ↦ orbN n), fun n ↦ wv_test s₀ n, fun s ↦ (l1 s).2, fun α s ↦ ?_⟩
  simp only [wv_partialD]
  exact (l2 α s).2

private lemma orbital_normSq (s₀ : Fin N → Fin d) : normSq (wv s₀ (fun _ ↦ orb) : Wave N d) = 1 := by
  simp [wv_normSq, orb_integral]

private lemma orbital_gradient_normSq (s₀ : Fin N → Fin d) (i : Fin N) (α : Fin 3) :
    normSq (wv s₀ (Function.update (fun _ ↦ orb) (i, α) dorb) : Wave N d) = Real.pi ^ 2 := by
  rw [wv_normSq, Finset.prod_eq_single (i, α)]
  · rw [Function.update_self, dorb_integral]
  · intro p _ hp; rw [Function.update_of_ne hp, orb_integral]
  · simp

/-! ### States -/

private lemma ip_self (ψ : Wave N d) : ip ψ ψ = ((normSq ψ : ℝ) : ℂ) := by
  unfold ip normSq
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Complex.conj_mul']

private lemma normSq_one {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {k : ℕ}
    (hk : ϱ.weight k ≠ 0) : normSq (ϱ.wave k) = 1 := by
  have h := hϱ.orthonormal k k hk hk
  rw [ite_eq_left rfl, ip_self] at h
  exact_mod_cast h

private lemma mass_pos' (sys : Matter N) (i : Fin N) : 0 < sys.m i := sys.mass_pos _

/-- Every state in the cube has at least the kinetic energy of the lowest orbital. -/
private lemma kinetic_ge {sys : Matter N} {ϱ : MixedState N sys.d} (hϱ : IsState sys unitCube ϱ) {i : Fin N} {K : ℝ}
    (hK : IsKineticEnergy .nonrelativistic sys unitCube ϱ i K) : sys.hbar ^ 2 * (3 * Real.pi ^ 2) / (2 * sys.m i) ≤ K := by
  obtain ⟨g, hg, hs⟩ := hK
  have hm := mass_pos' sys i
  have h1 := hϱ.weight_sum.mul_right (sys.hbar ^ 2 * (3 * Real.pi ^ 2) / (2 * sys.m i))
  rw [one_mul] at h1
  refine hasSum_le (fun k ↦ ?_) h1 hs
  by_cases hk : ϱ.weight k = 0
  · simp [hk]
  refine mul_le_mul_of_nonneg_left ?_ (hϱ.weight_nonneg k)
  have h2 : ∀ α, Real.pi ^ 2 ≤ normSq (g k α) := fun α ↦ by
    have h3 := poincare_cube i (ϱ.wave k) (g k) (hg k) α
    rwa [normSq_one hϱ hk, mul_one] at h3
  have h4 : 3 * Real.pi ^ 2 ≤ ∑ α, normSq (g k α) := by
    rw [Fin.sum_univ_three]; linarith [h2 0, h2 1, h2 2]
  gcongr

/-- The pure state of the wave function `ψ`. -/
private def pureState (ψ : Wave N d) : MixedState N d where
  weight := fun k ↦ if k = 0 then 1 else 0
  wave := fun k ↦ if k = 0 then ψ else 0

private lemma pure_hasSum (ψ : Wave N d) (X : ℕ → ℝ) : HasSum (fun k ↦ (pureState ψ).weight k * X k) (X 0) := by
  have h := hasSum_single (f := fun k ↦ (pureState ψ).weight k * X k) 0 (fun k hk ↦ by simp [pureState, hk])
  simpa [pureState] using h

private lemma zero_gradient (D : Set E3) (i : Fin N) : IsGradient D i (0 : Wave N d) (fun _ ↦ 0) := by
  have h0 : ∀ α, partialD i α (0 : Wave N d) = 0 := fun α ↦ by
    funext s x
    have h1 : (0 : Wave N d) s = fun _ ↦ 0 := rfl
    rw [partialD, h1]
    simp
  have h2 : IsL2 (0 : Wave N d) := fun s ↦ MemLp.zero
  refine ⟨h2, fun _ ↦ h2, fun _ ↦ 0, fun _ s ↦ ⟨contDiff_const (c := (0 : ℂ)), HasCompactSupport.zero, ?_⟩, fun s ↦ by simp, fun α s ↦ by simp [h0]⟩
  have h3 : tsupport ((0 : Wave N d) s) = ∅ := tsupport_eq_empty_iff.2 rfl
  rw [h3]; exact empty_subset _

private lemma pure_kinetic (sys : Matter N) (s₀ : Fin N → Fin sys.d) (i : Fin N) :
    IsKineticEnergy .nonrelativistic sys unitCube (pureState (wv s₀ fun _ ↦ orb)) i (sys.hbar ^ 2 * (3 * Real.pi ^ 2) / (2 * sys.m i)) := by
  refine ⟨fun k α ↦ if k = 0 then wv s₀ (Function.update (fun _ ↦ orb) (i, α) dorb) else 0, fun k ↦ ?_, ?_⟩
  · by_cases hk : k = 0
    · subst hk; simpa [pureState] using orbital_gradient s₀ i
    · simpa [pureState, hk] using zero_gradient unitCube i
  · convert pure_hasSum (wv s₀ fun _ ↦ orb) _ using 1
    simp [orbital_gradient_normSq]

private lemma wv_zero_out (s₀ s : Fin N → Fin d) {x : Config N} (hx : x ∉ box N unitCube) : wv s₀ (fun _ ↦ orb) s x = 0 := by
  by_cases hs : s = s₀
  · subst hs
    rw [wv_self]
    simp [prodF_zero (h := fun _ ↦ orb) (fun _ t ht ↦ orb_out ht) hx]
  · rw [wv_other hs]

/-- Two particles of different kinds in the lowest orbital are in a state. -/
private lemma pure_isState (sys : Matter 2) (hkind : sys.kind 0 ≠ sys.kind 1) (s₀ : Fin 2 → Fin sys.d) (hs₀ : ∀ i, (s₀ i : ℕ) = 0) :
    IsState sys unitCube (pureState (wv s₀ fun _ ↦ orb)) where
  weight_nonneg k := by
    simp only [pureState]; split_ifs <;> simp
  weight_sum := hasSum_ite_eq 0 1
  isL2 k := by
    by_cases hk : k = 0
    · simpa [pureState, hk] using (orbital_gradient s₀ 0).1
    · simpa [pureState, hk] using (zero_gradient (N := 2) (d := sys.d) unitCube 0).1
  orthonormal k l hk hl := by
    have hk' : k = 0 := by by_contra h; exact hk (by simp [pureState, h])
    have hl' : l = 0 := by by_contra h; exact hl (by simp [pureState, h])
    subst hk'; subst hl'
    simp [pureState, ip_self, orbital_normSq]
  support k s := by
    refine Eventually.of_forall fun x hx ↦ ?_
    by_cases hk : k = 0
    · simpa [pureState, hk] using wv_zero_out s₀ s hx
    · simp [pureState, hk]
  spin k s hs := by
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hk : k = 0
    · have h1 : s ≠ s₀ := by
        rintro rfl
        obtain ⟨i, hi⟩ := hs
        rw [hs₀ i] at hi
        exact absurd (sys.spinStates_pos (sys.kind i)) (not_lt.2 hi)
      simp [pureState, hk, wv_other h1]
    · simp [pureState, hk]
  exchange k i j hij hkk := by
    exfalso
    fin_cases i <;> fin_cases j <;> simp_all
  zero k hk := by
    have hk' : k ≠ 0 := by rintro rfl; simp [pureState] at hk
    simp [pureState, hk']

/-- The mean of the inverse distance is positive. -/
private lemma pair_pos (s₀ : Fin 2 → Fin d) : 0 < ∑ s, ∫ x : Config 2, ‖(wv s₀ (fun _ ↦ orb) : Wave 2 d) s x‖ ^ 2 / ‖x 0 - x 1‖ := by
  have hint := (coulomb_uncertainty unitCube 0 1 (by decide) _ _ (orbital_gradient (N := 2) (d := d) s₀ 0)).1
  refine Finset.sum_pos' (fun s _ ↦ integral_nonneg fun x ↦ by positivity) ⟨s₀, Finset.mem_univ _, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ by positivity) (hint s₀)]
  have hopen : IsOpen (box 2 unitCube ∩ {x : Config 2 | x 0 ≠ x 1}) :=
    box_open.inter (isOpen_ne_fun (continuous_apply 0) (continuous_apply 1))
  have hne : (box 2 unitCube ∩ {x : Config 2 | x 0 ≠ x 1}).Nonempty := by
    refine ⟨fun j ↦ WithLp.toLp 2 fun _ ↦ if j = 0 then 1 / 3 else 2 / 3, fun j α ↦ ?_, fun h ↦ ?_⟩
    · by_cases hj : j = 0 <;> simp [hj] <;> norm_num
    · have h1 := congrArg (fun y : E3 ↦ y 0) h
      norm_num at h1
  refine (hopen.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro x ⟨hx, hx'⟩
  rw [Function.mem_support, wv_self]
  have h2 : prodF (fun _ ↦ orb) x ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p _ ↦ ?_
    have h3 := hx p.1 p.2
    have h5 : orb (x p.1 p.2) = √2 * Real.sin (Real.pi * x p.1 p.2) := indicator_of_mem h3 _
    beta_reduce
    rw [h5]
    exact mul_ne_zero (by positivity) (sin_pos_of h3).ne'
  have h4 : ‖x 0 - x 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx')
  refine div_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 ?_)) h4
  beta_reduce
  exact_mod_cast h2

private lemma pure_pairMean (s₀ : Fin 2 → Fin d) :
    IsPairMean (pureState (wv s₀ fun _ ↦ orb)) (0 : Fin 2) 1
      (∑ s, ∫ x : Config 2, ‖(wv s₀ (fun _ ↦ orb) : Wave 2 d) s x‖ ^ 2 / ‖x 0 - x 1‖) := by
  refine ⟨fun k s ↦ ?_, ?_⟩
  · by_cases hk : k = 0
    · simpa [pureState, hk] using (coulomb_uncertainty unitCube 0 1 (by decide) _ _ (orbital_gradient (N := 2) (d := d) s₀ 0)).1 s
    · simp [pureState, hk]
  · exact pure_hasSum (wv s₀ fun _ ↦ orb)
      fun k ↦ ∑ s, ∫ x : Config 2, ‖(pureState (wv s₀ fun _ ↦ orb)).wave k s x‖ ^ 2 / ‖x 0 - x 1‖

/-- The state in which both particles are in the lowest orbital of the cube has the lowest kinetic energy, and its Coulomb energy is negative. -/
theorem lowest_orbital (sys : Matter 2) (hkind : sys.kind 0 ≠ sys.kind 1) (hq : sys.q 0 * sys.q 1 < 0) :
    ∃ (k w : ℝ) (ϱ₀ : MixedState 2 sys.d), 0 < w ∧ IsState sys unitCube ϱ₀ ∧ HasEnergies .nonrelativistic sys unitCube ϱ₀ k (-w) ∧
      ∀ ϱ K U, IsState sys unitCube ϱ → HasEnergies .nonrelativistic sys unitCube ϱ K U → k ≤ K := by
  have hd : 0 < sys.d := (sys.spinStates_pos 0).trans_le (sys.spinStates_le 0)
  set s₀ : Fin 2 → Fin sys.d := fun _ ↦ ⟨0, hd⟩ with hs₀
  set A : ℝ := ∑ s, ∫ x : Config 2, ‖(wv s₀ (fun _ ↦ orb) : Wave 2 sys.d) s x‖ ^ 2 / ‖x 0 - x 1‖ with hA
  have hA0 : 0 < A := pair_pos s₀
  have hc : sys.coupling 0 1 < 0 := by
    have h1 : 0 ≤ sys.G * sys.m 0 * sys.m 1 :=
      mul_nonneg (mul_nonneg sys.G_nonneg (mass_pos' sys 0).le) (mass_pos' sys 1).le
    unfold Matter.coupling
    linarith
  refine ⟨∑ i, sys.hbar ^ 2 * (3 * Real.pi ^ 2) / (2 * sys.m i), -(sys.coupling 0 1 * A), pureState (wv s₀ fun _ ↦ orb),
    neg_pos.2 (mul_neg_of_neg_of_pos hc hA0), pure_isState sys hkind s₀ fun _ ↦ rfl,
    ⟨⟨_, fun i ↦ pure_kinetic sys s₀ i, rfl⟩, fun _ _ ↦ A, fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · have h1 : i = 0 ∧ j = 1 := by revert hij; revert i j; decide
    obtain ⟨rfl, rfl⟩ := h1
    exact pure_pairMean s₀
  · have h1 : Finset.Ioi (0 : Fin 2) = {1} := by decide
    have h2 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    rw [Fin.sum_univ_two, h1, h2]
    simp
  · rintro ϱ K U hϱ ⟨⟨k, hk, rfl⟩, -⟩
    exact Finset.sum_le_sum fun i _ ↦ kinetic_ge hϱ (hk i)


end StiffnessLimit
