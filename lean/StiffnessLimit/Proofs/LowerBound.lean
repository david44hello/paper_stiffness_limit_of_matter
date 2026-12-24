/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # The nonrelativistic Hamiltonian is bounded below -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### The regularised field `y / √(|y|² + ε²)` -/

/-- The direction of the coordinate `α` of particle `i`. -/
private def dirv (i : Fin N) (α : Fin 3) : Config N := Pi.single i (EuclideanSpace.single α 1)

/-- The regularised distance. -/
private def rad (i j : Fin N) (ε : ℝ) (x : Config N) : ℝ := √(‖x i - x j‖ ^ 2 + ε ^ 2)

/-- The component `α` of the regularised field. -/
private def field (i j : Fin N) (ε : ℝ) (α : Fin 3) (x : Config N) : ℝ := (x i - x j) α * (rad i j ε x)⁻¹

private lemma rad_arg_pos (i j : Fin N) {ε : ℝ} (hε : 0 < ε) (x : Config N) : 0 < ‖x i - x j‖ ^ 2 + ε ^ 2 := by positivity

private lemma rad_pos (i j : Fin N) {ε : ℝ} (hε : 0 < ε) (x : Config N) : 0 < rad i j ε x :=
  Real.sqrt_pos.2 (rad_arg_pos i j hε x)

private lemma rad_sq (i j : Fin N) {ε : ℝ} (hε : 0 < ε) (x : Config N) : rad i j ε x ^ 2 = ‖x i - x j‖ ^ 2 + ε ^ 2 :=
  Real.sq_sqrt (rad_arg_pos i j hε x).le

private lemma rad_contDiff (i j : Fin N) {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (rad i j ε) := by
  unfold rad
  refine ContDiff.sqrt ?_ fun x ↦ (rad_arg_pos i j hε x).ne'
  exact (((contDiff_apply ℝ (fun _ : Fin N ↦ E3) i).sub (contDiff_apply ℝ (fun _ : Fin N ↦ E3) j)).norm_sq ℝ).add contDiff_const

private lemma field_contDiff (i j : Fin N) {ε : ℝ} (hε : 0 < ε) (α : Fin 3) : ContDiff ℝ ∞ (field i j ε α) := by
  unfold field
  refine ContDiff.mul ?_ ((rad_contDiff i j hε).inv fun x ↦ (rad_pos i j hε x).ne')
  exact (EuclideanSpace.proj α : E3 →L[ℝ] ℝ).contDiff.comp ((contDiff_apply ℝ (fun _ : Fin N ↦ E3) i).sub (contDiff_apply ℝ (fun _ : Fin N ↦ E3) j))

private lemma field_fderiv {i j : Fin N} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (α : Fin 3) (x : Config N) :
    fderiv ℝ (field i j ε α) x (dirv i α) = (rad i j ε x)⁻¹ - ((x i - x j) α) ^ 2 * (rad i j ε x)⁻¹ ^ 3 := by
  have hr := rad_pos i j hε x
  have hP : HasFDerivAt (fun x : Config N ↦ x i - x j)
      ((ContinuousLinearMap.proj i : Config N →L[ℝ] E3) - ContinuousLinearMap.proj j) x :=
    (hasFDerivAt_apply i x).sub (hasFDerivAt_apply j x)
  have h1 := (hP.norm_sq.add_const (ε ^ 2)).sqrt (rad_arg_pos i j hε x).ne'
  have h2 := (hasDerivAt_inv (show √(‖x i - x j‖ ^ 2 + ε ^ 2) ≠ 0 from hr.ne')).comp_hasFDerivAt x h1
  have h3 := ((EuclideanSpace.proj α : E3 →L[ℝ] ℝ).hasFDerivAt.comp x hP).mul h2
  have h4 : HasFDerivAt (field i j ε α) _ x := h3
  have hd : (dirv i α : Config N) i - (dirv i α : Config N) j = EuclideanSpace.single α 1 := by
    simp [dirv, Pi.single_eq_of_ne hij.symm]
  rw [h4.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    sub_apply, ContinuousLinearMap.proj_apply, hd, Function.comp_apply, smul_eq_mul]
  have hin : (innerSL ℝ (x i - x j)) (EuclideanSpace.single α (1 : ℝ)) = (x i - x j) α := by
    simp [EuclideanSpace.inner_single_right]
  have hpr : (EuclideanSpace.proj α : E3 →L[ℝ] ℝ) (EuclideanSpace.single α (1 : ℝ)) = 1 := by simp
  have hpr' : (EuclideanSpace.proj α : E3 →L[ℝ] ℝ) (x i - x j) = (x i - x j) α := rfl
  have hrr : √(‖x i - x j‖ ^ 2 + ε ^ 2) = rad i j ε x := rfl
  simp only [hin, hpr, hpr', hrr, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp
  ring

private lemma div_ge {i j : Fin N} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) (x : Config N) :
    2 * (rad i j ε x)⁻¹ ≤ ∑ α, fderiv ℝ (field i j ε α) x (dirv i α) := by
  have hr := rad_pos i j hε x
  simp only [field_fderiv hij hε]
  have hn : ∑ α, ((x i - x j) α) ^ 2 = ‖x i - x j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hn]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : ‖x i - x j‖ ^ 2 ≤ rad i j ε x ^ 2 := by rw [rad_sq i j hε]; nlinarith [sq_nonneg ε]
  have h2 : ‖x i - x j‖ ^ 2 * (rad i j ε x)⁻¹ ^ 3 ≤ rad i j ε x ^ 2 * (rad i j ε x)⁻¹ ^ 3 := by gcongr
  have h3 : rad i j ε x ^ 2 * (rad i j ε x)⁻¹ ^ 3 = (rad i j ε x)⁻¹ := by field_simp
  linarith

private lemma field_sq_le (i j : Fin N) {ε : ℝ} (hε : 0 < ε) (x : Config N) : ∑ α, field i j ε α x ^ 2 ≤ 1 := by
  have hr := rad_pos i j hε x
  have hn : ∑ α, ((x i - x j) α) ^ 2 = ‖x i - x j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  simp only [field, mul_pow]
  rw [← Finset.sum_mul, hn, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity), rad_sq i j hε]
  nlinarith [sq_nonneg ε]

/-! ### The inequality for one test function -/

private lemma normsq_fderiv {f : Config N → ℂ} (hf : ContDiff ℝ ∞ f) (x v : Config N) :
    fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x v = 2 * inner ℝ (f x) (fderiv ℝ f x v) := by
  have h := ((hf.differentiable (by simp)) x).hasFDerivAt.norm_sq
  rw [h.fderiv]
  simp [two_mul]
  ring

private lemma pointwise_bound (i j : Fin N) {ε : ℝ} (hε : 0 < ε) {f : Config N → ℂ} (hf : ContDiff ℝ ∞ f) (x : Config N) :
    ∑ α, -(field i j ε α x * fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α)) ≤
      2 * (‖f x‖ * √(∑ α, ‖fderiv ℝ f x (dirv i α)‖ ^ 2)) := by
  have h1 : ∀ α, -(field i j ε α x * fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α)) ≤
      2 * ‖f x‖ * (|field i j ε α x| * ‖fderiv ℝ f x (dirv i α)‖) := by
    intro α
    rw [normsq_fderiv hf]
    have h2 := abs_real_inner_le_norm (f x) (fderiv ℝ f x (dirv i α))
    calc -(field i j ε α x * (2 * inner ℝ (f x) (fderiv ℝ f x (dirv i α))))
        ≤ |field i j ε α x * (2 * inner ℝ (f x) (fderiv ℝ f x (dirv i α)))| := neg_le_abs _
      _ = 2 * (|field i j ε α x| * |inner ℝ (f x) (fderiv ℝ f x (dirv i α))|) := by
          rw [abs_mul, abs_mul, abs_two]; ring
      _ ≤ 2 * (|field i j ε α x| * (‖f x‖ * ‖fderiv ℝ f x (dirv i α)‖)) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun α _ ↦ h1 α).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  gcongr
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  simp only [sq_abs]
  have h3 : √(∑ α, field i j ε α x ^ 2) ≤ 1 := Real.sqrt_le_one.2 (field_sq_le i j hε x)
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) h3

private lemma test_one {i j : Fin N} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) {f : Config N → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∫ x, ‖f x‖ ^ 2 / rad i j ε x ≤ ∫ x, ‖f x‖ * √(∑ α, ‖fderiv ℝ f x (dirv i α)‖ ^ 2) := by
  have hF : ContDiff ℝ ∞ (fun x ↦ ‖f x‖ ^ 2) := hf.norm_sq ℝ
  have hFc : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) := by
    have := hc.norm.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
    exact this
  have hdv : ∀ α, Continuous fun x ↦ fderiv ℝ (field i j ε α) x (dirv i α) := fun α ↦
    ((field_contDiff i j hε α).continuous_fderiv (by simp)).clm_apply continuous_const
  have hdF : ∀ α, Continuous fun x ↦ fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α) := fun α ↦
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdf : ∀ α, Continuous fun x ↦ fderiv ℝ f x (dirv i α) := fun α ↦
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : ∀ α, Integrable (fun x ↦ fderiv ℝ (field i j ε α) x (dirv i α) * ‖f x‖ ^ 2) := fun α ↦
    ((hdv α).mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left
  have i2 : ∀ α, Integrable (fun x ↦ field i j ε α x * fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α)) := fun α ↦
    ((field_contDiff i j hε α).continuous.mul (hdF α)).integrable_of_hasCompactSupport (hFc.fderiv_apply ℝ _).mul_left
  have i2' : ∀ α, Integrable (fun x ↦ -(field i j ε α x * fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α))) := fun α ↦ (i2 α).neg
  have i3 : ∀ α, Integrable (fun x ↦ field i j ε α x * ‖f x‖ ^ 2) := fun α ↦
    ((field_contDiff i j hε α).continuous.mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left
  have hrc : Continuous fun x ↦ (rad i j ε x)⁻¹ := (rad_contDiff i j hε).continuous.inv₀ fun x ↦ (rad_pos i j hε x).ne'
  have i4 : Integrable (fun x ↦ 2 * (rad i j ε x)⁻¹ * ‖f x‖ ^ 2) :=
    ((continuous_const.mul hrc).mul hF.continuous).integrable_of_hasCompactSupport hFc.mul_left
  have i5 : Integrable (fun x ↦ 2 * (‖f x‖ * √(∑ α, ‖fderiv ℝ f x (dirv i α)‖ ^ 2))) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact continuous_const.mul (hf.continuous.norm.mul
        (continuous_finsetSum _ fun α _ ↦ (hdf α).norm.pow 2).sqrt)
    · exact (hc.norm.mul_right).mul_left
  have ibp : ∀ α, ∫ x, fderiv ℝ (field i j ε α) x (dirv i α) * ‖f x‖ ^ 2 =
      ∫ x, -(field i j ε α x * fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α)) := by
    intro α
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Config N)))
      (f := field i j ε α) (g := fun x ↦ ‖f x‖ ^ 2) (v := dirv i α) (i1 α) (i2 α) (i3 α)
      (fun x _ ↦ (field_contDiff i j hε α).differentiable (by simp) x) (fun x _ ↦ hF.differentiable (by simp) x)
    rw [integral_neg, this, neg_neg]
  have key : ∫ x, 2 * (rad i j ε x)⁻¹ * ‖f x‖ ^ 2 ≤ ∫ x, 2 * (‖f x‖ * √(∑ α, ‖fderiv ℝ f x (dirv i α)‖ ^ 2)) := by
    calc ∫ x, 2 * (rad i j ε x)⁻¹ * ‖f x‖ ^ 2
        ≤ ∫ x, ∑ α, fderiv ℝ (field i j ε α) x (dirv i α) * ‖f x‖ ^ 2 := by
          refine integral_mono i4 (integrable_finsetSum _ fun α _ ↦ i1 α) fun x ↦ ?_
          simp only [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (div_ge hij hε x) (by positivity)
      _ = ∫ x, ∑ α, -(field i j ε α x * fderiv ℝ (fun x ↦ ‖f x‖ ^ 2) x (dirv i α)) := by
          rw [integral_finsetSum _ fun α _ ↦ i1 α, integral_finsetSum _ fun α _ ↦ i2' α]
          exact Finset.sum_congr rfl fun α _ ↦ ibp α
      _ ≤ _ := integral_mono (integrable_finsetSum _ fun α _ ↦ i2' α) i5 fun x ↦ pointwise_bound i j hε hf x
  rw [integral_const_mul] at key
  have h6 : ∫ x, 2 * (rad i j ε x)⁻¹ * ‖f x‖ ^ 2 = 2 * ∫ x, ‖f x‖ ^ 2 / rad i j ε x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [div_eq_mul_inv]; ring
  rw [h6] at key
  linarith

/-! ### Square integrable functions -/

private lemma integral_sq_eq {f : Config N → ℂ} (hf : MemLp f 2 volume) : ∫ x, ‖f x‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun x ↦ by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

private lemma integral_mul_le_sqrt {f g : Config N → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : ∫ x, f x * g x ≤ √(∫ x, f x ^ 2) * √(∫ x, g x ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure (Config N))) Real.HolderConjugate.two_two
    (Eventually.of_forall hf0) (Eventually.of_forall hg0) (by simpa using hf) (by simpa using hg)
  simpa [Real.sqrt_eq_rpow] using h

private lemma normSq_nonneg (ψ : Wave N d) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun s _ ↦ integral_nonneg fun x ↦ by positivity

private lemma normSq_tendsto {ψ : Wave N d} {φ : ℕ → Wave N d} (hψ : IsL2 ψ) (hφ : ∀ n, IsL2 (φ n))
    (h : ∀ s, Tendsto (fun n ↦ eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ normSq (φ n)) atTop (𝓝 (normSq ψ)) := by
  refine tendsto_finsetSum _ fun s _ ↦ ?_
  simp only [integral_sq_eq (hψ s), fun n ↦ integral_sq_eq (hφ n s)]
  refine Tendsto.pow ?_ 2
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n ↦ φ n s) (fun n ↦ hφ n s) (ψ s) (hψ s)).2 (h s)
  simpa [Lp.norm_toLp] using h1.norm

private lemma test_isL2 {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) : IsL2 φ := fun s ↦
  (hφ s).1.continuous.memLp_of_hasCompactSupport (hφ s).2.1

private lemma test_partialD_isL2 {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (α : Fin 3) :
    IsL2 (partialD i α φ) := fun s ↦
  (((hφ s).1.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport ((hφ s).2.1.fderiv_apply ℝ _)

private lemma test_bound {D : Set E3} {i j : Fin N} (hij : i ≠ j) {ε : ℝ} (hε : 0 < ε) {φ : Wave N d} (hφ : IsTest D φ) :
    ∑ s, ∫ x, ‖φ s x‖ ^ 2 / rad i j ε x ≤ √(normSq φ) * √(∑ α, normSq (partialD i α φ)) := by
  have hdf : ∀ s α, MemLp (partialD i α φ s) 2 volume := fun s α ↦ test_partialD_isL2 hφ i α s
  have hG : ∀ s, MemLp (fun x ↦ √(∑ α, ‖fderiv ℝ (φ s) x (dirv i α)‖ ^ 2)) 2 volume := by
    intro s
    refine Continuous.memLp_of_hasCompactSupport ?_ ?_
    · exact (continuous_finsetSum _ fun α _ ↦
        (((hφ s).1.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).sqrt
    · exact ((hφ s).2.1.fderiv ℝ).comp_left (g := fun L : Config N →L[ℝ] ℂ ↦ √(∑ α, ‖L (dirv i α)‖ ^ 2)) (by simp)
  have hsq : ∀ s, ∫ x, √(∑ α, ‖fderiv ℝ (φ s) x (dirv i α)‖ ^ 2) ^ 2 = ∑ α, ∫ x, ‖partialD i α φ s x‖ ^ 2 := by
    intro s
    rw [← integral_finsetSum _ fun α _ ↦ (hdf s α).norm.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact Real.sq_sqrt (Finset.sum_nonneg fun α _ ↦ by positivity)
  calc ∑ s, ∫ x, ‖φ s x‖ ^ 2 / rad i j ε x
      ≤ ∑ s, √(∫ x, ‖φ s x‖ ^ 2) * √(∑ α, ∫ x, ‖partialD i α φ s x‖ ^ 2) := by
        refine Finset.sum_le_sum fun s _ ↦ (test_one hij hε (hφ s).1 (hφ s).2.1).trans ?_
        rw [← hsq s]
        exact integral_mul_le_sqrt (fun x ↦ norm_nonneg _) (fun x ↦ Real.sqrt_nonneg _) (test_isL2 hφ s).norm (hG s)
    _ ≤ √(∑ s, √(∫ x, ‖φ s x‖ ^ 2) ^ 2) * √(∑ s, √(∑ α, ∫ x, ‖partialD i α φ s x‖ ^ 2) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        have h1 : ∀ s, √(∫ x, ‖φ s x‖ ^ 2) ^ 2 = ∫ x, ‖φ s x‖ ^ 2 := fun s ↦
          Real.sq_sqrt (integral_nonneg fun x ↦ by positivity)
        have h2 : ∀ s, √(∑ α, ∫ x, ‖partialD i α φ s x‖ ^ 2) ^ 2 = ∑ α, ∫ x, ‖partialD i α φ s x‖ ^ 2 := fun s ↦
          Real.sq_sqrt (Finset.sum_nonneg fun α _ ↦ integral_nonneg fun x ↦ by positivity)
        simp only [h1, h2]
        rw [Finset.sum_comm]
        rfl

/-! ### The passage to the limit -/

private lemma common_subseq {ψ : Wave N d} {φ : ℕ → Wave N d} (hψ : IsL2 ψ) (hφ : ∀ n, IsL2 (φ n))
    (h : ∀ s, Tendsto (fun n ↦ eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x, ∀ s, Tendsto (fun n ↦ φ (ns n) s x) atTop (𝓝 (ψ s x)) := by
  have h1 : Tendsto (fun n ↦ eLpNorm ((∑ s, fun x ↦ ‖φ n s x - ψ s x‖) - fun _ ↦ (0 : ℝ)) 2 volume) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n ↦ ∑ s, eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun s _ ↦ h s
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n ↦ zero_le) fun n ↦ ?_
    have h3 : ((∑ s, fun x ↦ ‖φ n s x - ψ s x‖) - fun _ ↦ (0 : ℝ)) = ∑ s, fun x ↦ ‖φ n s x - ψ s x‖ := by
      ext x; simp
    simp only [h3]
    refine (eLpNorm_sum_le (by norm_num)).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun s _ ↦ eLpNorm_norm (φ n s - ψ s) ((hφ n s).aestronglyMeasurable.sub (hψ s).aestronglyMeasurable)
  have h4 := tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero h1
  obtain ⟨ns, hns, hae⟩ := h4.exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae] with x hx s
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hx
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun s ↦ ‖φ (ns n) s x - ψ s x‖) (fun s _ ↦ norm_nonneg _) (Finset.mem_univ s)

private lemma pointwise_liminf (i j : Fin N) (x : Config N) {a : ℕ → (Fin N → Fin d) → ℂ} {b : (Fin N → Fin d) → ℂ}
    (h : ∀ s, Tendsto (fun n ↦ a n s) atTop (𝓝 (b s))) :
    ∑ s, ENNReal.ofReal (‖b s‖ ^ 2 / ‖x i - x j‖) ≤
      liminf (fun n : ℕ ↦ ∑ s, ENNReal.ofReal (‖a n s‖ ^ 2 / rad i j (1 / ((n : ℝ) + 1)) x)) atTop := by
  by_cases h0 : ‖x i - x j‖ = 0
  · simp [h0]
  refine le_of_eq (Tendsto.liminf_eq ?_).symm
  refine tendsto_finsetSum _ fun s _ ↦ ENNReal.tendsto_ofReal ?_
  refine Tendsto.div ((h s).norm.pow 2) ?_ h0
  have h1 : Tendsto (fun n : ℕ ↦ √(‖x i - x j‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 √(‖x i - x j‖ ^ 2 + 0 ^ 2)) :=
    ((tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2))).sqrt
  simpa [rad] using h1

private lemma aemeas_quot (i j : Fin N) {f : Config N → ℂ} (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun x : Config N ↦ ‖f x‖ ^ 2 / ‖x i - x j‖) volume := by
  refine AEMeasurable.aestronglyMeasurable ?_
  refine (hf.norm.aemeasurable.pow_const 2).div (Measurable.aemeasurable ?_)
  exact ((measurable_pi_apply i).sub (measurable_pi_apply j)).norm

private lemma lintegral_bound {D : Set E3} {i j : Fin N} (hij : i ≠ j) {ψ : Wave N d} {g : Fin 3 → Wave N d}
    (h : IsGradient D i ψ g) :
    ∫⁻ x : Config N, ∑ s, ENNReal.ofReal (‖ψ s x‖ ^ 2 / ‖x i - x j‖) ≤
      ENNReal.ofReal (√(normSq ψ) * √(∑ α, normSq (g α))) := by
  obtain ⟨hψ, hg, φ, hφ, h1, h2⟩ := h
  obtain ⟨ns, hns, hae⟩ := common_subseq hψ (fun n ↦ test_isL2 (hφ n)) h1
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n ↦ Nat.one_div_pos_of_nat
  have hB : Tendsto (fun n ↦ √(normSq (φ (ns n))) * √(∑ α, normSq (partialD i α (φ (ns n))))) atTop
      (𝓝 (√(normSq ψ) * √(∑ α, normSq (g α)))) := by
    have h3 := normSq_tendsto hψ (fun n ↦ test_isL2 (hφ n)) h1
    have h4 : Tendsto (fun n ↦ ∑ α, normSq (partialD i α (φ n))) atTop (𝓝 (∑ α, normSq (g α))) :=
      tendsto_finsetSum _ fun α _ ↦ normSq_tendsto (hg α) (fun n ↦ test_partialD_isL2 (hφ n) i α) (h2 α)
    exact (h3.sqrt.mul h4.sqrt).comp hns.tendsto_atTop
  have hcont : ∀ (n : ℕ) s, Continuous fun x : Config N ↦ ‖φ (ns n) s x‖ ^ 2 / rad i j (1 / ((n : ℝ) + 1)) x := fun n s ↦
    ((hφ (ns n) s).1.continuous.norm.pow 2).div (rad_contDiff i j (hε n)).continuous fun x ↦ (rad_pos i j (hε n) x).ne'
  have hint : ∀ (n : ℕ) s, Integrable fun x : Config N ↦ ‖φ (ns n) s x‖ ^ 2 / rad i j (1 / ((n : ℝ) + 1)) x := by
    intro n s
    refine (hcont n s).integrable_of_hasCompactSupport ?_
    refine (hφ (ns n) s).2.1.mono fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [h0])
  calc ∫⁻ x : Config N, ∑ s, ENNReal.ofReal (‖ψ s x‖ ^ 2 / ‖x i - x j‖)
      ≤ ∫⁻ x : Config N, liminf (fun n : ℕ ↦ ∑ s, ENNReal.ofReal (‖φ (ns n) s x‖ ^ 2 / rad i j (1 / ((n : ℝ) + 1)) x)) atTop := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with x hx
        exact pointwise_liminf i j x hx
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x : Config N, ∑ s, ENNReal.ofReal (‖φ (ns n) s x‖ ^ 2 / rad i j (1 / ((n : ℝ) + 1)) x)) atTop :=
        lintegral_liminf_le fun n ↦ Finset.measurable_sum _ fun s _ ↦ (hcont n s).measurable.ennreal_ofReal
    _ ≤ liminf (fun n : ℕ ↦ ENNReal.ofReal (√(normSq (φ (ns n))) * √(∑ α, normSq (partialD i α (φ (ns n)))))) atTop := by
        refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
        have hnn : ∀ s, ∀ x, 0 ≤ ‖φ (ns n) s x‖ ^ 2 / rad i j (1 / ((n : ℝ) + 1)) x := fun s x ↦
          div_nonneg (by positivity) (rad_pos i j (hε n) x).le
        beta_reduce
        rw [lintegral_finsetSum _ fun s _ ↦ (hcont n s).measurable.ennreal_ofReal]
        simp only [fun s ↦ (ofReal_integral_eq_lintegral_ofReal (hint n s) (Eventually.of_forall (hnn s))).symm]
        rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ integral_nonneg (hnn s)]
        exact ENNReal.ofReal_le_ofReal (test_bound hij (hε n) (hφ (ns n)))
    _ = _ := (ENNReal.tendsto_ofReal hB).liminf_eq

/-- `∫ |ψ|² / |x_i - x_j| ≤ |ψ| |∇_i ψ|`, for a function of the form domain; in particular the left side is finite. -/
theorem coulomb_uncertainty (D : Set E3) (i j : Fin N) (hij : i ≠ j) (ψ : Wave N d) (g : Fin 3 → Wave N d) (h : IsGradient D i ψ g) :
    (∀ s, Integrable (fun x : Config N ↦ ‖ψ s x‖ ^ 2 / ‖x i - x j‖)) ∧
      ∑ s, ∫ x : Config N, ‖ψ s x‖ ^ 2 / ‖x i - x j‖ ≤ √(normSq ψ) * √(∑ α, normSq (g α)) := by
  have hb := lintegral_bound hij h
  have hm : ∀ s, AEStronglyMeasurable (fun x : Config N ↦ ‖ψ s x‖ ^ 2 / ‖x i - x j‖) volume := fun s ↦ aemeas_quot i j (h.1 s).aestronglyMeasurable
  have hnn : ∀ s, ∀ x : Config N, 0 ≤ ‖ψ s x‖ ^ 2 / ‖x i - x j‖ := fun s x ↦ by positivity
  rw [lintegral_finsetSum' _ fun s _ ↦ (hm s).aemeasurable.ennreal_ofReal] at hb
  have hint : ∀ s, Integrable (fun x : Config N ↦ ‖ψ s x‖ ^ 2 / ‖x i - x j‖) := by
    intro s
    refine ⟨hm s, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn s))]
    refine lt_of_le_of_lt ?_ (hb.trans_lt ENNReal.ofReal_lt_top)
    exact Finset.single_le_sum (f := fun s ↦ ∫⁻ x : Config N, ENNReal.ofReal (‖ψ s x‖ ^ 2 / ‖x i - x j‖))
      (fun s _ ↦ zero_le) (Finset.mem_univ s)
  refine ⟨hint, ?_⟩
  simp only [fun s ↦ (ofReal_integral_eq_lintegral_ofReal (hint s) (Eventually.of_forall (hnn s))).symm] at hb
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ ↦ integral_nonneg (hnn s)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hb

/-! ### States -/

/-- The mean of `1 / |x_i - x_j|` in one eigenfunction. -/
private def pairOf (ψ : Wave N d) (i j : Fin N) : ℝ := ∑ s, ∫ x : Config N, ‖ψ s x‖ ^ 2 / ‖x i - x j‖

private lemma pairOf_nonneg (ψ : Wave N d) (i j : Fin N) : 0 ≤ pairOf ψ i j :=
  Finset.sum_nonneg fun s _ ↦ integral_nonneg fun x ↦ by positivity

private lemma normSq_eq_one {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {k : ℕ}
    (hk : ϱ.weight k ≠ 0) : normSq (ϱ.wave k) = 1 := by
  have h := hϱ.orthonormal k k hk hk
  rw [ite_eq_left rfl] at h
  have h2 : ip (ϱ.wave k) (ϱ.wave k) = ((normSq (ϱ.wave k) : ℝ) : ℂ) := by
    unfold ip normSq
    push_cast
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [Complex.conj_mul']
  rw [h2] at h
  exact_mod_cast h

/-- The estimate of one term, with a free parameter. -/
private lemma term_bound {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {i j : Fin N} (hij : i ≠ j)
    {g : ℕ → Fin 3 → Wave N sys.d} (hg : ∀ k, IsGradient D i (ϱ.wave k) (g k)) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ϱ.weight k * pairOf (ϱ.wave k) i j ≤
      δ * (ϱ.weight k * ∑ α, normSq (g k α)) + (4 * δ)⁻¹ * ϱ.weight k := by
  by_cases hk : ϱ.weight k = 0
  · simp [hk]
  have h1 := (coulomb_uncertainty D i j hij (ϱ.wave k) (g k) (hg k)).2
  rw [normSq_eq_one hϱ hk, Real.sqrt_one, one_mul] at h1
  have hG : 0 ≤ ∑ α, normSq (g k α) := Finset.sum_nonneg fun α _ ↦ normSq_nonneg _
  have h2 : √(∑ α, normSq (g k α)) ≤ δ * ∑ α, normSq (g k α) + (4 * δ)⁻¹ := by
    have h3 := Real.sq_sqrt hG
    set r := √(∑ α, normSq (g k α))
    rw [← h3]
    have h4 : δ * r ^ 2 + (4 * δ)⁻¹ - r = δ * (r - (2 * δ)⁻¹) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg hδ.le (sq_nonneg (r - (2 * δ)⁻¹))]
  have h5 : pairOf (ϱ.wave k) i j ≤ δ * ∑ α, normSq (g k α) + (4 * δ)⁻¹ := h1.trans h2
  calc _ ≤ ϱ.weight k * (δ * ∑ α, normSq (g k α) + (4 * δ)⁻¹) := mul_le_mul_of_nonneg_left h5 (hϱ.weight_nonneg k)
    _ = _ := by ring

private lemma m_pos (sys : Matter N) (i : Fin N) : 0 < sys.m i := sys.mass_pos _

/-- The sum of the squares of the gradients, from the kinetic energy. -/
private lemma gradient_sum {sys : Matter N} {ϱ : MixedState N sys.d} {i : Fin N} {g : ℕ → Fin 3 → Wave N sys.d} {K : ℝ}
    (hK : HasSum (fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (∑ α, normSq (g k α)) / (2 * sys.m i))) K) :
    HasSum (fun k ↦ ϱ.weight k * ∑ α, normSq (g k α)) (2 * sys.m i / sys.hbar ^ 2 * K) := by
  have hm := m_pos sys i
  have hh := sys.hbar_pos
  convert hK.mul_left (2 * sys.m i / sys.hbar ^ 2) using 1
  ext k
  field_simp

private lemma kinetic_nonneg {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {i : Fin N} {K : ℝ}
    (hK : IsKineticEnergy .nonrelativistic sys D ϱ i K) : 0 ≤ K := by
  obtain ⟨g, -, hs⟩ := hK
  have hm := m_pos sys i
  refine hs.nonneg fun k ↦ mul_nonneg (hϱ.weight_nonneg k) ?_
  exact div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun α _ ↦ normSq_nonneg _)) (by positivity)

/-- The mean of `1 / |x_i - x_j|` exists. -/
private lemma pairMean_exists {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {i j : Fin N}
    (hij : i ≠ j) {K : ℝ} (hK : IsKineticEnergy .nonrelativistic sys D ϱ i K) : ∃ A, IsPairMean ϱ i j A := by
  obtain ⟨g, hg, hs⟩ := hK
  have hsum : Summable fun k ↦ ϱ.weight k * pairOf (ϱ.wave k) i j := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hϱ.weight_nonneg k) (pairOf_nonneg _ i j))
      (fun k ↦ term_bound hϱ hij hg one_pos k) ?_
    exact ((gradient_sum hs).summable.mul_left _).add (hϱ.weight_sum.summable.mul_left _)
  exact ⟨_, fun k s ↦ (coulomb_uncertainty D i j hij (ϱ.wave k) (g k) (hg k)).1 s, hsum.hasSum⟩

/-- The mean of `1 / |x_i - x_j|` is at most a small part of the kinetic energy and a constant. -/
private lemma pairMean_bound {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {i j : Fin N}
    (hij : i ≠ j) {K A : ℝ} (hK : IsKineticEnergy .nonrelativistic sys D ϱ i K) (hA : IsPairMean ϱ i j A) {η : ℝ} (hη : 0 < η) :
    A ≤ η * K + sys.m i / (2 * η * sys.hbar ^ 2) := by
  obtain ⟨g, hg, hs⟩ := hK
  have hm := m_pos sys i
  have hh := sys.hbar_pos
  have hδ : 0 < η * sys.hbar ^ 2 / (2 * sys.m i) := by positivity
  have h1 := hasSum_le (fun k ↦ term_bound hϱ hij hg hδ k) hA.2
    (((gradient_sum hs).mul_left _).add (hϱ.weight_sum.mul_left _))
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- In case (NR) the Hamiltonian of finitely many particles is bounded below in every region. -/
theorem prove_nonrelativistic_bounded_below (sys : Matter N) (Ω : Set E3) : IsBoundedBelow .nonrelativistic sys Ω := by
  intro L _
  set S : ℝ := ∑ i, ∑ j ∈ Finset.Ioi i, |sys.coupling i j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  set η : ℝ := (1 + S)⁻¹ with hηdef
  have hη : 0 < η := by positivity
  refine ⟨-∑ i, ∑ j ∈ Finset.Ioi i, |sys.coupling i j| * (sys.m i / (2 * η * sys.hbar ^ 2)), ?_⟩
  rintro e ⟨ϱ, K, U, hϱ, -, ⟨⟨k, hk, rfl⟩, A, hA, rfl⟩, rfl⟩
  have hrow : ∀ i, (∑ j ∈ Finset.Ioi i, |sys.coupling i j|) * η ≤ 1 := by
    intro i
    have h1 : ∑ j ∈ Finset.Ioi i, |sys.coupling i j| ≤ S :=
      Finset.single_le_sum (f := fun i ↦ ∑ j ∈ Finset.Ioi i, |sys.coupling i j|)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    rw [hηdef, ← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hki := kinetic_nonneg hϱ (hk i)
  have h2 : ∀ j ∈ Finset.Ioi i, -(|sys.coupling i j| * (η * k i + sys.m i / (2 * η * sys.hbar ^ 2))) ≤ sys.coupling i j * A i j := by
    intro j hj
    have hlt : i < j := Finset.mem_Ioi.1 hj
    have hAb := pairMean_bound hϱ hlt.ne (hk i) (hA i j hlt) hη
    have hA0 : 0 ≤ A i j := (hA i j hlt).2.nonneg fun l ↦ mul_nonneg (hϱ.weight_nonneg l) (pairOf_nonneg _ i j)
    have h3 : |sys.coupling i j| * A i j ≤ |sys.coupling i j| * (η * k i + sys.m i / (2 * η * sys.hbar ^ 2)) := by gcongr
    have h4 : -(|sys.coupling i j| * A i j) ≤ sys.coupling i j * A i j := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) hA0
    linarith
  have h5 := Finset.sum_le_sum h2
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at h5
  rw [← Finset.sum_mul]
  have h6 := mul_le_mul_of_nonneg_right (hrow i) hki
  nlinarith

/-- In case (NR) a state with finite kinetic energy has a finite Coulomb energy. -/
theorem prove_nonrelativistic_coulomb_finite (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (k : Fin N → ℝ)
    (hk : ∀ i, IsKineticEnergy .nonrelativistic sys D ϱ i (k i)) : ∃ U, IsCoulombEnergy sys ϱ U := by
  have h : ∀ i j, ∃ A, i < j → IsPairMean ϱ i j A := by
    intro i j
    by_cases hij : i < j
    · obtain ⟨A, hA⟩ := pairMean_exists hϱ hij.ne (hk i)
      exact ⟨A, fun _ ↦ hA⟩
    · exact ⟨0, fun h ↦ absurd h hij⟩
  choose A hA using h
  exact ⟨_, A, hA, rfl⟩


end StiffnessLimit
