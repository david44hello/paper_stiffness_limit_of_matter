/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # The kinetic energy in a bounded region is positive -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma normSq_nonneg (ψ : Wave N d) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun s _ ↦ integral_nonneg fun x ↦ sq_nonneg ‖ψ s x‖

private lemma ip_self_eq_normSq (ψ : Wave N d) : ip ψ ψ = (normSq ψ : ℂ) := by
  simp only [ip, normSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hofReal : (∫ x : Config N, Complex.ofReal (‖ψ s x‖ ^ 2)) =
      Complex.ofReal (∫ x : Config N, ‖ψ s x‖ ^ 2) := by
    have h : (∫ x : Config N, algebraMap ℝ ℂ (‖ψ s x‖ ^ 2)) =
        algebraMap ℝ ℂ (∫ x : Config N, ‖ψ s x‖ ^ 2) := by
      apply integral_ofReal
    simpa using h
  rw [← hofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change conj (ψ s x) * ψ s x = Complex.ofReal (‖ψ s x‖ ^ 2)
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;> simp <;> ring

private lemma hasCompactSupport_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Config N → E} (hf_supp : HasCompactSupport f) (e : Config N) :
    HasCompactSupport (fun x ↦ fderiv ℝ f x e) :=
  HasCompactSupport.of_support_subset_isCompact hf_supp fun x hx ↦ by
    by_contra hnot
    have hev : f =ᶠ[𝓝 x] (fun _ ↦ (0 : E)) :=
      Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnot)
        fun y hy ↦ by by_contra hfy; exact hy (subset_closure hfy)
    have h0 : fderiv ℝ f x = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact hx (by simp [h0])

private lemma memLp_two_of_continuous_hasCompactSupport {f : Config N → ℂ}
    (hcont : Continuous f) (hsupp : HasCompactSupport f) : MemLp f 2 volume := by
  have hsupp2 : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hsupp fun x hx ↦
      subset_tsupport f fun h0 ↦ hx (by simp [h0])
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) volume :=
    (hcont.norm.pow 2).integrable_of_hasCompactSupport hsupp2
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint

private lemma re_inner_toLp_self {u : Config N → ℂ} (hu : MemLp u 2 volume) :
    (inner ℂ (hu.toLp u) (hu.toLp u)).re = ∫ x, ‖u x‖ ^ 2 := by
  have h1 : inner ℂ (hu.toLp u) (hu.toLp u) = ∫ x, inner ℂ ((hu.toLp u) x) ((hu.toLp u) x) := by
    apply L2.inner_def
  have h2 : (∫ x, inner ℂ ((hu.toLp u) x) ((hu.toLp u) x)) =
      ∫ x, Complex.ofReal (‖u x‖ ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx, RCLike.inner_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    apply Complex.ext <;> simp <;> ring
  have h3 : (∫ x, Complex.ofReal (‖u x‖ ^ 2)) = Complex.ofReal (∫ x, ‖u x‖ ^ 2) := by
    have h : (∫ x : Config N, algebraMap ℝ ℂ (‖u x‖ ^ 2)) =
        algebraMap ℝ ℂ (∫ x : Config N, ‖u x‖ ^ 2) := by
      apply integral_ofReal
    simpa using h
  rw [h1, h2, h3, Complex.ofReal_re]

private lemma tendsto_integral_norm_sq {f : ℕ → Config N → ℂ} {h : Config N → ℂ}
    (hf : ∀ n, MemLp (f n) 2 volume) (hh : MemLp h 2 volume)
    (htend : Tendsto (fun n ↦ eLpNorm (f n - h) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ 2) atTop (𝓝 (∫ x, ‖h x‖ ^ 2)) := by
  let F : ℕ → Lp ℂ 2 volume := fun n ↦ (hf n).toLp (f n)
  let H : Lp ℂ 2 volume := hh.toLp h
  have hFH : Tendsto F atTop (𝓝 H) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub : ∀ n, ‖F n - H‖ = (eLpNorm (f n - h) 2 volume).toReal := fun n ↦ by
      rw [Lp.norm_def]
      refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
      filter_upwards [Lp.coeFn_sub (F n) H, (hf n).coeFn_toLp, hh.coeFn_toLp] with x h1 h2 h3
      rw [h1]
      simp only [Pi.sub_apply]
      dsimp only [F, H]
      rw [h2, h3]
    simp_rw [hsub]
    have h0 : Tendsto (fun n ↦ (eLpNorm (f n - h) 2 volume).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend
    rwa [ENNReal.toReal_zero] at h0
  have hinn : Tendsto (fun n ↦ inner ℂ (F n) (F n)) atTop (𝓝 (inner ℂ H H)) :=
    hFH.inner hFH
  have hre : Tendsto (fun n ↦ (inner ℂ (F n) (F n)).re) atTop (𝓝 (inner ℂ H H).re) :=
    (Complex.continuous_re.tendsto _).comp hinn
  have hEqF : (fun n ↦ (inner ℂ (F n) (F n)).re) = (fun n ↦ ∫ x, ‖f n x‖ ^ 2) := by
    ext n; exact re_inner_toLp_self (hf n)
  have hEqH : (inner ℂ H H).re = ∫ x, ‖h x‖ ^ 2 := re_inner_toLp_self hh
  rwa [hEqF, hEqH] at hre

private lemma poincare_real (i : Fin N) (α : Fin 3) (R : ℝ) {u : Config N → ℝ}
    (hu_diff : ContDiff ℝ ∞ u) (hu_supp : HasCompactSupport u)
    (hu_bound : ∀ x, u x ≠ 0 → ‖x i‖ ≤ R) :
    ∫ x, u x ^ 2 ≤
      4 * R ^ 2 * ∫ x, (fderiv ℝ u x (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) ^ 2 := by
  let u₀ : E3 := EuclideanSpace.single α (1 : ℝ)
  let e : Config N := Pi.single i u₀
  let L : Config N →L[ℝ] ℝ :=
    { toFun := fun x ↦ innerSL ℝ u₀ (x i)
      map_add' := fun x y ↦ (innerSL ℝ u₀).map_add (x i) (y i)
      map_smul' := fun c x ↦ by simp
      cont := (innerSL ℝ u₀).continuous.comp (continuous_apply i) }
  let ℓ : Config N → ℝ := L
  let g : Config N → ℝ := fun x ↦ u x ^ 2
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Finset.sum_eq_single α]
    · simp [u₀, Pi.single_apply]
    · intro j _ hj
      simp [u₀, Pi.single_apply, hj, hj.symm]
    · intro h
      exact absurd (Finset.mem_univ α) h
  have hLe : ℓ e = 1 := by
    change ⟪u₀, e i⟫ = 1
    simp only [e, Pi.single_eq_same, real_inner_self_eq_norm_sq, hu₀_norm, one_pow]
  have hL_le : ∀ x, |ℓ x| ≤ ‖x i‖ := fun x ↦ by
    change |⟪u₀, x i⟫| ≤ ‖x i‖
    calc |⟪u₀, x i⟫| ≤ ‖u₀‖ * ‖x i‖ := abs_real_inner_le_norm u₀ (x i)
      _ = ‖x i‖ := by rw [hu₀_norm, one_mul]
  have hℓ_diff : Differentiable ℝ ℓ := L.differentiable
  have hℓ_deriv : ∀ x, fderiv ℝ ℓ x e = 1 := fun x ↦ by
    rw [(L.hasFDerivAt (x := x)).fderiv]
    exact hLe
  have hu_cont : Continuous u := hu_diff.continuous
  have hdu_cont : Continuous (fun x ↦ fderiv ℝ u x e) :=
    (hu_diff.continuous_fderiv (by simp [← WithTop.coe_one])).clm_apply continuous_const
  have hg_diff : Differentiable ℝ g :=
    (hu_diff.pow 2).differentiable (by simp [← WithTop.coe_one])
  have hg_deriv : ∀ x, fderiv ℝ g x e = 2 * u x * fderiv ℝ u x e := fun x ↦ by
    have hu' : HasFDerivAt u (fderiv ℝ u x) x :=
      (hu_diff.differentiable (by simp [← WithTop.coe_one]) x).hasFDerivAt
    have hsq : g = fun y ↦ u y * u y := by ext y; exact sq (u y)
    have hg' : HasFDerivAt g (u x • fderiv ℝ u x + u x • fderiv ℝ u x) x := by
      rw [hsq]; exact hu'.mul hu'
    rw [hg'.fderiv]
    simp [smul_eq_mul]
    ring
  have hsupp_u2 : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hu_supp fun x hx ↦
      subset_tsupport u fun h0 ↦ hx (by simp [g, h0])
  have hu2_int : Integrable g volume :=
    (hu_cont.pow 2).integrable_of_hasCompactSupport hsupp_u2
  have h_int_L'g : Integrable (fun x ↦ fderiv ℝ ℓ x e * g x) volume := by
    simpa [hℓ_deriv] using hu2_int
  have h_int_Lg : Integrable (fun x ↦ ℓ x * g x) volume :=
    (L.continuous.mul (hu_cont.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hu_supp fun x hx ↦
        subset_tsupport u fun h0 ↦ hx (by simp [g, h0]))
  have h_int_prod : Integrable (fun x ↦ ℓ x * (2 * u x * fderiv ℝ u x e)) volume :=
    (L.continuous.mul ((continuous_const.mul hu_cont).mul hdu_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hu_supp fun x hx ↦
        subset_tsupport u fun h0 ↦ hx (by simp [h0]))
  have h_int_Lg' : Integrable (fun x ↦ ℓ x * fderiv ℝ g x e) volume := by
    simpa only [hg_deriv] using h_int_prod
  have hsupp_du : HasCompactSupport (fun x ↦ fderiv ℝ u x e) :=
    hasCompactSupport_fderiv_apply hu_supp e
  have hdu2_int : Integrable (fun x ↦ (fderiv ℝ u x e) ^ 2) volume :=
    (hdu_cont.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hsupp_du fun x hx ↦
        subset_tsupport (fun y ↦ fderiv ℝ u y e) fun h0 ↦ hx (by simp [h0]))
  have h_ibp : ∫ x, ℓ x * fderiv ℝ g x e = -∫ x, fderiv ℝ ℓ x e * g x := by
    have hℓ_diff' : ∀ x ∈ tsupport g, DifferentiableAt ℝ ℓ x := fun x _ ↦ hℓ_diff x
    have hg_diff' : ∀ x ∈ tsupport ℓ, DifferentiableAt ℝ g x := fun x _ ↦ hg_diff x
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;> assumption
  have h1 : ∫ x, u x ^ 2 = ∫ x, -(ℓ x * (2 * u x * fderiv ℝ u x e)) := by
    have hL' : ∫ x, fderiv ℝ ℓ x e * g x = ∫ x, u x ^ 2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [g]
      rw [hℓ_deriv x, one_mul]
    have hLg' : ∫ x, ℓ x * fderiv ℝ g x e = ∫ x, ℓ x * (2 * u x * fderiv ℝ u x e) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [hg_deriv x]
    rw [hL', hLg'] at h_ibp
    rw [integral_neg]
    linarith
  have hpt : ∀ x, -(ℓ x * (2 * u x * fderiv ℝ u x e)) ≤
      (1 / 2 : ℝ) * u x ^ 2 + 2 * R ^ 2 * (fderiv ℝ u x e) ^ 2 := by
    intro x
    by_cases hux : u x = 0
    · simp only [hux, mul_zero, zero_mul, neg_zero]
      positivity
    · have hLx : |ℓ x| ≤ R := (hL_le x).trans (hu_bound x hux)
      have h_abs : -(ℓ x * (2 * u x * fderiv ℝ u x e)) ≤
          2 * R * |u x| * |fderiv ℝ u x e| := by
        calc -(ℓ x * (2 * u x * fderiv ℝ u x e))
            ≤ |ℓ x * (2 * u x * fderiv ℝ u x e)| := neg_le_abs _
          _ = |ℓ x| * (2 * |u x| * |fderiv ℝ u x e|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ R * (2 * |u x| * |fderiv ℝ u x e|) :=
              mul_le_mul_of_nonneg_right hLx (by positivity)
          _ = 2 * R * |u x| * |fderiv ℝ u x e| := by ring
      have h_sq : 2 * R * |u x| * |fderiv ℝ u x e| ≤
          (1 / 2 : ℝ) * |u x| ^ 2 + 2 * R ^ 2 * |fderiv ℝ u x e| ^ 2 := by
        nlinarith [sq_nonneg (|u x| - 2 * R * |fderiv ℝ u x e|)]
      rw [sq_abs, sq_abs] at h_sq
      exact h_abs.trans h_sq
  have h2 : ∫ x, -(ℓ x * (2 * u x * fderiv ℝ u x e)) ≤
      ∫ x, ((1 / 2 : ℝ) * u x ^ 2 + 2 * R ^ 2 * (fderiv ℝ u x e) ^ 2) :=
    integral_mono h_int_prod.neg ((hu2_int.const_mul _).add (hdu2_int.const_mul _)) hpt
  rw [integral_add (hu2_int.const_mul _) (hdu2_int.const_mul _),
    integral_const_mul, integral_const_mul] at h2
  linarith

private lemma poincare_complex (i : Fin N) (α : Fin 3) (R : ℝ) {f : Config N → ℂ}
    (hf_diff : ContDiff ℝ ∞ f) (hf_supp : HasCompactSupport f)
    (hf_bound : ∀ x, f x ≠ 0 → ‖x i‖ ≤ R) :
    ∫ x, ‖f x‖ ^ 2 ≤
      4 * R ^ 2 * ∫ x, ‖fderiv ℝ f x (Pi.single i (EuclideanSpace.single α (1 : ℝ)))‖ ^ 2 := by
  let e : Config N := Pi.single i (EuclideanSpace.single α (1 : ℝ))
  let u : Config N → ℝ := fun x ↦ (f x).re
  let v : Config N → ℝ := fun x ↦ (f x).im
  have hu_diff : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp hf_diff
  have hv_diff : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp hf_diff
  have hu_supp : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hf_supp fun x hx ↦
      subset_tsupport f fun h0 ↦ hx (by simp [u, h0])
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact hf_supp fun x hx ↦
      subset_tsupport f fun h0 ↦ hx (by simp [v, h0])
  have hu_bound : ∀ x, u x ≠ 0 → ‖x i‖ ≤ R := fun x hx ↦
    hf_bound x fun h0 ↦ hx (by simp [u, h0])
  have hv_bound : ∀ x, v x ≠ 0 → ‖x i‖ ≤ R := fun x hx ↦
    hf_bound x fun h0 ↦ hx (by simp [v, h0])
  have hpu := poincare_real i α R hu_diff hu_supp hu_bound
  have hpv := poincare_real i α R hv_diff hv_supp hv_bound
  have hdu : ∀ x, fderiv ℝ u x e = (fderiv ℝ f x e).re := fun x ↦ by
    have hf' : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf_diff.differentiable (by simp [← WithTop.coe_one]) x).hasFDerivAt
    have hu' : HasFDerivAt u (Complex.reCLM.comp (fderiv ℝ f x)) x :=
      Complex.reCLM.hasFDerivAt.comp x hf'
    rw [hu'.fderiv]
    rfl
  have hdv : ∀ x, fderiv ℝ v x e = (fderiv ℝ f x e).im := fun x ↦ by
    have hf' : HasFDerivAt f (fderiv ℝ f x) x :=
      (hf_diff.differentiable (by simp [← WithTop.coe_one]) x).hasFDerivAt
    have hv' : HasFDerivAt v (Complex.imCLM.comp (fderiv ℝ f x)) x :=
      Complex.imCLM.hasFDerivAt.comp x hf'
    rw [hv'.fderiv]
    rfl
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (hu_diff.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hu_supp fun x hx ↦
        subset_tsupport u fun h0 ↦ hx (by simp [h0]))
  have hv2_int : Integrable (fun x ↦ v x ^ 2) volume :=
    (hv_diff.continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hv_supp fun x hx ↦
        subset_tsupport v fun h0 ↦ hx (by simp [h0]))
  have hdu_supp : HasCompactSupport (fun x ↦ fderiv ℝ u x e) :=
    hasCompactSupport_fderiv_apply hu_supp e
  have hdv_supp : HasCompactSupport (fun x ↦ fderiv ℝ v x e) :=
    hasCompactSupport_fderiv_apply hv_supp e
  have hdu2_int : Integrable (fun x ↦ (fderiv ℝ u x e) ^ 2) volume :=
    (((hu_diff.continuous_fderiv (by simp [← WithTop.coe_one])).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hdu_supp fun x hx ↦
        subset_tsupport (fun y ↦ fderiv ℝ u y e) fun h0 ↦ hx (by simp [h0]))
  have hdv2_int : Integrable (fun x ↦ (fderiv ℝ v x e) ^ 2) volume :=
    (((hv_diff.continuous_fderiv (by simp [← WithTop.coe_one])).clm_apply continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hdv_supp fun x hx ↦
        subset_tsupport (fun y ↦ fderiv ℝ v y e) fun h0 ↦ hx (by simp [h0]))
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h_lhs : ∫ x, ‖f x‖ ^ 2 = (∫ x, u x ^ 2) + ∫ x, v x ^ 2 := by
    simp_rw [hnorm_sq]
    exact integral_add hu2_int hv2_int
  have h_rhs : ∫ x, ‖fderiv ℝ f x e‖ ^ 2 =
      (∫ x, (fderiv ℝ u x e) ^ 2) + ∫ x, (fderiv ℝ v x e) ^ 2 := by
    simp_rw [hnorm_sq, ← hdu, ← hdv]
    exact integral_add hdu2_int hdv2_int
  rw [h_lhs, h_rhs, mul_add]
  exact add_le_add hpu hpv

private lemma poincare_test (D : Set E3) (i : Fin N) (α : Fin 3) (R : ℝ)
    (hD : ∀ y ∈ D, ‖y‖ ≤ R) {φ : Wave N d} (hφ : IsTest D φ) :
    normSq φ ≤ 4 * R ^ 2 * normSq (partialD i α φ) := by
  simp only [normSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  exact poincare_complex i α R (hφ s).1 (hφ s).2.1 fun x hx ↦
    hD (x i) ((hφ s).2.2 (subset_tsupport (φ s) hx) i)

private lemma poincare_gradient (D : Set E3) (i : Fin N) (R : ℝ)
    (hD : ∀ y ∈ D, ‖y‖ ≤ R) {ψ : Wave N d} {g : Fin 3 → Wave N d}
    (hg : IsGradient D i ψ g) :
    normSq ψ ≤ 4 * R ^ 2 * ∑ α : Fin 3, normSq (g α) := by
  obtain ⟨hψ_L2, hg_L2, φ, hφ_test, hφ_lim, hdφ_lim⟩ := hg
  have hφ_mem : ∀ n s, MemLp (φ n s) 2 volume := fun n s ↦
    memLp_two_of_continuous_hasCompactSupport (hφ_test n s).1.continuous (hφ_test n s).2.1
  have hdφ_mem : ∀ n s, MemLp (partialD i 0 (φ n) s) 2 volume := fun n s ↦
    memLp_two_of_continuous_hasCompactSupport
      (((hφ_test n s).1.continuous_fderiv (by simp [← WithTop.coe_one])).clm_apply continuous_const)
      (hasCompactSupport_fderiv_apply (hφ_test n s).2.1 _)
  have hlim_ψ : Tendsto (fun n ↦ normSq (φ n)) atTop (𝓝 (normSq ψ)) :=
    tendsto_finset_sum Finset.univ fun s _ ↦
      tendsto_integral_norm_sq (fun n ↦ hφ_mem n s) (hψ_L2 s) (hφ_lim s)
  have hlim_g0 : Tendsto (fun n ↦ 4 * R ^ 2 * normSq (partialD i 0 (φ n))) atTop
      (𝓝 (4 * R ^ 2 * normSq (g 0))) :=
    (tendsto_finset_sum Finset.univ fun s _ ↦
      tendsto_integral_norm_sq (fun n ↦ hdφ_mem n s) (hg_L2 0 s) (hdφ_lim 0 s)).const_mul _
  have h_le0 : normSq ψ ≤ 4 * R ^ 2 * normSq (g 0) :=
    le_of_tendsto_of_tendsto hlim_ψ hlim_g0 (Filter.Eventually.of_forall fun n ↦
      poincare_test D i 0 R hD (hφ_test n))
  have h0_sum : normSq (g 0) ≤ ∑ α : Fin 3, normSq (g α) :=
    Finset.single_le_sum (f := fun α ↦ normSq (g α))
      (fun α _ ↦ normSq_nonneg _) (Finset.mem_univ 0)
  exact h_le0.trans (mul_le_mul_of_nonneg_left h0_sum (by positivity))

/-- In a bounded region the kinetic energy of a normalised state of at least one particle has a positive lower bound. -/
theorem kinetic_lower_bound (sys : Matter N) (hN : 0 < N) (D : Set E3) (hbd : Bornology.IsBounded D) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ ϱ K U, IsState sys D ϱ → HasEnergies .nonrelativistic sys D ϱ K U → k₀ ≤ K := by
  let i₀ : Fin N := ⟨0, hN⟩
  obtain ⟨r, hr⟩ := hbd.subset_closedBall (0 : E3)
  let R : ℝ := max r 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hD : ∀ y ∈ D, ‖y‖ ≤ R := fun y hy ↦
    le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hr hy) (le_max_left r 1)
  have hm_pos : ∀ i, 0 < sys.m i := fun i ↦ sys.mass_pos (sys.kind i)
  refine ⟨sys.hbar ^ 2 / (8 * sys.m i₀ * R ^ 2), ?_, ?_⟩
  · have := sys.hbar_pos
    have := hm_pos i₀
    positivity
  · intro ϱ K U hstate hen
    obtain ⟨k, hk, hK⟩ := hen.1
    have hk_nonneg : ∀ i, 0 ≤ k i := fun i ↦ by
      obtain ⟨g, _, hsum⟩ := hk i
      refine hasSum_le (fun n ↦ ?_) hasSum_zero hsum
      have := hstate.weight_nonneg n
      have := hm_pos i
      have hsum_nn : 0 ≤ ∑ α : Fin 3, normSq (g n α) :=
        Finset.sum_nonneg fun α _ ↦ normSq_nonneg _
      positivity
    have hk_le_K : k i₀ ≤ K := by
      rw [hK]
      exact Finset.single_le_sum (fun i _ ↦ hk_nonneg i) (Finset.mem_univ i₀)
    refine le_trans ?_ hk_le_K
    obtain ⟨g, hg, hsum⟩ := hk i₀
    have hsum_k0 : HasSum (fun n ↦ ϱ.weight n * (sys.hbar ^ 2 / (8 * sys.m i₀ * R ^ 2)))
        (sys.hbar ^ 2 / (8 * sys.m i₀ * R ^ 2)) := by
      simpa using hstate.weight_sum.mul_right (sys.hbar ^ 2 / (8 * sys.m i₀ * R ^ 2))
    refine hasSum_le (fun n ↦ ?_) hsum_k0 hsum
    by_cases hw : ϱ.weight n = 0
    · simp [hw]
    · refine mul_le_mul_of_nonneg_left ?_ (hstate.weight_nonneg n)
      have hip : ip (ϱ.wave n) (ϱ.wave n) = 1 := by
        simpa using hstate.orthonormal n n hw hw
      have hnorm : normSq (ϱ.wave n) = 1 := by
        rw [ip_self_eq_normSq] at hip
        exact Complex.ofReal_inj.mp (by simpa using hip)
      have hpoinc : 1 ≤ 4 * R ^ 2 * ∑ α : Fin 3, normSq (g n α) := by
        rw [← hnorm]
        exact poincare_gradient D i₀ R hD (hg n)
      have hmi₀ : 0 < sys.m i₀ := hm_pos i₀
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc sys.hbar ^ 2 * (2 * sys.m i₀)
          = sys.hbar ^ 2 * (2 * sys.m i₀) * 1 := by ring
        _ ≤ sys.hbar ^ 2 * (2 * sys.m i₀) * (4 * R ^ 2 * ∑ α : Fin 3, normSq (g n α)) :=
            mul_le_mul_of_nonneg_left hpoinc (by positivity)
        _ = sys.hbar ^ 2 * (∑ α : Fin 3, normSq (g n α)) * (8 * sys.m i₀ * R ^ 2) := by ring

end StiffnessLimit
