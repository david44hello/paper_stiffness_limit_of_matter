/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.RelWave

/-! # The relativistic kinetic energy of a strained state -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma conj_mul_self_eq_norm_sq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : conj z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  have h2 : ‖z‖ ^ 2 = Complex.normSq z := by
    have h3 := congr_arg norm h1
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Complex.normSq_nonneg z), ← sq] at h3
    exact h3
  rw [h1, h2]

private lemma normSq_eq_one_of_isState (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d)
    (hϱ : IsState sys D ϱ) (k : ℕ) (hk : ϱ.weight k ≠ 0) : normSq (ϱ.wave k) = 1 := by
  have h1 : ((normSq (ϱ.wave k) : ℝ) : ℂ) = ip (ϱ.wave k) (ϱ.wave k) := by
    simp only [normSq, ip, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hint : Integrable (fun x ↦ ‖ϱ.wave k s x‖ ^ 2) volume :=
      (hϱ.isL2 k s).norm.integrable_sq
    have hcomm := Complex.ofRealCLM.integral_comp_comm hint
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← hcomm]
    congr 1
    ext x
    exact (conj_mul_self_eq_norm_sq _).symm
  have h2 : ((normSq (ϱ.wave k) : ℝ) : ℂ) = 1 :=
    h1.trans (by simpa using hϱ.orthonormal k k hk hk)
  exact_mod_cast h2

private lemma isOpen_image_of_det_ne_zero (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) {D : Set E3}
    (hD : IsOpen D) : IsOpen (F '' D) := by
  let b := Module.finBasis ℝ E3
  let e := LinearMap.toMatrixAlgEquiv b
  have hdet : (LinearMap.toMatrixAlgEquiv b F.toLinearMap).det ≠ 0 := by
    have hmat : LinearMap.toMatrixAlgEquiv b F.toLinearMap =
        LinearMap.toMatrix b b F.toLinearMap := by
      ext i j
      simp [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
    rw [hmat, LinearMap.det_toMatrix]
    exact hF
  have huM : IsUnit (e F.toLinearMap) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet.isUnit
  have hu : IsUnit F.toLinearMap := by
    have h1 : IsUnit (e.symm (e F.toLinearMap)) := huM.map e.symm
    rwa [e.symm_apply_apply] at h1
  rcases hu with ⟨u, hu⟩
  have hF_eq : ∀ x, F x = u.val x := fun x ↦
    congr_arg (fun g : E3 →ₗ[ℝ] E3 ↦ g x) hu.symm
  have heq : F '' D = u.inv ⁻¹' D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show u.inv (F x) ∈ D
      rw [hF_eq]
      have h1 : u.inv (u.val x) = x :=
        congr_arg (fun g : E3 →ₗ[ℝ] E3 ↦ g x) u.inv_val
      rwa [h1]
    · intro hy
      refine ⟨u.inv y, hy, ?_⟩
      rw [hF_eq]
      exact congr_arg (fun g : E3 →ₗ[ℝ] E3 ↦ g y) u.val_inv
  rw [heq]
  exact hD.preimage u.inv.continuous_of_finiteDimensional

private lemma isBounded_image_of_continuousLinearMap (F : E3 →L[ℝ] E3) {D : Set E3}
    (hbd : Bornology.IsBounded D) : Bornology.IsBounded (F '' D) := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : E3)).mp hbd with ⟨r, hr⟩
  refine (Metric.isBounded_iff_subset_closedBall (0 : E3)).mpr ⟨‖F‖ * r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ‖x‖ ≤ r := by
    have := hr hx
    rwa [Metric.mem_closedBall, dist_zero_right] at this
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (F.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg F))

private lemma ae_nonneg_of_Iio_zero {ρ : Measure ℝ} (h0 : ρ (Iio 0) = 0) :
    ∀ᵐ x ∂ρ, 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by
    ext x
    simp
  rw [hset]
  exact h0

private lemma t_rel_eq (sys : Matter N) (i : Fin N) {x : ℝ} (hx : 0 ≤ x) :
    sys.t .relativistic i (√x) = sys.c * √(x + (sys.m i * sys.c) ^ 2) - sys.m i * sys.c ^ 2 := by
  simp only [Matter.t]
  rw [Real.sq_sqrt hx]
  have h1 : x * sys.c ^ 2 + sys.m i ^ 2 * sys.c ^ 4 = sys.c ^ 2 * (x + (sys.m i * sys.c) ^ 2) := by
    ring
  rw [h1, Real.sqrt_mul (sq_nonneg sys.c), Real.sqrt_sq sys.c_pos.le]

private lemma sqrt_add_sq_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    √(x + b ^ 2) ≤ √x + b := by
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (Real.sqrt_nonneg x) hb, ?_⟩
  have h1 : √x ^ 2 = x := Real.sq_sqrt hx
  have h2 : 0 ≤ √x * b := mul_nonneg (Real.sqrt_nonneg x) hb
  have h3 : (√x + b) ^ 2 = √x ^ 2 + 2 * (√x * b) + b ^ 2 := by ring
  linarith

private lemma t_rel_nonneg (sys : Matter N) (i : Fin N) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ sys.t .relativistic i (√x) := by
  rw [t_rel_eq sys i hx]
  have hm : 0 ≤ sys.m i := (sys.mass_pos (sys.kind i)).le
  have hc : 0 ≤ sys.c := sys.c_pos.le
  have h1 : sys.m i * sys.c ≤ √(x + (sys.m i * sys.c) ^ 2) := by
    calc sys.m i * sys.c = √((sys.m i * sys.c) ^ 2) := (Real.sqrt_sq (mul_nonneg hm hc)).symm
      _ ≤ √(x + (sys.m i * sys.c) ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h2 : sys.m i * sys.c ^ 2 ≤ sys.c * √(x + (sys.m i * sys.c) ^ 2) := by
    calc sys.m i * sys.c ^ 2 = sys.c * (sys.m i * sys.c) := by ring
      _ ≤ sys.c * √(x + (sys.m i * sys.c) ^ 2) := mul_le_mul_of_nonneg_left h1 hc
  linarith

private lemma t_rel_le (sys : Matter N) (i : Fin N) {x : ℝ} (hx : 0 ≤ x) :
    sys.t .relativistic i (√x) ≤ sys.c * √x := by
  rw [t_rel_eq sys i hx]
  have hm : 0 ≤ sys.m i := (sys.mass_pos (sys.kind i)).le
  have hc : 0 ≤ sys.c := sys.c_pos.le
  have h1 : √(x + (sys.m i * sys.c) ^ 2) ≤ √x + sys.m i * sys.c :=
    sqrt_add_sq_le hx (mul_nonneg hm hc)
  have h2 : sys.c * √(x + (sys.m i * sys.c) ^ 2) ≤ sys.c * √x + sys.m i * sys.c ^ 2 := by
    calc sys.c * √(x + (sys.m i * sys.c) ^ 2)
        ≤ sys.c * (√x + sys.m i * sys.c) := mul_le_mul_of_nonneg_left h1 hc
      _ = sys.c * √x + sys.m i * sys.c ^ 2 := by ring
  linarith

private lemma integrable_sqrt_add_sq {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h0 : ρ (Iio 0) = 0) (hint : Integrable (fun x ↦ √x) ρ) {b : ℝ} (hb : 0 ≤ b) :
    Integrable (fun x ↦ √(x + b ^ 2)) ρ := by
  refine (hint.add (integrable_const b)).mono' ?_ ?_
  · exact (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  · filter_upwards [ae_nonneg_of_Iio_zero h0] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_add_sq_le hx hb

private lemma integrable_t_rel (sys : Matter N) (i : Fin N) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (h0 : ρ (Iio 0) = 0) (hint : Integrable (fun x ↦ √x) ρ) :
    Integrable (fun x ↦ sys.t .relativistic i (√x)) ρ := by
  have hb : 0 ≤ sys.m i * sys.c := mul_nonneg (sys.mass_pos (sys.kind i)).le sys.c_pos.le
  have hint_b := integrable_sqrt_add_sq h0 hint hb
  refine ((hint_b.const_mul sys.c).sub (integrable_const (sys.m i * sys.c ^ 2))).congr ?_
  filter_upwards [ae_nonneg_of_Iio_zero h0] with x hx
  exact (t_rel_eq sys i hx).symm

private lemma integral_t_rel_eq (sys : Matter N) (i : Fin N) {ρ : Measure ℝ}
    (h1 : ρ univ = 1) (h0 : ρ (Iio 0) = 0) (hint : Integrable (fun x ↦ √x) ρ) :
    ∫ x, sys.t .relativistic i (√x) ∂ρ =
      sys.c * (∫ x, √(x + (sys.m i * sys.c) ^ 2) ∂ρ) - sys.m i * sys.c ^ 2 := by
  haveI : IsFiniteMeasure ρ := ⟨by simp [h1]⟩
  have hb : 0 ≤ sys.m i * sys.c := mul_nonneg (sys.mass_pos (sys.kind i)).le sys.c_pos.le
  have hint_b := integrable_sqrt_add_sq h0 hint hb
  have hae : (fun x ↦ sys.t .relativistic i (√x)) =ᵐ[ρ]
      (fun x ↦ sys.c * √(x + (sys.m i * sys.c) ^ 2) - sys.m i * sys.c ^ 2) := by
    filter_upwards [ae_nonneg_of_Iio_zero h0] with x hx
    exact t_rel_eq sys i hx
  rw [integral_congr_ae hae, integral_sub (hint_b.const_mul sys.c) (integrable_const _),
    integral_const_mul, integral_const]
  simp [Measure.real, h1]

private lemma integral_sqrt_add_sq_le {ρ : Measure ℝ}
    (h1 : ρ univ = 1) (h0 : ρ (Iio 0) = 0) (hint : Integrable (fun x ↦ √x) ρ) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x, √(x + b ^ 2) ∂ρ ≤ (∫ x, √x ∂ρ) + b := by
  haveI : IsFiniteMeasure ρ := ⟨by simp [h1]⟩
  have hint_b := integrable_sqrt_add_sq h0 hint hb
  calc ∫ x, √(x + b ^ 2) ∂ρ
      ≤ ∫ x, (√x + b) ∂ρ := by
        refine integral_mono_ae hint_b (hint.add (integrable_const b)) ?_
        filter_upwards [ae_nonneg_of_Iio_zero h0] with x hx
        exact sqrt_add_sq_le hx hb
    _ = (∫ x, √x ∂ρ) + b := by
        rw [integral_add hint (integrable_const b), integral_const]
        simp [Measure.real, h1]

private lemma strainForm_smul (F : E3 →L[ℝ] E3) (c : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    strainForm F (c • M) = c * strainForm F M := by
  simp only [strainForm, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
    Finset.sum_congr rfl fun γ _ ↦ ?_
  ring

private lemma hasSum_strainForm (F : E3 →L[ℝ] E3) (w : ℕ → ℝ) (Tk : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hsum : ∀ β γ, Summable (fun k ↦ w k * Tk k β γ)) :
    HasSum (fun k ↦ w k * strainForm F (Tk k))
      (strainForm F (fun β γ ↦ ∑' k, w k * Tk k β γ)) := by
  have h1 : HasSum (fun k ↦ ∑ α, ∑ β, ∑ γ,
      F.inverse (EuclideanSpace.single α (1 : ℝ)) β *
        F.inverse (EuclideanSpace.single α (1 : ℝ)) γ * (w k * Tk k β γ))
      (strainForm F (fun β γ ↦ ∑' k, w k * Tk k β γ)) := by
    unfold strainForm
    refine hasSum_sum fun α _ ↦ hasSum_sum fun β _ ↦ hasSum_sum fun γ _ ↦ ?_
    exact (hsum β γ).hasSum.mul_left _
  have h2 : (fun k ↦ w k * strainForm F (Tk k)) =
      (fun k ↦ ∑ α, ∑ β, ∑ γ,
        F.inverse (EuclideanSpace.single α (1 : ℝ)) β *
          F.inverse (EuclideanSpace.single α (1 : ℝ)) γ * (w k * Tk k β γ)) := by
    ext k
    simp only [strainForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ ?_
    ring
  rw [h2]
  exact h1

private lemma hasSum_trace (w : ℕ → ℝ) (Tk : ℕ → Matrix (Fin 3) (Fin 3) ℝ)
    (hsum : ∀ β γ, Summable (fun k ↦ w k * Tk k β γ)) :
    HasSum (fun k ↦ w k * (Tk k).trace)
      (Matrix.trace (fun β γ ↦ ∑' k, w k * Tk k β γ)) := by
  have h1 : HasSum (fun k ↦ ∑ α : Fin 3, w k * Tk k α α)
      (∑ α : Fin 3, ∑' k, w k * Tk k α α) :=
    hasSum_sum fun α _ ↦ (hsum α α).hasSum
  have h2 : (fun k ↦ w k * (Tk k).trace) = (fun k ↦ ∑ α : Fin 3, w k * Tk k α α) := by
    ext k
    change w k * (∑ α : Fin 3, Tk k α α) = _
    rw [Finset.mul_sum]
  rw [h2]
  exact h1

theorem kinetic_strain_rel (sys : Matter N) (hspec : SpectralTheorem sys) (D : Set E3) (hD : IsOpen D) (hbd : Bornology.IsBounded D)
    (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (i : Fin N) (K : ℝ) (h : IsKineticEnergy .relativistic sys D ϱ i K) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, T.IsSymm ∧ ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 →
      ∃ K', IsKineticEnergy .relativistic sys (F '' D) (strainState F ϱ) i K' ∧ K' ≤ K + strainForm F T - T.trace := by
  rcases h with ⟨μ, hμ_spec, hμ_int, hμ_sum, hμ_K⟩
  let b : ℝ := sys.m i * sys.c
  have hb : 0 ≤ b := mul_nonneg (sys.mass_pos (sys.kind i)).le sys.c_pos.le
  choose Tk hTk using fun k ↦
    sqrt_strain sys D i (ϱ.wave k) (hϱ.isL2 k) (μ k) (hμ_spec k) (hμ_int k) b hb
  have hT_sum : ∀ β γ : Fin 3, Summable (fun k ↦ ϱ.weight k * Tk k β γ) := fun β γ ↦
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hϱ.weight_nonneg k)]
        exact mul_le_mul_of_nonneg_left ((hTk k).2.1 β γ) (hϱ.weight_nonneg k))
      hμ_sum
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun β γ ↦ ∑' k, ϱ.weight k * Tk k β γ
  let T : Matrix (Fin 3) (Fin 3) ℝ := sys.c • M
  have hT_symm : T.IsSymm := by
    ext β γ
    change sys.c * ∑' k, ϱ.weight k * Tk k γ β = sys.c * ∑' k, ϱ.weight k * Tk k β γ
    congr 1
    refine tsum_congr fun k ↦ ?_
    rw [show Tk k γ β = Tk k β γ from congr_fun (congr_fun (hTk k).1 β) γ]
  refine ⟨T, hT_symm, fun F hF ↦ ?_⟩
  have hDF : IsOpen (F '' D) := isOpen_image_of_det_ne_zero F hF hD
  have hbdF : Bornology.IsBounded (F '' D) := isBounded_image_of_continuousLinearMap F hbd
  have hϱF : IsState sys (F '' D) (strainState F ϱ) := isState_strain sys D ϱ F hF hϱ
  choose ν hν_spec using fun k ↦
    hspec (F '' D) hDF hbdF i (strainWave F (ϱ.wave k)) (hϱF.isL2 k) (hϱF.support k)
  have hν_int : ∀ k, Integrable (fun x ↦ √x) (ν k) := fun k ↦
    ((hTk k).2.2 F hF (ν k) (hν_spec k)).1
  have hν_le : ∀ k, ∫ x, √(x + b ^ 2) ∂(ν k) ≤
      (∫ x, √(x + b ^ 2) ∂(μ k)) + strainForm F (Tk k) - (Tk k).trace := fun k ↦
    ((hTk k).2.2 F hF (ν k) (hν_spec k)).2
  have hμ_univ : ∀ k, ϱ.weight k ≠ 0 → (μ k) univ = 1 := fun k hk ↦ by
    rw [(hμ_spec k).1, normSq_eq_one_of_isState sys D ϱ hϱ k hk, ENNReal.ofReal_one]
  have hν_univ : ∀ k, ϱ.weight k ≠ 0 → (ν k) univ = 1 := fun k hk ↦ by
    rw [(hν_spec k).1, normSq_strain F hF (ϱ.wave k),
      normSq_eq_one_of_isState sys D ϱ hϱ k hk, ENNReal.ofReal_one]
  have hSF : HasSum (fun k ↦ ϱ.weight k * strainForm F (Tk k)) (strainForm F M) :=
    hasSum_strainForm F ϱ.weight Tk hT_sum
  have hTr : HasSum (fun k ↦ ϱ.weight k * (Tk k).trace) M.trace :=
    hasSum_trace ϱ.weight Tk hT_sum
  have hν_sum : Summable (fun k ↦ ϱ.weight k * ∫ x, √x ∂(ν k)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hϱ.weight_nonneg k) (integral_nonneg fun _ ↦ Real.sqrt_nonneg _))
      (fun k ↦ ?_)
      (((hμ_sum.add (hϱ.weight_sum.summable.mul_right b)).add hSF.summable).sub hTr.summable)
    rcases eq_or_ne (ϱ.weight k) 0 with hk | hk
    · simp [hk]
    haveI : IsFiniteMeasure (ν k) := ⟨by rw [(hν_spec k).1]; exact ENNReal.ofReal_lt_top⟩
    have hν_int_b : Integrable (fun x ↦ √(x + b ^ 2)) (ν k) :=
      integrable_sqrt_add_sq (hν_spec k).2.1 (hν_int k) hb
    have h1 : ∫ x, √x ∂(ν k) ≤ ∫ x, √(x + b ^ 2) ∂(ν k) :=
      integral_mono (hν_int k) hν_int_b fun x ↦
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
    have h2 : ∫ x, √(x + b ^ 2) ∂(μ k) ≤ (∫ x, √x ∂(μ k)) + b :=
      integral_sqrt_add_sq_le (hμ_univ k hk) (hμ_spec k).2.1 (hμ_int k) hb
    have h3 : ∫ x, √x ∂(ν k) ≤ (∫ x, √x ∂(μ k)) + b + strainForm F (Tk k) - (Tk k).trace := by
      linarith [hν_le k]
    calc ϱ.weight k * ∫ x, √x ∂(ν k)
        ≤ ϱ.weight k * ((∫ x, √x ∂(μ k)) + b + strainForm F (Tk k) - (Tk k).trace) :=
          mul_le_mul_of_nonneg_left h3 (hϱ.weight_nonneg k)
      _ = ϱ.weight k * ∫ x, √x ∂(μ k) + ϱ.weight k * b +
            ϱ.weight k * strainForm F (Tk k) - ϱ.weight k * (Tk k).trace := by ring
  have hfν_sum : Summable (fun k ↦ ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(ν k)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (hν_sum.mul_left sys.c)
    · refine mul_nonneg (hϱ.weight_nonneg k) (integral_nonneg_of_ae ?_)
      filter_upwards [ae_nonneg_of_Iio_zero (hν_spec k).2.1] with x hx
      exact t_rel_nonneg sys i hx
    · haveI : IsFiniteMeasure (ν k) := ⟨by rw [(hν_spec k).1]; exact ENNReal.ofReal_lt_top⟩
      have h1 : ∫ x, sys.t .relativistic i (√x) ∂(ν k) ≤ ∫ x, sys.c * √x ∂(ν k) := by
        refine integral_mono_ae (integrable_t_rel sys i (hν_spec k).2.1 (hν_int k))
          ((hν_int k).const_mul sys.c) ?_
        filter_upwards [ae_nonneg_of_Iio_zero (hν_spec k).2.1] with x hx
        exact t_rel_le sys i hx
      rw [integral_const_mul] at h1
      calc ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(ν k)
          ≤ ϱ.weight k * (sys.c * ∫ x, √x ∂(ν k)) :=
            mul_le_mul_of_nonneg_left h1 (hϱ.weight_nonneg k)
        _ = sys.c * (ϱ.weight k * ∫ x, √x ∂(ν k)) := by ring
  let K' : ℝ := ∑' k, ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(ν k)
  have hk_le : ∀ k, ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(ν k) ≤
      ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(μ k) +
        sys.c * (ϱ.weight k * strainForm F (Tk k) - ϱ.weight k * (Tk k).trace) := by
    intro k
    rcases eq_or_ne (ϱ.weight k) 0 with hk | hk
    · simp [hk]
    have ht_μ := integral_t_rel_eq sys i (hμ_univ k hk) (hμ_spec k).2.1 (hμ_int k)
    have ht_ν := integral_t_rel_eq sys i (hν_univ k hk) (hν_spec k).2.1 (hν_int k)
    have hstep : ∫ x, sys.t .relativistic i (√x) ∂(ν k) ≤
        (∫ x, sys.t .relativistic i (√x) ∂(μ k)) + sys.c * (strainForm F (Tk k) - (Tk k).trace) := by
      rw [ht_μ, ht_ν]
      calc sys.c * ∫ x, √(x + (sys.m i * sys.c) ^ 2) ∂(ν k) - sys.m i * sys.c ^ 2
          ≤ sys.c * ((∫ x, √(x + (sys.m i * sys.c) ^ 2) ∂(μ k)) +
              strainForm F (Tk k) - (Tk k).trace) - sys.m i * sys.c ^ 2 :=
            sub_le_sub_right (mul_le_mul_of_nonneg_left (hν_le k) sys.c_pos.le) _
        _ = (sys.c * ∫ x, √(x + (sys.m i * sys.c) ^ 2) ∂(μ k) - sys.m i * sys.c ^ 2) +
              sys.c * (strainForm F (Tk k) - (Tk k).trace) := by ring
    calc ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(ν k)
        ≤ ϱ.weight k * ((∫ x, sys.t .relativistic i (√x) ∂(μ k)) +
            sys.c * (strainForm F (Tk k) - (Tk k).trace)) :=
          mul_le_mul_of_nonneg_left hstep (hϱ.weight_nonneg k)
      _ = ϱ.weight k * ∫ x, sys.t .relativistic i (√x) ∂(μ k) +
            sys.c * (ϱ.weight k * strainForm F (Tk k) - ϱ.weight k * (Tk k).trace) := by ring
  have hRHS_eq : K + sys.c * (strainForm F M - M.trace) = K + strainForm F T - T.trace := by
    have h1 : strainForm F T = sys.c * strainForm F M := strainForm_smul F sys.c M
    have h2 : T.trace = sys.c * M.trace := by
      change (∑ α : Fin 3, (sys.c • M) α α) = sys.c * (∑ α : Fin 3, M α α)
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [h1, h2]
    ring
  have hle : K' ≤ K + sys.c * (strainForm F M - M.trace) :=
    hasSum_le hk_le hfν_sum.hasSum (hμ_K.add ((hSF.sub hTr).mul_left sys.c))
  exact ⟨K', ⟨ν, hν_spec, hν_int, hν_sum, hfν_sum.hasSum⟩, hRHS_eq ▸ hle⟩

end StiffnessLimit
