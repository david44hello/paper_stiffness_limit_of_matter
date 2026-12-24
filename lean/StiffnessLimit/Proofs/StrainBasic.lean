/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Defs.Basic

/-! # Strained wave functions and states -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-- The gradient of a strained wave function: `∇(ψ ∘ F⁻¹) = F⁻ᵀ (∇ψ) ∘ F⁻¹`. -/
def strainGrad (F : E3 →L[ℝ] E3) (g : Fin 3 → Wave N d) : Fin 3 → Wave N d := fun α ↦
  strainWave F (fun s x ↦ ∑ β, ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x)

/-- `∑_{αβγ} (F⁻¹)_{βα} (F⁻¹)_{γα} T_{βγ}`, the mean of `|F⁻ᵀ p|²` if `T` is the mean of `p_β p_γ`. -/
def strainForm (F : E3 →L[ℝ] E3) (T : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ α, ∑ β, ∑ γ, F.inverse (EuclideanSpace.single α (1 : ℝ)) β * F.inverse (EuclideanSpace.single α (1 : ℝ)) γ * T β γ

/-! ### Private lemmas -/

private lemma sb_exists_equiv (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    ∃ e : E3 ≃L[ℝ] E3, (e : E3 →L[ℝ] E3) = F :=
  ⟨F.toContinuousLinearEquivOfDetNeZero hF, F.coe_toContinuousLinearEquivOfDetNeZero hF⟩

private lemma sb_inverse_apply (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (x : E3) : F.inverse (F x) = x := by
  obtain ⟨e, he⟩ := sb_exists_equiv F hF
  subst he
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply x

private lemma sb_apply_inverse (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (x : E3) : F (F.inverse x) = x := by
  obtain ⟨e, he⟩ := sb_exists_equiv F hF
  subst he
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply x

private lemma sb_det_inverse (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    LinearMap.det ((F.inverse : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = (F.det)⁻¹ := by
  have h : ((F.inverse : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3).comp (F : E3 →ₗ[ℝ] E3) = LinearMap.id :=
    LinearMap.ext fun x ↦ sb_inverse_apply F hF x
  have h2 := congrArg LinearMap.det h
  rw [LinearMap.det_comp, LinearMap.det_id] at h2
  exact eq_inv_of_mul_eq_one_left h2

private lemma sb_continuous (F : E3 →L[ℝ] E3) : Continuous (fun x : Config N ↦ fun i ↦ F (x i)) :=
  continuous_pi fun i ↦ F.continuous.comp (continuous_apply i)

private lemma sb_map (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    Measure.map (fun x : Config N ↦ fun i ↦ F.inverse (x i)) (volume : Measure (Config N))
      = ENNReal.ofReal (|F.det| ^ N) • (volume : Measure (Config N)) := by
  obtain ⟨G, hG, h1⟩ : ∃ G : Config N →ₗ[ℝ] Config N, (⇑G = fun x : Config N ↦ fun i ↦ F.inverse (x i)) ∧
      LinearMap.det G = (LinearMap.det ((F.inverse : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3)) ^ N := by
    refine ⟨LinearMap.pi (fun i : Fin N ↦ ((F.inverse : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3).comp
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E3) i)), rfl, ?_⟩
    refine (LinearMap.det_pi (fun _ : Fin N ↦ ((F.inverse : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3))).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [sb_det_inverse F hF] at h1
  have h2 : LinearMap.det G ≠ 0 := by
    rw [h1]
    exact pow_ne_zero _ (inv_ne_zero hF)
  have h3 := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Config N)) h2
  rw [hG, h1, inv_pow, inv_inv, abs_pow] at h3
  exact h3

private lemma sb_equiv (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    ∃ Φ : Config N ≃ᵐ Config N, ⇑Φ = fun x : Config N ↦ fun i ↦ F.inverse (x i) := by
  refine ⟨{ toEquiv :=
              { toFun := fun x : Config N ↦ fun i ↦ F.inverse (x i)
                invFun := fun x : Config N ↦ fun i ↦ F (x i)
                left_inv := fun x ↦ funext fun i ↦ sb_apply_inverse F hF (x i)
                right_inv := fun x ↦ funext fun i ↦ sb_inverse_apply F hF (x i) }
            measurable_toFun := ?_
            measurable_invFun := ?_ }, rfl⟩
  · exact (sb_continuous (N := N) F.inverse).measurable
  · exact (sb_continuous (N := N) F).measurable

private lemma sb_const (N : ℕ) (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    |F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ N = 1 := by
  have h : 0 < |F.det| := abs_pos.mpr hF
  rw [← Real.rpow_natCast |F.det| N, ← Real.rpow_add h, ← Real.rpow_add h,
    show (-(N : ℝ) / 2 + -(N : ℝ) / 2 + (N : ℝ)) = 0 by ring, Real.rpow_zero]

private lemma sb_det_one : (1 : E3 →L[ℝ] E3).det = 1 := by
  have h : ((1 : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = LinearMap.id := LinearMap.ext fun _ ↦ rfl
  exact (congrArg LinearMap.det h).trans LinearMap.det_id

/-! ### The theorems -/

theorem det_smul_one_ne_zero (L : ℝ) (hL : 0 < L) : (L • (1 : E3 →L[ℝ] E3)).det ≠ 0 := by
  have h : ((L • (1 : E3 →L[ℝ] E3) : E3 →L[ℝ] E3) : E3 →ₗ[ℝ] E3) = L • LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  have h2 : (L • (1 : E3 →L[ℝ] E3)).det = L ^ Module.finrank ℝ E3 := by
    refine (congrArg LinearMap.det h).trans ?_
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [h2]
  exact pow_ne_zero _ hL.ne'

theorem inverse_smul_one (L : ℝ) (hL : 0 < L) : (L • (1 : E3 →L[ℝ] E3)).inverse = L⁻¹ • (1 : E3 →L[ℝ] E3) := by
  refine ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext fun x ↦ ?_) (ContinuousLinearMap.ext fun x ↦ ?_)
  · change L • (L⁻¹ • x) = x
    exact smul_inv_smul₀ hL.ne' x
  · change L⁻¹ • (L • x) = x
    exact inv_smul_smul₀ hL.ne' x

theorem image_smul_one (L : ℝ) (D : Set E3) : (L • (1 : E3 →L[ℝ] E3)) '' D = L • D := by
  have h0 : (⇑(L • (1 : E3 →L[ℝ] E3)) : E3 → E3) = fun x ↦ L • x := funext fun _ ↦ rfl
  rw [h0]
  exact Set.image_smul

theorem det_ne_zero_near_one : ∀ᶠ F in 𝓝 (1 : E3 →L[ℝ] E3), F.det ≠ 0 := by
  have hc : Continuous fun F : E3 →L[ℝ] E3 ↦ F.det := ContinuousLinearMap.continuous_det
  refine hc.continuousAt.eventually_ne ?_
  change (1 : E3 →L[ℝ] E3).det ≠ 0
  rw [sb_det_one]
  exact one_ne_zero

/-- Change of variables `x ↦ (F x_i)_i` in configuration space. -/
theorem integral_strain {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (f : Config N → A) :
    ∫ x : Config N, f (fun i ↦ F.inverse (x i)) = (|F.det| ^ N) • ∫ x, f x := by
  obtain ⟨Φ, hΦ⟩ := sb_equiv (N := N) F hF
  have h := MeasureTheory.integral_map_equiv (μ := (volume : Measure (Config N))) Φ f
  rw [hΦ, sb_map F hF, MeasureTheory.integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg _) _)] at h
  exact h.symm

/-- The strain of positions keeps null sets. -/
theorem quasi_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    QuasiMeasurePreserving (fun x : Config N ↦ fun i ↦ F.inverse (x i)) volume volume := by
  refine ⟨(sb_continuous (N := N) F.inverse).measurable, ?_⟩
  rw [sb_map F hF]
  exact Measure.smul_absolutelyContinuous

theorem ip_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (φ ψ : Wave N d) : ip (strainWave F φ) (strainWave F ψ) = ip φ ψ := by
  unfold ip
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h := integral_strain F hF (fun x : Config N ↦ conj (φ s x) * ψ s x)
  have h1 : ∀ x : Config N, conj (strainWave F φ s x) * strainWave F ψ s x
      = ((|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        (conj (φ s (fun i ↦ F.inverse (x i))) * ψ s (fun i ↦ F.inverse (x i))) := by
    intro x
    simp only [strainWave, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  calc ∫ x : Config N, conj (strainWave F φ s x) * strainWave F ψ s x
      = ∫ x : Config N, ((|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        (conj (φ s (fun i ↦ F.inverse (x i))) * ψ s (fun i ↦ F.inverse (x i))) :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = ((|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        ∫ x : Config N, conj (φ s (fun i ↦ F.inverse (x i))) * ψ s (fun i ↦ F.inverse (x i)) :=
        MeasureTheory.integral_const_mul _ _
    _ = ((|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) *
        ((|F.det| ^ N) • ∫ x : Config N, conj (φ s x) * ψ s x) :=
        congrArg (fun z : ℂ ↦ ((|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * z) h
    _ = ∫ x : Config N, conj (φ s x) * ψ s x := by
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, sb_const N F hF, Complex.ofReal_one, one_mul]

theorem normSq_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (ψ : Wave N d) : normSq (strainWave F ψ) = normSq ψ := by
  unfold normSq
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h := integral_strain F hF (fun x : Config N ↦ ‖ψ s x‖ ^ 2)
  have h1 : ∀ x : Config N, ‖strainWave F ψ s x‖ ^ 2
      = (|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2)) * ‖ψ s (fun i ↦ F.inverse (x i))‖ ^ 2 := by
    intro x
    simp only [strainWave]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  calc ∫ x : Config N, ‖strainWave F ψ s x‖ ^ 2
      = ∫ x : Config N, (|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2)) *
        ‖ψ s (fun i ↦ F.inverse (x i))‖ ^ 2 :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = (|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2)) *
        ∫ x : Config N, ‖ψ s (fun i ↦ F.inverse (x i))‖ ^ 2 :=
        MeasureTheory.integral_const_mul _ _
    _ = (|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2)) *
        ((|F.det| ^ N) • ∫ x : Config N, ‖ψ s x‖ ^ 2) :=
        congrArg (fun z : ℝ ↦ (|F.det| ^ (-(N : ℝ) / 2) * |F.det| ^ (-(N : ℝ) / 2)) * z) h
    _ = ∫ x : Config N, ‖ψ s x‖ ^ 2 := by
        rw [smul_eq_mul, ← mul_assoc, sb_const N F hF, one_mul]

theorem isL2_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (ψ : Wave N d) (h : IsL2 ψ) : IsL2 (strainWave F ψ) := by
  intro s
  have h1 : MemLp (ψ s) 2
      (Measure.map (fun x : Config N ↦ fun i ↦ F.inverse (x i)) (volume : Measure (Config N))) := by
    rw [sb_map F hF]
    exact (h s).smul_measure ENNReal.ofReal_ne_top
  have h2 := h1.comp_of_map (quasi_strain F hF).measurable.aemeasurable
  have h3 := h2.const_mul ((|F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ)
  exact h3

theorem isState_strain (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0)
    (h : IsState sys D ϱ) : IsState sys (F '' D) (strainState F ϱ) := by
  have hq := quasi_strain (N := N) F hF
  refine
    { weight_nonneg := h.weight_nonneg
      weight_sum := h.weight_sum
      isL2 := fun k ↦ isL2_strain F hF _ (h.isL2 k)
      orthonormal := fun k l hk hl ↦ (ip_strain F hF (ϱ.wave k) (ϱ.wave l)).trans (h.orthonormal k l hk hl)
      support := ?_
      spin := ?_
      exchange := ?_
      zero := fun k hk ↦ ?_ }
  · intro k s
    filter_upwards [hq.ae (h.support k s)] with x hx hxF
    have h0 : ϱ.wave k s (fun a ↦ F.inverse (x a)) = 0 := by
      refine hx fun hb ↦ ?_
      have hb' : ∀ i, F.inverse (x i) ∈ D := hb
      have h1 : ∀ i, x i ∈ F '' D := fun i ↦
        (Set.mem_image _ _ _).2 ⟨F.inverse (x i), hb' i, sb_apply_inverse F hF (x i)⟩
      exact hxF h1
    change _ * ϱ.wave k s (fun a ↦ F.inverse (x a)) = 0
    rw [h0, mul_zero]
  · intro k s hs
    filter_upwards [hq.ae (h.spin k s hs)] with x hx
    have h0 : ϱ.wave k s (fun a ↦ F.inverse (x a)) = 0 := hx
    change _ * ϱ.wave k s (fun a ↦ F.inverse (x a)) = 0
    rw [h0, mul_zero]
  · intro k i j hij hkind s
    filter_upwards [hq.ae (h.exchange k i j hij hkind s)] with x hx
    have h0 : ϱ.wave k (s ∘ Equiv.swap i j) (fun a ↦ F.inverse ((x ∘ Equiv.swap i j) a))
        = (if sys.fermion (sys.kind i) then -1 else 1) * ϱ.wave k s (fun a ↦ F.inverse (x a)) := hx
    change _ * ϱ.wave k (s ∘ Equiv.swap i j) (fun a ↦ F.inverse ((x ∘ Equiv.swap i j) a))
        = _ * (_ * ϱ.wave k s (fun a ↦ F.inverse (x a)))
    rw [h0]
    exact mul_left_comm _ _ _
  · change strainWave F (ϱ.wave k) = 0
    rw [h.zero k hk]
    funext s x
    exact mul_zero _

theorem isState_dilation (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (L : ℝ) (hL : 0 < L)
    (h : IsState sys D ϱ) : IsState sys (L • D) (strainState (L • 1) ϱ) := by
  have h1 := isState_strain sys D ϱ (L • (1 : E3 →L[ℝ] E3)) (det_smul_one_ne_zero L hL) h
  rw [image_smul_one] at h1
  exact h1

theorem entropy_strain (sys : Matter N) (ϱ : MixedState N sys.d) (F : E3 →L[ℝ] E3) : entropy sys (strainState F ϱ) = entropy sys ϱ := by
  rfl

end StiffnessLimit
