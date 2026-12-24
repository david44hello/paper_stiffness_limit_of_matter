/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.LowerBound

/-! # The free energy of nonrelativistic matter in a bounded region is finite -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### The Fourier transform of a function that vanishes outside a bounded set -/

section Fourier

open FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- A limit in the mean square of functions that vanish outside `B` vanishes outside `B`. -/
private lemma vanish_of_limit {B : Set V} (hB : MeasurableSet B) {h : V → ℂ} {u : ℕ → V → ℂ} (hu : ∀ n x, x ∉ B → u n x = 0)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - h) 2 volume) atTop (𝓝 0)) : ∀ᵐ x, x ∉ B → h x = 0 := by
  have h1 : ∀ n, eLpNorm h 2 (volume.restrict Bᶜ) ≤ eLpNorm (u n - h) 2 volume := by
    intro n
    have h2 : h =ᵐ[volume.restrict Bᶜ] -(u n - h) := by
      filter_upwards [ae_restrict_mem hB.compl] with x hx
      simp [hu n x hx]
    rw [eLpNorm_congr_ae h2, eLpNorm_neg]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h3 : eLpNorm h 2 (volume.restrict Bᶜ) = 0 := le_antisymm (ge_of_tendsto' hlim h1) zero_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h3
  exact (ae_restrict_iff' hB.compl).1 h3

/-- The Fourier integral is continuous in the mean square, for functions that vanish outside a set of finite measure. -/
private lemma fourier_tendsto {B : Set V} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) {h : V → ℂ} {u : ℕ → V → ℂ}
    (hu : ∀ n x, x ∉ B → u n x = 0) (hu2 : ∀ n, MemLp (u n) 2 volume) (hh : MemLp h 2 volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - h) 2 volume) atTop (𝓝 0)) (ξ : V) :
    Tendsto (fun n ↦ 𝓕 (u n) ξ) atTop (𝓝 (𝓕 h ξ)) := by
  have hv := vanish_of_limit hB hu hlim
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBf.lt_top⟩
  have hint : ∀ f : V → ℂ, MemLp f 2 volume → (∀ᵐ x, x ∉ B → f x = 0) → Integrable f volume := by
    intro f hf hf0
    have h1 : MemLp f 2 (volume.restrict B) := lt_of_le_of_lt (eLpNorm_mono_measure f Measure.restrict_le_self) hf
    have h2 : IntegrableOn f B volume := memLp_one_iff_integrable.1 (h1.mono_exponent (by norm_num))
    exact h2.integrable_of_ae_notMem_eq_zero hf0
  have hui : ∀ n, Integrable (u n) volume := fun n ↦ hint _ (hu2 n) (Eventually.of_forall fun x hx ↦ hu n x hx)
  have hhi : Integrable h volume := hint _ hh hv
  have hd0 : ∀ n, ∀ᵐ x, x ∉ B → (u n - h) x = 0 := by
    intro n
    filter_upwards [hv] with x hx hxB
    simp [hu n x hxB, hx hxB]
  set c : ℝ≥0∞ := volume.restrict B univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) with hc
  have hcf : c ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]; exact hBf
  have hb : ∀ n, ENNReal.ofReal (∫ x, ‖(u n - h) x‖) ≤ eLpNorm (u n - h) 2 volume * c := by
    intro n
    have hdi : Integrable (u n - h) volume := (hui n).sub hhi
    have h3 : ∫ x, ‖(u n - h) x‖ = ∫ x in B, ‖(u n - h) x‖ := by
      refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
      filter_upwards [hd0 n] with x hx hxB
      rw [hx hxB, norm_zero]
    rw [h3, ofReal_integral_norm_eq_lintegral_enorm hdi.integrableOn, ← eLpNorm_one_eq_lintegral_enorm hdi.aestronglyMeasurable.restrict]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hdi.aestronglyMeasurable.restrict).trans ?_
    gcongr
    exact Measure.restrict_le_self
  have h4 : Tendsto (fun n ↦ eLpNorm (u n - h) 2 volume * c) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hlim (Or.inr hcf)
  have h5 : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, ‖(u n - h) x‖)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun n ↦ zero_le) hb
  have h6 : Tendsto (fun n ↦ ∫ x, ‖(u n - h) x‖) atTop (𝓝 0) := by
    have h7 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5
    refine (h7.congr fun n ↦ ?_)
    exact ENNReal.toReal_ofReal (integral_nonneg fun x ↦ norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) h6
  have h8 : 𝓕 (u n) ξ - 𝓕 h ξ = 𝓕 (u n - h) ξ := by
    simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
    rw [integral_sub]
    · exact (Real.fourierIntegral_convergent_iff ξ).2 (hui n)
    · exact (Real.fourierIntegral_convergent_iff ξ).2 hhi
  rw [h8]
  exact Real.norm_fourier_le_integral_norm _ _

/-- Plancherel's formula for the Fourier integral of a function that vanishes outside a bounded set. -/
private lemma fourier_plancherel {B : Set V} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) {h : V → ℂ} {u : ℕ → V → ℂ}
    (hu : ∀ n x, x ∉ B → u n x = 0) (hs : ∀ n, HasCompactSupport (u n)) (hc : ∀ n, ContDiff ℝ ∞ (u n)) (hh : MemLp h 2 volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - h) 2 volume) atTop (𝓝 0)) :
    MemLp (𝓕 h) 2 volume ∧ eLpNorm (𝓕 h) 2 volume = eLpNorm h 2 volume := by
  have hu2 : ∀ n, MemLp (u n) 2 volume := fun n ↦ (hc n).continuous.memLp_of_hasCompactSupport (hs n)
  set S : ℕ → SchwartzMap V ℂ := fun n ↦ (hs n).toSchwartzMap (hc n) with hS
  have hSu : ∀ n, ⇑(S n) = u n := fun n ↦ rfl
  have h1 : Tendsto (fun n ↦ (hu2 n).toLp (u n)) atTop (𝓝 (hh.toLp h)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u hu2 h hh).2 hlim
  have h2 : Tendsto (fun n ↦ 𝓕 ((hu2 n).toLp (u n))) atTop (𝓝 (𝓕 (hh.toLp h))) :=
    ((Lp.fourierTransformₗᵢ V ℂ).continuous.tendsto _).comp h1
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  have h3 : ∀ n, (𝓕 ((hu2 n).toLp (u n)) : Lp ℂ 2 (volume : Measure V)) =ᵐ[volume] 𝓕 (u n) := by
    intro n
    have h4 : (hu2 n).toLp (u n) = (S n).toLp 2 := rfl
    rw [h4, SchwartzMap.toLp_fourier_eq]
    exact (𝓕 (S n)).coeFn_toLp 2 volume
  have h5 : 𝓕 h =ᵐ[volume] (𝓕 (hh.toLp h) : Lp ℂ 2 (volume : Measure V)) := by
    filter_upwards [hae, ae_all_iff.2 h3] with ξ hξ hξ2
    have h6 := (fourier_tendsto hB hBf hu hu2 hh hlim ξ).comp hns.tendsto_atTop
    refine tendsto_nhds_unique h6 (hξ.congr fun n ↦ ?_)
    exact hξ2 (ns n)
  have h7 : eLpNorm (𝓕 h) 2 volume = eLpNorm h 2 volume := by
    rw [eLpNorm_congr_ae h5]
    have h8 := Lp.norm_fourier_eq (hh.toLp h)
    rw [Lp.norm_def, Lp.norm_def, ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)] at h8
    rw [h8, eLpNorm_congr_ae hh.coeFn_toLp]
  exact ⟨by rw [MemLp, h7]; exact hh, h7⟩

/-- The Fourier transform of a derivative of a test function. -/
private lemma fourier_deriv {f : V → ℂ} (hs : HasCompactSupport f) (hc : ContDiff ℝ ∞ f) (v ξ : V) :
    𝓕 (fun x ↦ fderiv ℝ f x v) ξ = (2 * Real.pi * Complex.I) * (inner ℝ ξ v : ℝ) * 𝓕 f ξ := by
  have h1 := congrArg (fun F : SchwartzMap V ℂ ↦ F ξ) (SchwartzMap.fourier_lineDerivOp_eq (hs.toSchwartzMap hc) v)
  have : (inner ℝ · v : V → ℝ).HasTemperateGrowth := ((innerSL ℝ).flip v).hasTemperateGrowth
  have h2 : 𝓕 (fun x ↦ fderiv ℝ f x v) ξ =
      ((2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · v) (𝓕 (hs.toSchwartzMap hc))) ξ := h1
  have h3 : (𝓕 (hs.toSchwartzMap hc)) ξ = 𝓕 f ξ := rfl
  rw [h2, smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, smul_eq_mul, Complex.real_smul, h3]
  ring

end Fourier

private lemma integral_sq_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ} (hf : MemLp f 2 μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = (eLpNorm f 2 μ).toReal ^ 2 := by
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun x ↦ by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-! ### Euclidean coordinates of the configurations -/

/-- The Euclidean space of all coordinates. -/
private abbrev Coord (N : ℕ) := EuclideanSpace ℝ (Fin N × Fin 3)

/-- The configuration with given coordinates. -/
private def conf (N : ℕ) : Coord N ≃L[ℝ] Config N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i ↦ WithLp.toLp 2 fun α ↦ x (i, α)
      invFun := fun y ↦ WithLp.toLp 2 fun p ↦ y p.1 p.2
      map_add' := fun x y ↦ by ext i α; simp
      map_smul' := fun c x ↦ by ext i α; simp
      left_inv := fun x ↦ by ext p; simp
      right_inv := fun y ↦ by ext i α; simp }

private lemma conf_apply (x : Coord N) (i : Fin N) (α : Fin 3) : conf N x i α = x (i, α) := rfl

private lemma conf_symm_apply (y : Config N) (p : Fin N × Fin 3) : (conf N).symm y p = y p.1 p.2 := rfl

private lemma conf_symm_dir (i : Fin N) (α : Fin 3) :
    (conf N).symm (Pi.single i (EuclideanSpace.single α 1)) = EuclideanSpace.single (i, α) 1 := by
  ext ⟨j, β⟩
  rw [conf_symm_apply]
  by_cases hj : j = i
  · subst hj
    simp [Prod.ext_iff]
  · simp [hj]

private lemma conf_measurePreserving (N : ℕ) : MeasurePreserving (conf N) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm volume volume := by
    refine ⟨MeasurableEquiv.measurable _, Eq.symm (Measure.pi_eq fun s _ ↦ ?_)⟩
    rw [MeasurableEquiv.map_apply]
    have h2 : (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ).symm ⁻¹' univ.pi s = univ.pi fun i ↦ univ.pi fun α ↦ s (i, α) := by
      ext x
      simp [Set.mem_pi, MeasurableEquiv.coe_curry_symm, Function.uncurry]
    rw [h2, volume_pi_pi]
    simp only [volume_pi_pi, Fintype.prod_prod_type]
  have h3 : MeasurePreserving (fun (a : Fin N → Fin 3 → ℝ) (i : Fin N) ↦ WithLp.toLp 2 (a i)) volume volume :=
    volume_preserving_pi fun _ ↦ PiLp.volume_preserving_toLp (Fin 3)
  exact h3.comp (h1.symm.comp (PiLp.volume_preserving_ofLp (Fin N × Fin 3)))

private lemma conf_emb (N : ℕ) : MeasurableEmbedding (conf N) := (conf N).toHomeomorph.measurableEmbedding

/-! ### The Fourier transform of a wave function -/

open FourierTransform in
/-- Plancherel's formula and continuity, for functions on the configuration space that vanish outside a bounded set. -/
private lemma conf_fourier {B : Set (Config N)} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) {f : Config N → ℂ} {u : ℕ → Config N → ℂ}
    (hu : ∀ n x, x ∉ B → u n x = 0) (hs : ∀ n, HasCompactSupport (u n)) (hc : ∀ n, ContDiff ℝ ∞ (u n)) (hf : MemLp f 2 volume)
    (hlim : Tendsto (fun n ↦ eLpNorm (u n - f) 2 volume) atTop (𝓝 0)) :
    MemLp (𝓕 (f ∘ conf N)) 2 volume ∧ ∫ ξ, ‖𝓕 (f ∘ conf N) ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∧
      ∀ ξ, Tendsto (fun n ↦ 𝓕 (u n ∘ conf N) ξ) atTop (𝓝 (𝓕 (f ∘ conf N) ξ)) := by
  have hmp := conf_measurePreserving N
  have hB' : MeasurableSet (conf N ⁻¹' B) := (conf N).continuous.measurable hB
  have hBf' : volume (conf N ⁻¹' B) ≠ ⊤ := by rw [hmp.measure_preimage hB.nullMeasurableSet]; exact hBf
  have hu2 : ∀ n, MemLp (u n) 2 volume := fun n ↦ (hc n).continuous.memLp_of_hasCompactSupport (hs n)
  have hf' : MemLp (f ∘ conf N) 2 volume := hf.comp_measurePreserving hmp
  have hs' : ∀ n, HasCompactSupport (u n ∘ conf N) := fun n ↦ (hs n).comp_homeomorph (conf N).toHomeomorph
  have hc' : ∀ n, ContDiff ℝ ∞ (u n ∘ conf N) := fun n ↦ (hc n).comp (conf N).contDiff
  have hu' : ∀ n x, x ∉ conf N ⁻¹' B → (u n ∘ conf N) x = 0 := fun n x hx ↦ hu n _ hx
  have hlim' : Tendsto (fun n ↦ eLpNorm (u n ∘ conf N - f ∘ conf N) 2 volume) atTop (𝓝 0) := by
    refine hlim.congr fun n ↦ ?_
    exact (eLpNorm_comp_measurePreserving ((hu2 n).aestronglyMeasurable.sub hf.aestronglyMeasurable) hmp).symm
  have h1 := fourier_plancherel hB' hBf' hu' hs' hc' hf' hlim'
  refine ⟨h1.1, ?_, fun ξ ↦ fourier_tendsto hB' hBf' hu' (fun n ↦ (hc' n).continuous.memLp_of_hasCompactSupport (hs' n)) hf' hlim' ξ⟩
  rw [integral_sq_eq h1.1, h1.2, eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp, integral_sq_eq hf]

/-- The amplitude of the momentum `ξ`. -/
private def amp (ψ : Wave N d) (s : Fin N → Fin d) (ξ : Coord N) : ℂ := FourierTransform.fourier (ψ s ∘ conf N) ξ

private lemma test_zero {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {φ : Wave N d} (hφ : IsTest D φ)
    (s : Fin N → Fin d) {x : Config N} (hx : x ∉ Metric.closedBall (0 : Config N) R) : x ∉ tsupport (φ s) := by
  intro h
  refine hx ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
  intro i
  exact mem_closedBall_zero_iff.1 (hD ((hφ s).2.2 h i))

private lemma amp_test {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (α : Fin 3) (s : Fin N → Fin d) (ξ : Coord N) :
    amp (partialD i α φ) s ξ = (2 * Real.pi * Complex.I) * (ξ (i, α) : ℝ) * amp φ s ξ := by
  have h1 := fourier_deriv ((hφ s).2.1.comp_homeomorph (conf N).toHomeomorph) ((hφ s).1.comp (conf N).contDiff)
    (EuclideanSpace.single (i, α) 1) ξ
  have h2 : (fun x ↦ fderiv ℝ (φ s ∘ conf N) x (EuclideanSpace.single (i, α) 1)) = partialD i α φ s ∘ conf N := by
    ext x
    rw [(conf N).comp_right_fderiv]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply, partialD, ContinuousLinearEquiv.coe_coe]
    rw [← conf_symm_dir, ContinuousLinearEquiv.apply_symm_apply]
  have h3 : inner ℝ ξ (EuclideanSpace.single (i, α) (1 : ℝ)) = ξ (i, α) := by simp [EuclideanSpace.inner_single_right]
  rw [h3] at h1
  unfold amp
  rw [← h2]
  exact h1

/-- The momentum amplitudes of a gradient. -/
private lemma amp_gradient {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {i : Fin N} {ψ : Wave N d}
    {g : Fin 3 → Wave N d} (h : IsGradient D i ψ g) (s : Fin N → Fin d) (α : Fin 3) :
    MemLp (amp (g α) s) 2 volume ∧ ∫ ξ, ‖amp (g α) s ξ‖ ^ 2 = ∫ x, ‖g α s x‖ ^ 2 ∧
      ∀ ξ, amp (g α) s ξ = (2 * Real.pi * Complex.I) * (ξ (i, α) : ℝ) * amp ψ s ξ := by
  obtain ⟨hψ, hg, φ, hφ, h1, h2⟩ := h
  have hBm : MeasurableSet (Metric.closedBall (0 : Config N) R) := Metric.isClosed_closedBall.measurableSet
  have hBf : volume (Metric.closedBall (0 : Config N) R) ≠ ⊤ := measure_closedBall_lt_top.ne
  have a1 := conf_fourier hBm hBf (fun n x hx ↦ image_eq_zero_of_notMem_tsupport (test_zero hR hD (hφ n) s hx)) (fun n ↦ (hφ n s).2.1)
    (fun n ↦ (hφ n s).1) (hψ s) (h1 s)
  have a2 := conf_fourier hBm hBf (u := fun n ↦ partialD i α (φ n) s)
    (fun n x hx ↦ by
      have h3 : fderiv ℝ (φ n s) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h4 ↦ test_zero hR hD (hφ n) s hx (tsupport_fderiv_subset ℝ h4)
      simp [partialD, h3])
    (fun n ↦ (hφ n s).2.1.fderiv_apply ℝ _)
    (fun n ↦ ((hφ n s).1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const) (hg α s) (h2 α s)
  refine ⟨a2.1, a2.2.1, fun ξ ↦ ?_⟩
  refine tendsto_nhds_unique (a2.2.2 ξ) ?_
  refine ((a1.2.2 ξ).const_mul ((2 * Real.pi * Complex.I) * (ξ (i, α) : ℝ))).congr fun n ↦ ?_
  exact (amp_test (hφ n) i α s ξ).symm

/-- A wave function with gradients in all positions is a limit of test functions; without particles this is clear. -/
private lemma exists_approx {D : Set E3} {ψ : Wave N d} {g : Fin N → Fin 3 → Wave N d} (hg : ∀ i, IsGradient D i ψ (g i)) :
    ∃ φ : ℕ → Wave N d, (∀ n, IsTest D (φ n)) ∧ ∀ s, Tendsto (fun n ↦ eLpNorm (φ n s - ψ s) 2 volume) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have hconst : ∀ s, ContDiff ℝ ∞ (ψ s) := fun s ↦ by
      have h : ψ s = fun _ ↦ ψ s 0 := funext fun x ↦ congrArg (ψ s) (Subsingleton.elim _ _)
      rw [h]; exact contDiff_const
    refine ⟨fun _ ↦ ψ, fun _ s ↦ ⟨hconst s, HasCompactSupport.of_compactSpace _, fun x _ i ↦ i.elim0⟩, fun s ↦ ?_⟩
    simp
  · obtain ⟨-, -, φ, hφ, h1, -⟩ := hg ⟨0, hN⟩
    exact ⟨φ, hφ, h1⟩

private lemma amp_wave {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {ψ : Wave N d} (hψ : IsL2 ψ)
    {g : Fin N → Fin 3 → Wave N d} (hg : ∀ i, IsGradient D i ψ (g i)) (s : Fin N → Fin d) :
    MemLp (amp ψ s) 2 volume ∧ ∫ ξ, ‖amp ψ s ξ‖ ^ 2 = ∫ x, ‖ψ s x‖ ^ 2 := by
  obtain ⟨φ, hφ, h1⟩ := exists_approx hg
  have a1 := conf_fourier Metric.isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne
    (fun n x hx ↦ image_eq_zero_of_notMem_tsupport (test_zero hR hD (hφ n) s hx)) (fun n ↦ (hφ n s).2.1)
    (fun n ↦ (hφ n s).1) (hψ s) (h1 s)
  exact ⟨a1.1, a1.2.1⟩

/-! ### Jensen's inequality in momentum space -/

/-- The density of the momentum. -/
private def dens (ψ : Wave N d) (ξ : Coord N) : ℝ := ∑ s, ‖amp ψ s ξ‖ ^ 2

private lemma dens_nonneg (ψ : Wave N d) (ξ : Coord N) : 0 ≤ dens ψ ξ := Finset.sum_nonneg fun s _ ↦ by positivity

private lemma dens_integral {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {ψ : Wave N d} (hψ : IsL2 ψ)
    {g : Fin N → Fin 3 → Wave N d} (hg : ∀ i, IsGradient D i ψ (g i)) : Integrable (dens ψ) ∧ ∫ ξ, dens ψ ξ = normSq ψ := by
  have h1 : ∀ s, Integrable fun ξ ↦ ‖amp ψ s ξ‖ ^ 2 := fun s ↦ (amp_wave hR hD hψ hg s).1.norm.integrable_sq
  refine ⟨integrable_finsetSum _ fun s _ ↦ h1 s, ?_⟩
  unfold dens
  rw [integral_finsetSum _ fun s _ ↦ h1 s]
  exact Finset.sum_congr rfl fun s _ ↦ (amp_wave hR hD hψ hg s).2

private lemma dens_moment {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {ψ : Wave N d}
    {g : Fin N → Fin 3 → Wave N d} (hg : ∀ i, IsGradient D i ψ (g i)) :
    Integrable (fun ξ : Coord N ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * dens ψ ξ) ∧
      ∫ ξ : Coord N, (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * dens ψ ξ = ∑ i, ∑ α, normSq (g i α) := by
  have h1 : ∀ i α s, Integrable fun ξ ↦ ‖amp (g i α) s ξ‖ ^ 2 := fun i α s ↦ (amp_gradient hR hD (hg i) s α).1.norm.integrable_sq
  have h2 : (fun ξ : Coord N ↦ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * dens ψ ξ) = fun ξ ↦ ∑ i, ∑ α, ∑ s, ‖amp (g i α) s ξ‖ ^ 2 := by
    ext ξ
    have h3 : ∀ i α s, ‖amp (g i α) s ξ‖ ^ 2 = (2 * Real.pi) ^ 2 * (ξ (i, α) ^ 2 * ‖amp ψ s ξ‖ ^ 2) := by
      intro i α s
      rw [(amp_gradient hR hD (hg i) s α).2.2 ξ]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    simp only [h3, ← Finset.mul_sum]
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, dens, mul_assoc]
    simp only [← Finset.sum_mul, Real.norm_eq_abs, sq_abs]
  rw [h2]
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun s _ ↦ h1 i α s, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun s _ ↦ h1 i α s]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun α _ ↦ integrable_finsetSum _ fun s _ ↦ h1 i α s]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ h1 i α s]
  exact Finset.sum_congr rfl fun s _ ↦ (amp_gradient hR hD (hg i) s α).2.1

/-- The Gaussian weight. -/
private def gau (c : ℝ) (ξ : Coord N) : ℝ := Real.exp (-(c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)))

private lemma gau_continuous (c : ℝ) : Continuous (gau c : Coord N → ℝ) := by unfold gau; fun_prop

private lemma gau_integrable {c : ℝ} (hc : 0 < c) : Integrable (gau c : Coord N → ℝ) := by
  have h1 := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Coord N) (b := ((c * (2 * Real.pi) ^ 2 : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; positivity) 0 0
  refine h1.norm.congr (Eventually.of_forall fun ξ ↦ ?_)
  simp only [Complex.norm_exp, gau]
  congr 1
  simp only [zero_mul, add_zero]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma gau_dens_integrable {ψ : Wave N d} {c : ℝ} (hc : 0 ≤ c) (h : Integrable (dens ψ)) :
    Integrable fun ξ ↦ gau c ξ * dens ψ ξ := by
  refine h.bdd_mul (c := 1) (gau_continuous c).aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_eq_abs, gau, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

/-- Jensen: `exp(-c |∇ψ|²) ≤ ∫ exp(-c (2πξ)²) |ψ̂(ξ)|² dξ` for a normalised function. -/
private lemma jensen {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {ψ : Wave N d} (hψ : IsL2 ψ)
    {g : Fin N → Fin 3 → Wave N d} (hg : ∀ i, IsGradient D i ψ (g i)) (h1 : normSq ψ = 1) {c : ℝ} (hc : 0 ≤ c) :
    Real.exp (-(c * ∑ i, ∑ α, normSq (g i α))) ≤ ∫ ξ, gau c ξ * dens ψ ξ := by
  obtain ⟨i1, e1⟩ := dens_integral hR hD hψ hg
  obtain ⟨i2, e2⟩ := dens_moment hR hD hg
  rw [h1] at e1
  set q := ∑ i, ∑ α, normSq (g i α) with hq
  have h2 : ∫ ξ, Real.exp (-(c * q)) * ((1 + c * q) * dens ψ ξ - c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * dens ψ ξ)) = Real.exp (-(c * q)) := by
    rw [integral_const_mul, integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, e1, e2]
    ring
  rw [← h2]
  refine integral_mono (((i1.const_mul _).sub (i2.const_mul _)).const_mul _) (gau_dens_integrable hc i1) fun ξ ↦ ?_
  have h3 : Real.exp (-(c * q)) * (1 + c * q - c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)) ≤ gau c ξ := by
    have h4 := Real.add_one_le_exp (c * q - c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2))
    have h5 : gau c ξ = Real.exp (-(c * q)) * Real.exp (c * q - c * ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2)) := by
      rw [gau, ← Real.exp_add]; congr 1; ring
    rw [h5]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have h6 := mul_le_mul_of_nonneg_right h3 (dens_nonneg ψ ξ)
  refine le_trans (le_of_eq ?_) h6
  ring

/-! ### Bessel's inequality with plane waves -/

private lemma bessel {B : Set (Config N)} (hB : MeasurableSet B) (hBf : volume B ≠ ⊤) (F : Finset ℕ) {ψ : ℕ → Wave N d}
    (hL : ∀ k, IsL2 (ψ k)) (hv : ∀ k s, ∀ᵐ x, x ∉ B → ψ k s x = 0)
    (ho : ∀ k ∈ F, ∀ l ∈ F, ip (ψ k) (ψ l) = if k = l then 1 else 0) (s : Fin N → Fin d) (ξ : Coord N) :
    ∑ k ∈ F, ‖amp (ψ k) s ξ‖ ^ 2 ≤ volume.real B := by
  let v : F → PiLp 2 (fun _ : Fin N → Fin d ↦ Lp ℂ 2 (volume : Measure (Config N))) :=
    fun k ↦ WithLp.toLp 2 fun s ↦ (hL k s).toLp (ψ k s)
  have hvo : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro k l
    have h1 : inner ℂ (v k) (v l) = ip (ψ k) (ψ l) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hL k s).coeFn_toLp, (hL l s).coeFn_toLp] with x h1 h2
      simp only [v, h1, h2, RCLike.inner_apply]
      ring
    rw [h1, ho k k.2 l l.2]
    simp only [Subtype.ext_iff]
  let e : Config N → ℂ := B.indicator fun x ↦ (Real.fourierChar (inner ℝ ((conf N).symm x) ξ) : ℂ)
  have hem : AEStronglyMeasurable (fun x : Config N ↦ (Real.fourierChar (inner ℝ ((conf N).symm x) ξ) : ℂ)) volume := by
    refine Continuous.aestronglyMeasurable ?_
    exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp ((conf N).symm.continuous.inner continuous_const))
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBf.lt_top⟩
  have heL : MemLp e 2 volume := by
    refine (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 ?_
    exact MemLp.of_bound hem.restrict 1 (Eventually.of_forall fun x ↦ by simp)
  let E : PiLp 2 (fun _ : Fin N → Fin d ↦ Lp ℂ 2 (volume : Measure (Config N))) := WithLp.toLp 2 (Pi.single s (heL.toLp e))
  have hE : ‖E‖ ^ 2 = volume.real B := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single s]
    · have h1 : E s = heL.toLp e := by simp [E]
      rw [h1, Lp.norm_toLp, ← integral_sq_eq heL]
      have h2 : (fun x ↦ ‖e x‖ ^ 2) = B.indicator 1 := by
        ext x
        by_cases hx : x ∈ B <;> simp [e, hx]
      rw [h2, integral_indicator_one hB]
    · intro t _ ht
      simp [E, ht]
    · simp
  have hin : ∀ k : F, ‖inner ℂ (v k) E‖ = ‖amp (ψ k) s ξ‖ := by
    intro k
    have h1 : inner ℂ (v k) E = conj (amp (ψ k) s ξ) := by
      rw [PiLp.inner_apply, Finset.sum_eq_single s]
      · have h1 : E s = heL.toLp e := by simp [E]
        have h2 : amp (ψ k) s ξ = ∫ x, Real.fourierChar (-inner ℝ ((conf N).symm x) ξ) • ψ k s x := by
          rw [← (conf_measurePreserving N).integral_comp (conf_emb N)]
          simp only [ContinuousLinearEquiv.symm_apply_apply]
          rfl
        rw [h1, L2.inner_def, h2, ← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [(hL k s).coeFn_toLp, heL.coeFn_toLp, hv k s] with x h3 h4 h5
        simp only [v, h3, h4, RCLike.inner_apply]
        by_cases hx : x ∈ B
        · simp only [e, Set.indicator_of_mem hx, Circle.smul_def, smul_eq_mul, map_mul, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
            Complex.conj_conj]
        · simp [e, hx, h5 hx]
      · intro t _ ht
        simp [E, ht]
      · simp
    rw [h1, RCLike.norm_conj]
  have h1 := hvo.sum_inner_products_le (s := Finset.univ) E
  rw [hE] at h1
  simp only [hin] at h1
  rw [← Finset.sum_coe_sort F fun k ↦ ‖amp (ψ k) s ξ‖ ^ 2]
  exact h1

/-! ### The partition sum -/

/-- `∑ₖ exp(-c |∇ψₖ|²)` is bounded, for all orthonormal families in the region. -/
private lemma partition {sys : Matter N} {D : Set E3} {R : ℝ} (hR : 0 ≤ R) (hD : D ⊆ Metric.closedBall 0 R) {c : ℝ} (hc : 0 < c)
    {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) (h1 : ∀ k, ϱ.weight k ≠ 0 → normSq (ϱ.wave k) = 1)
    {g : Fin N → ℕ → Fin 3 → Wave N sys.d} (hg : ∀ i k, IsGradient D i (ϱ.wave k) (g i k)) (F : Finset ℕ)
    (hF : ∀ k ∈ F, ϱ.weight k ≠ 0) :
    ∑ k ∈ F, Real.exp (-(c * ∑ i, ∑ α, normSq (g i k α))) ≤
      ∫ ξ : Coord N, gau c ξ * (Fintype.card (Fin N → Fin sys.d) * volume.real (Metric.closedBall (0 : Config N) R)) := by
  have i1 : ∀ k, Integrable fun ξ ↦ gau c ξ * dens (ϱ.wave k) ξ := fun k ↦
    gau_dens_integrable hc.le (dens_integral hR hD (hϱ.isL2 k) fun i ↦ hg i k).1
  have hv : ∀ k s, ∀ᵐ x, x ∉ Metric.closedBall (0 : Config N) R → ϱ.wave k s x = 0 := by
    intro k s
    filter_upwards [hϱ.support k s] with x hx hxB
    refine hx fun h ↦ hxB ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
    exact fun i ↦ mem_closedBall_zero_iff.1 (hD (h i))
  calc ∑ k ∈ F, Real.exp (-(c * ∑ i, ∑ α, normSq (g i k α)))
      ≤ ∑ k ∈ F, ∫ ξ, gau c ξ * dens (ϱ.wave k) ξ :=
        Finset.sum_le_sum fun k hk ↦ jensen hR hD (hϱ.isL2 k) (fun i ↦ hg i k) (h1 k (hF k hk)) hc.le
    _ = ∫ ξ, ∑ k ∈ F, gau c ξ * dens (ϱ.wave k) ξ := (integral_finsetSum _ fun k _ ↦ i1 k).symm
    _ ≤ _ := by
        refine integral_mono (integrable_finsetSum _ fun k _ ↦ i1 k) ((gau_integrable hc).mul_const _) fun ξ ↦ ?_
        simp only [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        unfold dens
        rw [Finset.sum_comm]
        refine (Finset.sum_le_sum fun s _ ↦ bessel Metric.isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne F hϱ.isL2 hv
          (fun k hk l hl ↦ hϱ.orthonormal k l (hF k hk) (hF l hl)) s ξ).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The inequality of Gibbs for one term. -/
private lemma gibbs {w a : ℝ} (hw : 0 < w) : w - Real.exp (-a) ≤ w * a - Real.negMulLog w := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-a)) hw)
  rw [Real.log_div (Real.exp_pos _).ne' hw.ne', Real.log_exp] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hw.le
  have h3 : w * (Real.exp (-a) / w - 1) = Real.exp (-a) - w := by field_simp
  rw [h3] at h2
  rw [Real.negMulLog]
  linarith

/-! ### States -/

private lemma normSq_nonneg (ψ : Wave N d) : 0 ≤ normSq ψ :=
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

/-- The same particles with twice the coupling. -/
private def twice (sys : Matter N) : Matter N :=
  { sys with
    G := 2 * sys.G
    charge := fun k ↦ √2 * sys.charge k
    G_nonneg := mul_nonneg zero_le_two sys.G_nonneg }

private lemma twice_coupling (sys : Matter N) (i j : Fin N) : (twice sys).coupling i j = 2 * sys.coupling i j := by
  have h1 : (twice sys).coupling i j = √2 * sys.q i * (√2 * sys.q j) - 2 * sys.G * sys.m i * sys.m j := rfl
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  rw [h1, Matter.coupling]
  linear_combination (sys.q i * sys.q j) * h2

/-- Half of the kinetic energy bounds the Coulomb energy: `K + 2 U` is bounded below. -/
private lemma coulomb_half (sys : Matter N) (D : Set E3) :
    ∃ C, ∀ ϱ K U, IsState sys D ϱ → HasEnergies .nonrelativistic sys D ϱ K U → C ≤ K + 2 * U := by
  obtain ⟨C, hC⟩ := prove_nonrelativistic_bounded_below (twice sys) D 1 one_pos
  refine ⟨C, fun ϱ K U hϱ h ↦ hC ?_⟩
  rw [one_smul]
  obtain ⟨hK, A, hA, hU⟩ := h
  refine ⟨ϱ, K, 2 * U, ⟨hϱ.1, hϱ.2, hϱ.3, hϱ.4, hϱ.5, hϱ.6, hϱ.7, hϱ.8⟩, by simp, ⟨hK, A, hA, ?_⟩, rfl⟩
  rw [hU, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [twice_coupling]; ring

/-- The entropy as a sum of real numbers. -/
private lemma entropy_hasSum {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} (hϱ : IsState sys D ϱ) {s : ℝ} (hs : 0 ≤ s)
    (h : entropy sys ϱ = ENNReal.ofReal s) : HasSum (fun k ↦ Real.negMulLog (ϱ.weight k)) (s / sys.kB) := by
  have hk := sys.kB_pos
  have h1 : ∀ k, ϱ.weight k ≤ 1 := fun k ↦ le_hasSum hϱ.weight_sum k fun l _ ↦ hϱ.weight_nonneg l
  have h2 : ∀ k, 0 ≤ sys.kB * Real.negMulLog (ϱ.weight k) := fun k ↦
    mul_nonneg hk.le (Real.negMulLog_nonneg (hϱ.weight_nonneg k) (h1 k))
  unfold entropy at h
  have h3 : ∑' k, ENNReal.ofReal (sys.kB * Real.negMulLog (ϱ.weight k)) ≠ ⊤ := by rw [h]; exact ENNReal.ofReal_ne_top
  have h4 : Summable fun k ↦ sys.kB * Real.negMulLog (ϱ.weight k) :=
    (ENNReal.summable_toReal h3).congr fun k ↦ ENNReal.toReal_ofReal (h2 k)
  rw [← ENNReal.ofReal_tsum_of_nonneg h2 h4, ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg h2) hs] at h
  have h5 := h4.hasSum
  rw [h] at h5
  convert h5.div_const sys.kB using 1
  ext k
  field_simp

/-- Half of the kinetic energy minus `T` times the entropy is bounded below. -/
private lemma half_kinetic (sys : Matter N) (D : Set E3) (hbd : Bornology.IsBounded D) (T : ℝ) (hT : 0 < T) :
    ∃ C, ∀ ϱ, IsState sys D ϱ → ∀ s, 0 ≤ s → entropy sys ϱ = ENNReal.ofReal s → ∀ k : Fin N → ℝ,
      (∀ i, IsKineticEnergy .nonrelativistic sys D ϱ i (k i)) → C ≤ (∑ i, k i) / 2 - T * s := by
  obtain ⟨R, hR, hD⟩ := hbd.subset_closedBall_lt 0 0
  have hkB := sys.kB_pos
  have hh := sys.hbar_pos
  have hm : ∀ i, 0 < sys.m i := fun i ↦ sys.mass_pos _
  set M : ℝ := ∑ i, sys.m i + 1 with hM
  have hM0 : 0 < M := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ (hm i).le; linarith
  have hmM : ∀ i, sys.m i ≤ M := fun i ↦ by
    have := Finset.single_le_sum (f := fun i ↦ sys.m i) (fun i _ ↦ (hm i).le) (Finset.mem_univ i)
    linarith
  set c : ℝ := sys.hbar ^ 2 / (4 * (sys.kB * T) * M) with hc
  have hc0 : 0 < c := by positivity
  set Z : ℝ := ∫ ξ : Coord N, gau c ξ * (Fintype.card (Fin N → Fin sys.d) * volume.real (Metric.closedBall (0 : Config N) R)) with hZ
  refine ⟨sys.kB * T * (1 - Z), fun ϱ hϱ s hs hent k hk ↦ ?_⟩
  have hk' : ∀ i, ∃ g : ℕ → Fin 3 → Wave N sys.d, (∀ k, IsGradient D i (ϱ.wave k) (g k)) ∧
      HasSum (fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (∑ α, normSq (g k α)) / (2 * sys.m i))) (k i) := hk
  choose g hg hsum using hk'
  have hS := entropy_hasSum hϱ hs hent
  have hK := hasSum_sum fun i (_ : i ∈ Finset.univ) ↦ hsum i
  let y : ℕ → ℝ := fun l ↦ if ϱ.weight l ≠ 0 then Real.exp (-(c * ∑ i, ∑ α, normSq (g i l α))) else 0
  have hy0 : ∀ l, 0 ≤ y l := fun l ↦ by
    simp only [y]; split_ifs
    exacts [(Real.exp_pos _).le, le_rfl]
  have hyF : ∀ F : Finset ℕ, ∑ l ∈ F, y l ≤ Z := fun F ↦ by
    simp only [y]
    rw [← Finset.sum_filter]
    exact partition hR.le hD hc0 hϱ (fun k hk ↦ normSq_eq_one hϱ hk) hg _ fun k hk ↦ (Finset.mem_filter.1 hk).2
  have hys : Summable y := summable_of_sum_le hy0 hyF
  have hyZ : ∑' l, y l ≤ Z := hys.tsum_le_of_sum_le hyF
  have hterm : ∀ l, ϱ.weight l - y l ≤
      (2 * (sys.kB * T))⁻¹ * (∑ i, ϱ.weight l * (sys.hbar ^ 2 * (∑ α, normSq (g i l α)) / (2 * sys.m i))) -
        Real.negMulLog (ϱ.weight l) := by
    intro l
    by_cases hl : ϱ.weight l = 0
    · simp [y, hl]
    · have hw : 0 < ϱ.weight l := lt_of_le_of_ne (hϱ.weight_nonneg l) (Ne.symm hl)
      have h1 : y l = Real.exp (-(c * ∑ i, ∑ α, normSq (g i l α))) := by simp only [y]; exact ite_eq_left hl
      rw [h1]
      refine (gibbs hw).trans (sub_le_sub_right ?_ _)
      rw [← Finset.mul_sum, mul_left_comm (2 * (sys.kB * T))⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h2 : 0 ≤ ∑ α, normSq (g i l α) := Finset.sum_nonneg fun α _ ↦ normSq_nonneg _
      have h3 : c ≤ sys.hbar ^ 2 / (4 * (sys.kB * T) * sys.m i) := by
        rw [hc]
        have := hmM i
        have := hm i
        gcongr
      refine (mul_le_mul_of_nonneg_right h3 h2).trans (le_of_eq ?_)
      have := (hm i).ne'
      field_simp
      ring
  have hle := hasSum_le hterm (hϱ.weight_sum.sub hys.hasSum) ((hK.mul_left _).sub hS)
  have h5 : 1 - Z ≤ (2 * (sys.kB * T))⁻¹ * ∑ i, k i - s / sys.kB := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (mul_pos hkB hT).le
  refine h6.trans (le_of_eq ?_)
  field_simp

/-- In case (NR) the values `Tr ϱ H - T S(ϱ)` are bounded below in every bounded region, at every temperature. -/
theorem prove_free_energy_bounded_below (sys : Matter N) (D : Set E3) (hbd : Bornology.IsBounded D) (T : ℝ) (hT : 0 < T) :
    BddBelow (freeEnergies .nonrelativistic sys D T) := by
  obtain ⟨C₁, h1⟩ := coulomb_half sys D
  obtain ⟨C₂, h2⟩ := half_kinetic sys D hbd T hT
  refine ⟨C₁ / 2 + C₂, ?_⟩
  rintro f ⟨ϱ, K, U, s, hϱ, hs, hent, hE, rfl⟩
  have h3 := h1 ϱ K U hϱ hE
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := hE
  have h4 := h2 ϱ hϱ s hs hent k hk
  linarith

/-- The free energy is finite: proved in case (NR), assumed in case (R). -/
theorem free_energy_bounded_below (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hbd : Bornology.IsBounded Ω)
    (hb : κ = .relativistic → ∀ T V : ℝ, 0 < T → 0 < V → BddBelow (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T)) :
    ∀ T V : ℝ, 0 < T → 0 < V → BddBelow (freeEnergies κ sys (V ^ (1 / 3 : ℝ) • Ω) T) := by
  cases κ with
  | nonrelativistic => exact fun T V hT _ ↦ prove_free_energy_bounded_below sys _ (hbd.smul₀ _) T hT
  | relativistic => exact hb rfl

end StiffnessLimit
