/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.LowerBound
public import StiffnessLimit.Proofs.RelVariational
public import StiffnessLimit.Proofs.Spectral

/-! # States of every entropy exist -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Test functions in the form domain -/

private theorem fe_isL2 {D : Set E3} {φ : Wave N d} (h : IsTest D φ) : IsL2 φ := fun s ↦
  (h s).1.continuous.memLp_of_hasCompactSupport (h s).2.1

private theorem fe_isL2_partialD {D : Set E3} {φ : Wave N d} (h : IsTest D φ) (i : Fin N) (α : Fin 3) :
    IsL2 (partialD i α φ) := by
  intro s
  have h1 : Continuous (fderiv ℝ (φ s)) :=
    (h s).1.continuous_fderiv (by simp)
  have h2 : Continuous fun x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single α 1)) :=
    h1.clm_apply continuous_const
  have h3 : HasCompactSupport fun x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single α 1)) :=
    HasCompactSupport.fderiv_apply (𝕜 := ℝ) (h s).2.1 _
  exact h2.memLp_of_hasCompactSupport h3

private theorem fe_isTest_zero (D : Set E3) : IsTest D (0 : Wave N d) := by
  intro s
  refine ⟨contDiff_const, ?_, ?_⟩
  · change IsCompact (tsupport (0 : Config N → ℂ))
    rw [tsupport_zero]
    exact isCompact_empty
  · change tsupport (0 : Config N → ℂ) ⊆ box N D
    rw [tsupport_zero]
    exact empty_subset _

/-- A test function is in the form domain, with its partial derivatives as gradient. -/
private theorem fe_isGradient (D : Set E3) (i : Fin N) (φ : Wave N d) (hφ : IsTest D φ) :
    IsGradient D i φ (fun α ↦ partialD i α φ) := by
  refine ⟨fe_isL2 hφ, fe_isL2_partialD hφ i, fun _ ↦ φ, fun _ ↦ hφ, ?_, ?_⟩
  · intro s
    simp
  · intro α s
    simp

/-! ### The spectral measure of a test function has a finite first moment -/

private theorem fe_ip_self_re (ψ : Wave N d) : (ip ψ ψ).re = normSq ψ := by
  have h : ip ψ ψ = ((normSq ψ : ℝ) : ℂ) := by
    unfold ip normSq
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change conj (ψ s x) * ψ s x = ((‖ψ s x‖ ^ 2 : ℝ) : ℂ)
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem fe_ip_conj (φ ψ : Wave N d) : ip ψ φ = conj (ip φ ψ) := by
  unfold ip
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

private theorem fe_ip_re_comm (φ ψ : Wave N d) : (ip φ ψ).re = (ip ψ φ).re := by
  rw [fe_ip_conj φ ψ, Complex.conj_re]

private theorem fe_ip_smul (r : ℝ) (φ ψ : Wave N d) : ip φ (fun s x ↦ (r : ℂ) * ψ s x) = (r : ℂ) * ip φ ψ := by
  unfold ip
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only
  ring

private theorem fe_normSq_smul (r : ℝ) (ψ : Wave N d) : normSq (fun s x ↦ (r : ℂ) * ψ s x) = r ^ 2 * normSq ψ := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem fe_two_ip (r : ℝ) (φ ψ : Wave N d) (hφ : IsL2 φ) (hψ : IsL2 ψ) :
    2 * (r * (ip φ ψ).re) ≤ normSq φ + r ^ 2 * normSq ψ := by
  have h2 : IsL2 (fun s x ↦ (r : ℂ) * ψ s x : Wave N d) := fun s ↦ (hψ s).const_mul (r : ℂ)
  have h1 := (le_abs_self _).trans (abs_ip_re_le φ (fun s x ↦ (r : ℂ) * ψ s x) hφ h2)
  rw [fe_ip_smul, fe_normSq_smul, Complex.re_ofReal_mul] at h1
  linarith

private theorem fe_re (c r : ℝ) (f : Fin 3 → ℂ) (a b : ℂ) (h : (c : ℂ) ^ 2 * ∑ α, f α + (r : ℂ) * a = b) :
    c ^ 2 * ∑ α, (f α).re + r * a.re = b.re := by
  have h' := congrArg Complex.re h
  rw [Complex.add_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum] at h'
  exact h'

/-- `r |ψ|² - r² ⟨ψ, (p² + r)⁻¹ ψ⟩ ≤ ħ² |∇ψ|²`. -/
private theorem fe_resolvent_bound (sys : Matter N) (D : Set E3) (i : Fin N) (ψ : Wave N sys.d) (h : IsTest D ψ) (r : ℝ) (hr : 0 < r)
    (u : Wave N sys.d) (hu : IsResolvent sys D i r ψ u) :
    r * normSq ψ - r ^ 2 * (ip ψ u).re ≤ sys.hbar ^ 2 * ∑ α, normSq (partialD i α ψ) := by
  obtain ⟨g, hg, heq⟩ := hu
  have hψ := fe_isL2 h
  have A := fe_re _ _ _ _ _ (resolvent_weak sys D i r ψ u hψ g hg heq ψ _ (fe_isGradient D i ψ h))
  have B := fe_re _ _ _ _ _ (resolvent_weak sys D i r ψ u hψ g hg heq u g hg)
  simp only [fe_ip_self_re] at A B
  rw [fe_ip_re_comm u ψ] at B
  have P : 2 * (r * ∑ α, (ip (partialD i α ψ) (g α)).re) ≤ ∑ α, normSq (partialD i α ψ) + r ^ 2 * ∑ α, normSq (g α) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun α _ ↦ fe_two_ip r _ _ (fe_isL2_partialD h i α) (hg.2.1 α)
  have Q := fe_two_ip r ψ u hψ hg.1
  have P' := mul_le_mul_of_nonneg_left P (sq_nonneg sys.hbar)
  have Q' := mul_le_mul_of_nonneg_left Q hr.le
  linear_combination P' + Q' - 2 * r * A + r ^ 2 * B

/-- If `∫ r x / (x + r) dμ ≤ C` for all `r > 0` then `√x` is integrable. -/
private theorem fe_sqrt_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (h0 : μ (Iio 0) = 0) (C : ℝ)
    (h : ∀ r : ℝ, 0 < r → r * μ.real univ - r ^ 2 * ∫ x, (x + r)⁻¹ ∂μ ≤ C) : Integrable (fun x ↦ √x) μ := by
  have hpos : ∀ᵐ x ∂μ, 0 ≤ x := by
    have e : {x : ℝ | ¬0 ≤ x} = Iio 0 := by
      ext x
      simp
    rw [ae_iff, e]
    exact h0
  have hinv : ∀ r : ℝ, 0 < r → Integrable (fun x ↦ (x + r)⁻¹) μ := by
    intro r hr
    refine Integrable.mono' (integrable_const r⁻¹) (by fun_prop) ?_
    filter_upwards [hpos] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hr (by linarith)
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun x ↦ r - r ^ 2 * (x + r)⁻¹) μ := fun r hr ↦
    (integrable_const r).sub ((hinv r hr).const_mul _)
  have hval : ∀ (r x : ℝ), 0 < r → 0 ≤ x → r - r ^ 2 * (x + r)⁻¹ = x * (r / (x + r)) := by
    intro r x hr hx
    have : x + r ≠ 0 := by positivity
    field_simp
    ring
  have hbound : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 * (x + ((n : ℝ) + 1))⁻¹) ∂μ ≤ ENNReal.ofReal C := by
    intro n
    have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _ hr)]
    · refine ENNReal.ofReal_le_ofReal ?_
      rw [integral_sub (integrable_const _) ((hinv _ hr).const_mul _), integral_const, integral_const_mul, smul_eq_mul, mul_comm]
      exact h _ hr
    · filter_upwards [hpos] with x hx
      rw [hval _ x hr hx]
      positivity
  have hlim : ∀ x : ℝ, 0 ≤ x → Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 * (x + ((n : ℝ) + 1))⁻¹)) atTop
      (𝓝 (ENNReal.ofReal x)) := by
    intro x hx
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun n : ℕ ↦ x * (1 - x * (x + ((n : ℝ) + 1))⁻¹)) atTop (𝓝 (x * (1 - x * 0))) :=
      ((h1.inv_tendsto_atTop.const_mul x).const_sub 1).const_mul x
    rw [mul_zero, sub_zero, mul_one] at h2
    refine h2.congr fun n ↦ ?_
    have hr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have : x + ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [hval _ x hr hx]
    field_simp
    ring
  have hfin : ∫⁻ x, ENNReal.ofReal x ∂μ ≤ ENNReal.ofReal C := by
    calc ∫⁻ x, ENNReal.ofReal x ∂μ
        = ∫⁻ x, liminf (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 * (x + ((n : ℝ) + 1))⁻¹)) atTop ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hpos] with x hx
          exact (hlim x hx).liminf_eq.symm
      _ ≤ liminf (fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal (((n : ℝ) + 1) - ((n : ℝ) + 1) ^ 2 * (x + ((n : ℝ) + 1))⁻¹) ∂μ) atTop :=
          lintegral_liminf_le fun n ↦ by fun_prop
      _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal C) atTop := liminf_le_liminf (Eventually.of_forall hbound)
      _ = ENNReal.ofReal C := by simp
  have hx : Integrable (fun x : ℝ ↦ x) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hpos]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hx) (by fun_prop) ?_
  filter_upwards [hpos] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change √x ≤ 1 + x
  nlinarith [Real.sq_sqrt hx, sq_nonneg (√x - 1), Real.sqrt_nonneg x]

/-- A test function has a finite mean of `|p_i|`: its spectral measure integrates `√x`. -/
theorem sqrt_integrable_of_isTest (sys : Matter N) (D : Set E3) (i : Fin N) (ψ : Wave N sys.d) (h : IsTest D ψ) (μ : Measure ℝ)
    (hμ : IsSpectralMeasure sys D i ψ μ) : Integrable (fun x ↦ √x) μ := by
  obtain ⟨huniv, h0, hres⟩ := hμ
  have hfin : IsFiniteMeasure μ := ⟨by rw [huniv]; exact ENNReal.ofReal_lt_top⟩
  have hnn : 0 ≤ normSq ψ := Finset.sum_nonneg fun s _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hreal : μ.real univ = normSq ψ := by rw [measureReal_def, huniv, ENNReal.toReal_ofReal hnn]
  refine fe_sqrt_integrable μ h0 (sys.hbar ^ 2 * ∑ α, normSq (partialD i α ψ)) fun r hr ↦ ?_
  obtain ⟨u, hu, e⟩ := hres r hr
  rw [e, hreal]
  exact fe_resolvent_bound sys D i ψ h r hr u hu

/-! ### Slater determinants -/

/-- A function that vanishes at all points `p i` except `p j`. -/
private def orbital (p : Fin N → E3) (j : Fin N) (y : E3) : ℝ := ∏ i ∈ Finset.univ.erase j, ‖y - p i‖ ^ 2

private theorem orbital_contDiff (p : Fin N → E3) (j : Fin N) : ContDiff ℝ ∞ (orbital p j) := by
  unfold orbital
  exact contDiff_prod fun i _ ↦ (contDiff_id.sub contDiff_const).norm_sq ℝ

private theorem orbital_other (p : Fin N → E3) {i j : Fin N} (h : i ≠ j) : orbital p j (p i) = 0 := by
  unfold orbital
  exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ i⟩) (by simp)

private theorem orbital_self (p : Fin N → E3) (hp : Function.Injective p) (j : Fin N) : orbital p j (p j) ≠ 0 := by
  unfold orbital
  refine Finset.prod_ne_zero_iff.2 fun i hi ↦ pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 fun e ↦ ?_))
  exact (Finset.mem_erase.1 hi).1 (hp e).symm

/-- The matrix with the orbitals of each kind of fermions; the rows of the bosons are those of the unit matrix. -/
private def slater (sys : Matter N) (p : Fin N → E3) (x : Config N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if sys.fermion (sys.kind i) then (if sys.kind i = sys.kind j then orbital p j (x i) else 0) else if i = j then 1 else 0

private theorem slater_contDiff (sys : Matter N) (p : Fin N → E3) : ContDiff ℝ ∞ fun x ↦ (slater sys p x).det := by
  simp only [Matrix.det_apply']
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  simp only [slater, Matrix.of_apply]
  split_ifs
  · exact (orbital_contDiff p i).comp (contDiff_apply ℝ (fun _ : Fin N ↦ E3) (σ i))
  all_goals exact contDiff_const

private theorem slater_ne_zero (sys : Matter N) (p : Fin N → E3) (hp : Function.Injective p) : (slater sys p p).det ≠ 0 := by
  have h : slater sys p p = Matrix.diagonal fun i ↦ if sys.fermion (sys.kind i) then orbital p i (p i) else 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [slater]
    · simp [slater, hij, orbital_other p hij]
  rw [h, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
  split_ifs
  · exact orbital_self p hp i
  · exact one_ne_zero

private theorem slater_swap (sys : Matter N) (p : Fin N → E3) {i j : Fin N} (hij : i ≠ j) (hk : sys.kind i = sys.kind j) (x : Config N) :
    (slater sys p (x ∘ Equiv.swap i j)).det = (if sys.fermion (sys.kind i) then -1 else 1) * (slater sys p x).det := by
  have hkind : ∀ a, sys.kind (Equiv.swap i j a) = sys.kind a := by
    intro a
    by_cases h1 : a = i
    · rw [h1, Equiv.swap_apply_left, hk]
    by_cases h2 : a = j
    · rw [h2, Equiv.swap_apply_right, hk]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases hf : sys.fermion (sys.kind i)
  · have h : slater sys p (x ∘ Equiv.swap i j) = (slater sys p x).submatrix (Equiv.swap i j) id := by
      ext a b
      by_cases ha : sys.fermion (sys.kind a)
      · simp [slater, hkind, ha]
      · have h1 : a ≠ i := fun e ↦ ha (e ▸ hf)
        have h2 : a ≠ j := fun e ↦ ha (e ▸ hk ▸ hf)
        simp [slater, ha, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [h, Matrix.det_permute, Equiv.Perm.sign_swap hij]
    simp [hf]
  · have h : slater sys p (x ∘ Equiv.swap i j) = slater sys p x := by
      ext a b
      by_cases ha : sys.fermion (sys.kind a)
      · have h1 : a ≠ i := fun e ↦ hf (e ▸ ha)
        have h2 : a ≠ j := fun e ↦ hf (hk ▸ e ▸ ha)
        simp [slater, Equiv.swap_apply_of_ne_of_ne h1 h2]
      · simp [slater, ha]
    rw [h]
    simp [hf]

/-- For every ball there is a smooth function of the positions, not zero, that vanishes if a particle is outside the ball, and that has the
symmetry of the particles. -/
private theorem exists_symmetric (sys : Matter N) (c : E3) (r : ℝ) (hr : 0 < r) : ∃ Φ : Config N → ℝ, ContDiff ℝ ∞ Φ ∧
    (∀ x, Φ x ≠ 0 → ∀ i, x i ∈ Metric.closedBall c r) ∧
    (∀ i j, i ≠ j → sys.kind i = sys.kind j → ∀ x, Φ (x ∘ Equiv.swap i j) = (if sys.fermion (sys.kind i) then -1 else 1) * Φ x) ∧
    ∃ x, Φ x ≠ 0 := by
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  have hinf : (Metric.ball c r).Infinite := infinite_of_mem_nhds c (Metric.ball_mem_nhds c hr)
  let e : ℕ ↪ Metric.ball c r := hinf.natEmbedding
  let p : Fin N → E3 := fun i ↦ (e i : E3)
  have hp : Function.Injective p := fun i j hij ↦ Fin.ext (e.injective (Subtype.ext hij))
  refine ⟨fun x ↦ (∏ i, b (x i)) * (slater sys p x).det, ?_, ?_, ?_, p, ?_⟩
  · exact (contDiff_prod fun i _ ↦ b.contDiff.comp (contDiff_apply ℝ (fun _ : Fin N ↦ E3) i)).mul (slater_contDiff sys p)
  · intro x hx i
    have h1 : b (x i) ≠ 0 := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i (Finset.mem_univ i)
    have h2 : x i ∈ Function.support b := h1
    rw [b.support_eq] at h2
    exact Metric.ball_subset_closedBall h2
  · intro i j hij hk x
    have h1 : ∏ a, b ((x ∘ Equiv.swap i j) a) = ∏ a, b (x a) := Equiv.prod_comp (Equiv.swap i j) fun a ↦ b (x a)
    change (∏ a, b ((x ∘ Equiv.swap i j) a)) * _ = _
    rw [h1, slater_swap sys p hij hk x]
    ring
  · refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_) (slater_ne_zero sys p hp)
    exact (b.pos_of_mem_ball (e i).2).ne'

/-! ### One normalised state in each ball -/

/-- For every closed ball in the region there is a normalised test function with all particles in this ball, with the symmetry of the particles. -/
private theorem exists_wave (sys : Matter N) (hN : 0 < N) (D : Set E3) (c : E3) (r : ℝ) (hr : 0 < r) (hD : Metric.closedBall c r ⊆ D) :
    ∃ ψ : Wave N sys.d, IsTest D ψ ∧ ip ψ ψ = 1 ∧ (∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ Metric.closedBall c r) ∧
      (∀ s, (∃ i, sys.spinStates (sys.kind i) ≤ (s i : ℕ)) → ∀ x, ψ s x = 0) ∧
      ∀ i j, i ≠ j → sys.kind i = sys.kind j → ∀ s x,
        ψ (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = (if sys.fermion (sys.kind i) then -1 else 1) * ψ s x := by
  classical
  obtain ⟨Φ, hΦ, hsupp, hswap, x₀, hx₀⟩ := exists_symmetric sys c r hr
  have hd : 0 < sys.d := (sys.spinStates_pos (sys.kind ⟨0, hN⟩)).trans_le (sys.spinStates_le _)
  have hK : IsCompact {x : Config N | ∀ i, x i ∈ Metric.closedBall c r} := by
    have h := isCompact_univ_pi fun _ : Fin N ↦ isCompact_closedBall c r
    convert h using 1
    ext x
    simp [Set.mem_pi]
  have hcs : HasCompactSupport Φ := HasCompactSupport.intro hK fun x hx ↦ by
    by_contra hne
    exact hx (hsupp x hne)
  have hI : 0 < ∫ x, Φ x ^ 2 := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (hΦ.continuous.pow 2) ?_ (fun x ↦ sq_nonneg _) (pow_ne_zero 2 hx₀)
    exact hcs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by simp)
  set a : ℝ := (√(∫ x, Φ x ^ 2))⁻¹ with ha
  have ha2 : a ^ 2 * ∫ x, Φ x ^ 2 = 1 := by
    rw [ha, inv_pow, Real.sq_sqrt hI.le, inv_mul_cancel₀ hI.ne']
  let ψ : Wave N sys.d := fun s x ↦ if ∀ i, (s i : ℕ) = 0 then ((a * Φ x : ℝ) : ℂ) else 0
  have hψsupp : ∀ s x, ψ s x ≠ 0 → ∀ i, x i ∈ Metric.closedBall c r := by
    intro s x hx
    refine hsupp x fun h0 ↦ hx ?_
    simp [ψ, h0]
  refine ⟨ψ, ?_, ?_, hψsupp, ?_, ?_⟩
  · intro s
    refine ⟨?_, ?_, ?_⟩
    · by_cases hs : ∀ i, (s i : ℕ) = 0
      · have h1 : ψ s = fun x ↦ ((a * Φ x : ℝ) : ℂ) := by
          funext x
          simp only [ψ, ite_eq_left hs]
        rw [h1]
        exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hΦ)
      · have h1 : ψ s = fun _ ↦ 0 := by
          funext x
          simp only [ψ, ite_eq_right hs]
        rw [h1]
        exact contDiff_const
    · refine HasCompactSupport.intro hK fun x hx ↦ ?_
      by_contra hne
      exact hx (hψsupp s x hne)
    · refine (closure_minimal (fun x hx ↦ hψsupp s x hx) hK.isClosed).trans fun x hx i ↦ hD (hx i)
  · unfold ip
    have hs₀ : ∀ i : Fin N, (((fun _ ↦ ⟨0, hd⟩ : Fin N → Fin sys.d) i : Fin sys.d) : ℕ) = 0 := fun _ ↦ rfl
    rw [Finset.sum_eq_single (fun _ ↦ ⟨0, hd⟩ : Fin N → Fin sys.d)]
    · have h1 : ∀ x, conj (ψ (fun _ ↦ ⟨0, hd⟩) x) * ψ (fun _ ↦ ⟨0, hd⟩) x = ((a ^ 2 * Φ x ^ 2 : ℝ) : ℂ) := by
        intro x
        simp only [ψ, ite_eq_left hs₀, Complex.conj_ofReal]
        push_cast
        ring
      simp only [h1]
      rw [integral_complex_ofReal, integral_const_mul, ha2, Complex.ofReal_one]
    · intro s _ hs
      have h1 : ¬∀ i, (s i : ℕ) = 0 := fun h ↦ hs (funext fun i ↦ Fin.ext (h i))
      simp [ψ, ite_eq_right h1]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  · rintro s ⟨i, hi⟩ x
    have h1 : ¬∀ i, (s i : ℕ) = 0 := fun h ↦ by
      have h2 := sys.spinStates_pos (sys.kind i)
      have h3 := h i
      omega
    simp only [ψ, ite_eq_right h1]
  · intro i j hij hk s x
    have h1 : (∀ a, ((s ∘ Equiv.swap i j) a : ℕ) = 0) ↔ ∀ a, (s a : ℕ) = 0 :=
      ⟨fun h a ↦ by simpa using h (Equiv.swap i j a), fun h a ↦ h _⟩
    by_cases hs : ∀ a, (s a : ℕ) = 0
    · simp only [ψ, ite_eq_left hs, ite_eq_left (h1.2 hs), hswap i j hij hk x]
      split_ifs <;> push_cast <;> ring
    · simp only [ψ, ite_eq_right hs, ite_eq_right (mt h1.1 hs), mul_zero]

/-! ### The mixed state -/

/-- `M` orthonormal test functions with the symmetry of the particles. -/
private theorem exists_waves (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (M : ℕ) :
    ∃ ψ : ℕ → Wave N sys.d, (∀ k, IsTest Ω (ψ k)) ∧
      (∀ k l, k < M → l < M → ip (ψ k) (ψ l) = if k = l then 1 else 0) ∧
      (∀ k s, (∃ i, sys.spinStates (sys.kind i) ≤ (s i : ℕ)) → ∀ x, ψ k s x = 0) ∧
      ∀ k i j, i ≠ j → sys.kind i = sys.kind j → ∀ s x,
        ψ k (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = (if sys.fermion (sys.kind i) then -1 else 1) * ψ k s x := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  have hinf : Ω.Infinite := infinite_of_mem_nhds c₀ (hΩ.mem_nhds hc₀)
  let q : ℕ ↪ Ω := hinf.natEmbedding
  obtain ⟨V, hV, hdis⟩ := ((Set.finite_Iio M).image fun k ↦ (q k : E3)).t2_separation
  have hball : ∀ k, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (q k : E3) r ⊆ V (q k) ∩ Ω := fun k ↦
    Metric.nhds_basis_closedBall.mem_iff.1 (((hV _).2.inter hΩ).mem_nhds ⟨(hV _).1, (q k).2⟩)
  choose r hr hrV using hball
  choose ψ h1 h2 h3 h4 h5 using fun k ↦ exists_wave sys hN Ω (q k) (r k) (hr k) ((hrV k).trans inter_subset_right)
  refine ⟨ψ, h1, ?_, h4, h5⟩
  intro k l hk hl
  split_ifs with hkl
  · rw [← hkl]
    exact h2 k
  · have hne' : (q k : E3) ≠ q l := fun e ↦ hkl (q.injective (Subtype.ext e))
    have hd := hdis (mem_image_of_mem _ (mem_Iio.2 hk)) (mem_image_of_mem _ (mem_Iio.2 hl)) hne'
    have h0 : ∀ s x, conj (ψ k s x) * ψ l s x = 0 := by
      intro s x
      by_contra hne
      have hx1 : ψ k s x ≠ 0 := fun e ↦ hne (by simp [e])
      have hx2 : ψ l s x ≠ 0 := fun e ↦ hne (by simp [e])
      exact Set.disjoint_left.1 hd (hrV k (h3 k s x hx1 ⟨0, hN⟩)).1 (hrV l (h3 l s x hx2 ⟨0, hN⟩)).1
    simp [ip, h0]

/-- The weights `1/M` for `k < M`. -/
private def flat (M : ℕ) (k : ℕ) : ℝ := if k < M then (M : ℝ)⁻¹ else 0

private theorem flat_hasSum (M : ℕ) (X : ℕ → ℝ) : HasSum (fun k ↦ flat M k * X k) (∑ k ∈ Finset.range M, flat M k * X k) := by
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  have h : ¬k < M := fun h ↦ hk (Finset.mem_range.2 h)
  simp [flat, h]

private theorem flat_one {M : ℕ} (hM : 0 < M) : HasSum (flat M) 1 := by
  have h := flat_hasSum M fun _ ↦ 1
  have e : ∑ k ∈ Finset.range M, flat M k * 1 = 1 := by
    rw [Finset.sum_congr rfl fun k hk ↦ show flat M k * 1 = (M : ℝ)⁻¹ by simp [flat, Finset.mem_range.1 hk]]
    have : (M : ℝ) ≠ 0 := by positivity
    simp [this]
  rw [e] at h
  simpa using h

private theorem flat_entropy (sys : Matter N) {M : ℕ} (hM : 0 < M) (ψ : ℕ → Wave N sys.d) :
    entropy sys ⟨flat M, ψ⟩ = ENNReal.ofReal (sys.kB * Real.log M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  unfold entropy
  rw [tsum_eq_sum (s := Finset.range M)]
  · have e : ∀ k ∈ Finset.range M, ENNReal.ofReal (sys.kB * Real.negMulLog (flat M k)) =
        ENNReal.ofReal (sys.kB * ((M : ℝ)⁻¹ * Real.log M)) := by
      intro k hk
      simp [flat, Finset.mem_range.1 hk, Real.negMulLog, Real.log_inv]
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul hM'.le]
    congr 1
    field_simp
  · intro k hk
    have h : ¬k < M := fun h ↦ hk (Finset.mem_range.2 h)
    simp [flat, h]

private theorem flat_state (sys : Matter N) (Ω : Set E3) {M : ℕ} (hM : 0 < M) (ψ : ℕ → Wave N sys.d) (h1 : ∀ k, IsTest Ω (ψ k))
    (h2 : ∀ k l, k < M → l < M → ip (ψ k) (ψ l) = if k = l then 1 else 0)
    (h4 : ∀ k s, (∃ i, sys.spinStates (sys.kind i) ≤ (s i : ℕ)) → ∀ x, ψ k s x = 0)
    (h5 : ∀ k i j, i ≠ j → sys.kind i = sys.kind j → ∀ s x,
      ψ k (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = (if sys.fermion (sys.kind i) then -1 else 1) * ψ k s x)
    (h6 : ∀ k, ¬k < M → ψ k = 0) :
    IsState sys Ω ⟨flat M, ψ⟩ := by
  have hlt : ∀ k, flat M k ≠ 0 → k < M := fun k hk ↦ by
    by_contra h
    exact hk (by simp [flat, h])
  refine ⟨fun k ↦ ?_, flat_one hM, fun k ↦ fe_isL2 (h1 k), fun k l hk hl ↦ h2 k l (hlt k hk) (hlt l hl), fun k s ↦ ?_,
    fun k s hs ↦ Eventually.of_forall (h4 k s hs), fun k i j hij hk s ↦ Eventually.of_forall (h5 k i j hij hk s), fun k hk ↦ h6 k fun h ↦ ?_⟩
  · change 0 ≤ flat M k
    unfold flat
    split_ifs <;> positivity
  · refine Eventually.of_forall fun x hx ↦ ?_
    by_contra hne
    exact hx ((h1 k s).2.2 (subset_tsupport _ hne))
  · have h7 : (M : ℝ)⁻¹ = 0 := by simpa [flat, h] using hk
    exact inv_ne_zero (Nat.cast_ne_zero.2 hM.ne') h7

/-- The first `M` functions, followed by zero functions. -/
private theorem exists_waves_zero (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (M : ℕ) :
    ∃ ψ : ℕ → Wave N sys.d, (∀ k, IsTest Ω (ψ k)) ∧
      (∀ k l, k < M → l < M → ip (ψ k) (ψ l) = if k = l then 1 else 0) ∧
      (∀ k s, (∃ i, sys.spinStates (sys.kind i) ≤ (s i : ℕ)) → ∀ x, ψ k s x = 0) ∧
      (∀ k i j, i ≠ j → sys.kind i = sys.kind j → ∀ s x,
        ψ k (s ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = (if sys.fermion (sys.kind i) then -1 else 1) * ψ k s x) ∧
      ∀ k, ¬k < M → ψ k = 0 := by
  obtain ⟨ψ, h1, h2, h4, h5⟩ := exists_waves sys hN Ω hΩ hne M
  refine ⟨fun k ↦ if k < M then ψ k else 0, fun k ↦ ?_, fun k l hk hl ↦ ?_, fun k s hs x ↦ ?_, fun k i j hij hk s x ↦ ?_, fun k hk ↦ if_neg hk⟩
  · by_cases hk : k < M
    · simpa only [if_pos hk] using h1 k
    · simpa only [if_neg hk] using fe_isTest_zero Ω
  · simpa only [if_pos hk, if_pos hl] using h2 k l hk hl
  · by_cases hk : k < M
    · simpa only [if_pos hk] using h4 k s hs x
    · simp only [if_neg hk]; rfl
  · by_cases hM : k < M
    · simpa only [if_pos hM] using h5 k i j hij hk s x
    · simp only [if_neg hM]; exact (mul_zero _).symm

/-- The kinetic energy of the state, in both cases. -/
private theorem flat_kinetic (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (M : ℕ)
    (ψ : ℕ → Wave N sys.d) (h1 : ∀ k, IsTest Ω (ψ k)) (i : Fin N) : ∃ K, IsKineticEnergy κ sys Ω ⟨flat M, ψ⟩ i K := by
  cases κ with
  | nonrelativistic =>
    exact ⟨_, fun k α ↦ partialD i α (ψ k), fun k ↦ fe_isGradient Ω i (ψ k) (h1 k), flat_hasSum M _⟩
  | relativistic =>
    have hμ : ∀ k, ∃ μ, IsSpectralMeasure sys Ω i (ψ k) μ := fun k ↦ by
      refine prove_spectralTheorem sys Ω hΩ hbd i (ψ k) (fe_isL2 (h1 k)) fun s ↦ Eventually.of_forall fun x hx ↦ ?_
      by_contra hne
      exact hx ((h1 k s).2.2 (subset_tsupport _ hne))
    choose μ hμ using hμ
    exact ⟨_, μ, hμ, fun k ↦ sqrt_integrable_of_isTest sys Ω i (ψ k) (h1 k) (μ k) (hμ k), (flat_hasSum M _).summable, flat_hasSum M _⟩

/-- For at least one particle there are states with finite energies and an entropy as large as one likes. -/
theorem energies_nonempty (κ : Kinetic) (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) (S : ℝ) : (energies κ sys Ω S).Nonempty := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (S / sys.kB))
  have hM0 : 0 < M := by
    have h := (Real.exp_pos (S / sys.kB)).trans_le hM
    exact_mod_cast h
  obtain ⟨ψ, h1, h2, h4, h5, h6⟩ := exists_waves_zero sys hN Ω hΩ hne M
  have hst := flat_state sys Ω hM0 ψ h1 h2 h4 h5 h6
  choose K hK using flat_kinetic κ sys Ω hΩ hbd M ψ h1
  choose K' hK' using flat_kinetic .nonrelativistic sys Ω hΩ hbd M ψ h1
  obtain ⟨U, hU⟩ := prove_nonrelativistic_coulomb_finite sys Ω _ hst K' hK'
  refine ⟨_, _, _, U, hst, ?_, ⟨⟨K, hK, rfl⟩, hU⟩, rfl⟩
  rw [flat_entropy sys hM0 ψ]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := Real.log_le_log (Real.exp_pos _) hM
  rw [Real.log_exp, div_le_iff₀ sys.kB_pos] at h
  linarith


end StiffnessLimit
