/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StateCurve
public import StiffnessLimit.Proofs.Stiff
public import StiffnessLimit.Proofs.CoulombSecond
public import StiffnessLimit.Proofs.StrainCalc
public import StiffnessLimit.Proofs.StrainRel

/-! # Theorem 2.7 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Dilations: the curve of energy against volume -/

/-- At the volume `V a⁻³` the dilated piece has the strain `a⁻¹ 1`. -/
private lemma curve_at_scale (E : (E3 →L[ℝ] E3) → ℝ) {V a : ℝ} (hV : 0 < V) (ha : 0 < a) :
    dilationCurve E V (V * a ^ (-3 : ℝ)) = E (a⁻¹ • 1) := by
  have hroot : (a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = a⁻¹ := by
    rw [← Real.rpow_mul ha.le, ← Real.rpow_neg_one]
    norm_num
  rw [dilationCurve, mul_div_assoc, mul_comm V, div_mul_cancel₀ _ hV.ne', hroot]

private lemma curve_at_start (E : (E3 →L[ℝ] E3) → ℝ) {V : ℝ} (hV : 0 < V) : dilationCurve E V V = E 1 := by
  simp [dilationCurve, div_self hV.ne']

/-- The factor `(v/V)^(1/3)` of the dilation and its derivative. -/
private lemma scale_hasDerivAt {V v : ℝ} (hV : 0 < V) (hv : 0 < v) (r : ℝ) :
    HasDerivAt (fun w : ℝ ↦ (w / V) ^ r) (1 / V * r * (v / V) ^ (r - 1)) v :=
  ((hasDerivAt_id v).div_const V).rpow_const (Or.inl (div_pos hv hV).ne')

private lemma curve_twiceDiff {E : (E3 →L[ℝ] E3) → ℝ} (hE : StrainTwiceDiff E) {V : ℝ} (hV : 0 < V) :
    TwiceDiffAt (dilationCurve E V) V := by
  obtain ⟨hE1, hE2⟩ := hE
  set γ : ℝ → (E3 →L[ℝ] E3) := fun v ↦ (v / V) ^ (1 / 3 : ℝ) • 1 with hγ
  set s : ℝ → ℝ := fun v ↦ 1 / V * (1 / 3) * (v / V) ^ ((1 / 3 : ℝ) - 1) with hs
  have hγV : γ V = 1 := by simp [hγ, div_self hV.ne']
  have hγ' : ∀ v, 0 < v → HasDerivAt γ (s v • 1) v := fun v hv ↦
    (scale_hasDerivAt hV hv (1 / 3)).smul_const (1 : E3 →L[ℝ] E3)
  have hnear : ∀ᶠ v in 𝓝 V, HasDerivAt (dilationCurve E V) (s v * fderiv ℝ E (γ v) 1) v := by
    have hcont : Tendsto γ (𝓝 V) (𝓝 1) := hγV ▸ (hγ' V hV).continuousAt
    filter_upwards [eventually_gt_nhds hV, hcont.eventually hE1] with v hv hEv
    have hchain := hEv.hasFDerivAt.comp_hasDerivAt v (hγ' v hv)
    rwa [map_smul, smul_eq_mul] at hchain
  refine ⟨hnear.mono fun v hv ↦ hv.differentiableAt, ?_⟩
  have hsdiff : DifferentiableAt ℝ s V := (scale_hasDerivAt hV hV _).differentiableAt.const_mul _
  have hfd : DifferentiableAt ℝ (fun v ↦ fderiv ℝ E (γ v) 1) V := by
    rw [← hγV] at hE2
    exact (hE2.comp V (hγ' V hV).differentiableAt).clm_apply (differentiableAt_const _)
  exact (hsdiff.mul hfd).congr_of_eventuallyEq (hnear.mono fun v hv ↦ hv.deriv)

/-! ### Linearity of the forms and of the averages -/

private lemma quad_add_tensor (A C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (Y : E3 →L[ℝ] E3) :
    quad (fun a b c e ↦ A a b c e + C a b c e) Y = quad A Y + quad C Y := by
  simp only [quad, add_mul, Finset.sum_add_distrib]

private lemma strainForm_total (F : E3 →L[ℝ] E3) (T : Fin N → Matrix (Fin 3) (Fin 3) ℝ) :
    strainForm F (∑ i, T i) = ∑ i, strainForm F (T i) := by
  induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
  | empty => simp [strainForm]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    simp only [strainForm, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dirAverage_scale (c : ℝ) (f : E3 → ℝ) : dirAverage (fun n ↦ c * f n) = c * dirAverage f := by
  simp only [dirAverage, mul_assoc c, intervalIntegral.integral_const_mul]
  ring

private lemma pairAverage_scale (c : ℝ) (f : E3 → E3 → ℝ) : pairAverage (fun m n ↦ c * f m n) = c * pairAverage f := by
  simp only [pairAverage, mul_assoc c, intervalIntegral.integral_const_mul]
  ring

/-! ### What a bound of the energy from above, sharp at `F = 1`, says about its derivatives -/

/-- Steps (4) and (5): the pressure, from a bound for the dilations that is sharp without strain. -/
private lemma pressure_of_bound {E : (E3 →L[ℝ] E3) → ℝ} (hE : StrainTwiceDiff E) {V K U pv : ℝ} (hV : 0 < V)
    {Kf : ℝ → ℝ} (hE1 : E 1 = K + U) (hK1 : Kf 1 = K) (hK : HasDerivAt Kf pv 1)
    (hle : ∀ᶠ a in 𝓝 (1 : ℝ), E (a⁻¹ • 1) ≤ Kf a + a * U) :
    3 * pressure (dilationCurve E V) V = pv / V + U / V := by
  have hvir : 3 * pressure (dilationCurve E V) V * V = pv + U := by
    refine virial_of_touch _ Kf V U pv hV (curve_twiceDiff hE hV).1.self_of_nhds hK ?_ ?_
    · filter_upwards [hle, eventually_gt_nhds one_pos] with a h ha
      rwa [curve_at_scale E hV ha]
    · rw [curve_at_start E hV, hE1, hK1]
  rw [← add_div, eq_div_iff hV.ne', hvir]

/-- Step (4): the bulk modulus. -/
private lemma bulk_of_bound {E : (E3 →L[ℝ] E3) → ℝ} (hE : StrainTwiceDiff E) {V K U : ℝ} (hV : 0 < V)
    {Kf : ℝ → ℝ} (hE1 : E 1 = K + U) (hK1 : Kf 1 = K) (hconc : ConcaveOn ℝ (Ioi 0) fun a ↦ Kf a / a)
    (hle : ∀ᶠ a in 𝓝 (1 : ℝ), E (a⁻¹ • 1) ≤ Kf a + a * U) :
    bulkModulus (dilationCurve E V) V ≤ 2 * pressure (dilationCurve E V) V - 2 / 9 * ((K + U) / V) := by
  have h := stiff_of_touch (dilationCurve E V) (fun a ↦ Kf a / a + U) V hV (curve_twiceDiff hE hV)
    (hconc.add_const U) ?_ ?_
  · rwa [curve_at_start E hV, hE1] at h
  · filter_upwards [hle, eventually_gt_nhds one_pos] with a h ha
    rw [curve_at_scale E hV ha, div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']
    linarith
  · simp only [curve_at_start E hV, hE1, hK1, div_one]

private lemma tendsto_strain (Y : E3 →L[ℝ] E3) : Tendsto (fun ε : ℝ ↦ 1 + ε • Y) (𝓝[≠] 0) (𝓝 1) := by
  have h : Continuous fun ε : ℝ ↦ 1 + ε • Y := by fun_prop
  have h0 : Tendsto (fun ε : ℝ ↦ 1 + ε • Y) (𝓝[≠] 0) (𝓝 (1 + (0 : ℝ) • Y)) := (h.tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [zero_smul ℝ Y, add_zero] at h0

private lemma tendsto_strain_neg (Y : E3 →L[ℝ] E3) : Tendsto (fun ε : ℝ ↦ 1 + (-ε) • Y) (𝓝[≠] 0) (𝓝 1) :=
  (tendsto_strain (-Y)).congr fun ε ↦ by rw [smul_neg ε Y, neg_smul ε Y]

/-- Steps (2) and (3): the moduli of waves, from a bound for all strains that is sharp without strain. -/
private lemma waves_of_bound {E Uf : (E3 →L[ℝ] E3) → ℝ} (hE : StrainTwiceDiff E) {V K U : ℝ} (hV : 0 < V) (hE1 : E 1 = K + U)
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : T.IsSymm) {C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hle : ∀ᶠ F in 𝓝 (1 : E3 →L[ℝ] E3), E F ≤ K + strainForm F T - T.trace + Uf F)
    (hC : ∀ Y : E3 →L[ℝ] E3, Tendsto (fun ε : ℝ ↦ (Uf (1 + ε • Y) + Uf (1 + (-ε) • Y) - 2 * U) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quad C Y)))
    (hC1 : ∑ a, ∑ b, C a b a b = 0) (hC2 : ∑ a, ∑ b, C a a b b = 2 * U) (hC3 : ∑ a, ∑ b, C a b b a = 2 * U) :
    longitudinalModulus E V ≤ 2 * (T.trace / V) + 4 / 15 * (U / V) ∧
      shearModulus E V ≤ 2 / 3 * (T.trace / V) - 2 / 15 * (U / V) := by
  obtain ⟨M, hM⟩ := strain_second E hE
  set A := kineticTensor T with hA
  have hquad : ∀ Y, quad M Y ≤ quad (fun a b c e ↦ A a b c e + C a b c e) Y := by
    intro Y
    rw [quad_add_tensor]
    refine le_of_tendsto_of_tendsto (hM Y).2 ((strainForm_second T hT Y).add (hC Y)) ?_
    filter_upwards [(tendsto_strain Y).eventually hle, (tendsto_strain_neg Y).eventually hle] with ε hp hn
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
  have hwave : ∀ m n, waveModulus E V m n = 1 / V * quad M (dyad m n) := fun m n ↦ by rw [waveModulus, (hM _).1]
  have hV' : 0 ≤ 1 / V := by positivity
  obtain ⟨hA1, hA2, hA3⟩ := kineticTensor_sums T
  constructor
  · calc longitudinalModulus E V = 1 / V * dirAverage (fun n ↦ quad M (dyad n n)) := by
          simp only [longitudinalModulus, hwave, dirAverage_scale]
      _ ≤ 1 / V * dirAverage (fun n ↦ quad (fun a b c e ↦ A a b c e + C a b c e) (dyad n n)) :=
          mul_le_mul_of_nonneg_left (dirAverage_mono _ _ hquad) hV'
      _ = 1 / V * (1 / 15 * (6 * T.trace + 2 * U + (10 * T.trace + 0) + (14 * T.trace + 2 * U))) := by
          rw [dirAverage_quad, ← hA1, ← hA2, ← hA3, ← hC1]
          nth_rewrite 1 [← hC2]
          rw [← hC3]
          simp only [Finset.sum_add_distrib, hA]
      _ = 2 * (T.trace / V) + 4 / 15 * (U / V) := by ring
  · calc shearModulus E V = 1 / V * pairAverage (fun m n ↦ quad M (dyad m n)) := by
          simp only [shearModulus, hwave, pairAverage_scale]
      _ ≤ 1 / V * pairAverage (fun m n ↦ quad (fun a b c e ↦ A a b c e + C a b c e) (dyad m n)) :=
          mul_le_mul_of_nonneg_left (pairAverage_mono _ _ hquad) hV'
      _ = 1 / V * (1 / 30 * (4 * (10 * T.trace + 0) - (6 * T.trace + 2 * U) - (14 * T.trace + 2 * U))) := by
          rw [pairAverage_quad, ← hA1, ← hA2, ← hA3, ← hC1]
          nth_rewrite 1 [← hC2]
          rw [← hC3]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_add, hA]
      _ = 2 / 3 * (T.trace / V) - 2 / 15 * (U / V) := by ring

/-! ### The strained states -/

/-- Step (1) for one particle in both cases. -/
private lemma kinetic_strain (κ : Kinetic) (sys : Matter N) (hspec : κ = .relativistic → SpectralTheorem sys) {Ω : Set E3}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {ϱ : MixedState N sys.d} (hϱ : IsState sys Ω ϱ) {i : Fin N} {K : ℝ}
    (h : IsKineticEnergy κ sys Ω ϱ i K) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, T.IsSymm ∧ ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 →
      ∃ K', IsKineticEnergy κ sys (F '' Ω) (strainState F ϱ) i K' ∧ K' ≤ K + strainForm F T - T.trace := by
  match κ, hspec, h with
  | .relativistic, hspec, h => exact kinetic_strain_rel sys (hspec rfl) Ω hΩ hbd ϱ hϱ i K h
  | .nonrelativistic, _, h =>
    obtain ⟨T, hsymm, htr, hF⟩ := kinetic_strain_nr sys Ω ϱ hϱ i K h
    exact ⟨T, hsymm, fun F hdet ↦ ⟨_, hF F hdet, by rw [htr]; linarith⟩⟩

/-- Step (1) for all particles, with the sum of the matrices. -/
private lemma energies_strain (κ : Kinetic) (sys : Matter N) (hspec : κ = .relativistic → SpectralTheorem sys) {Ω : Set E3}
    (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) {ϱ : MixedState N sys.d} (hϱ : IsState sys Ω ϱ) {K U : ℝ}
    (h : HasEnergies κ sys Ω ϱ K U) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, T.IsSymm ∧ ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → ∀ U', IsCoulombEnergy sys (strainState F ϱ) U' →
      ∃ K', HasEnergies κ sys (F '' Ω) (strainState F ϱ) K' U' ∧ K' ≤ K + strainForm F T - T.trace := by
  obtain ⟨⟨k, hk, rfl⟩, -⟩ := h
  choose T hsymm hT using fun i ↦ kinetic_strain κ sys hspec hΩ hbd hϱ (hk i)
  refine ⟨∑ i, T i, ?_, fun F hdet U' hU' ↦ ?_⟩
  · simp only [Matrix.IsSymm, Matrix.transpose_sum, (hsymm _).eq]
  · choose k' hk' hle using fun i ↦ hT i F hdet
    refine ⟨∑ i, k' i, ⟨⟨k', hk', rfl⟩, hU'⟩, ?_⟩
    calc ∑ i, k' i ≤ ∑ i, (k i + strainForm F (T i) - (T i).trace) := Finset.sum_le_sum fun i _ ↦ hle i
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, strainForm_total, Matrix.trace_sum]

/-- The energy of the image of `ϱ` is at least `E(F)`, for all strains near `1`. -/
private lemma strainEnergy_le (κ : Kinetic) (sys : Matter N) (Ω : Set E3)
    (hb : ∀ᶠ F : E3 →L[ℝ] E3 in 𝓝 1, BddBelow (energies κ sys (F '' Ω) 0))
    (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) (h𝒞 : IsStrainClass sys Ω S 𝒞) {ϱ : MixedState N sys.d} (hϱ : ϱ ∈ 𝒞 1) :
    ∀ᶠ F : E3 →L[ℝ] E3 in 𝓝 1, ∀ K' U', HasEnergies κ sys (F '' Ω) (strainState F ϱ) K' U' →
      strainEnergy κ sys Ω 𝒞 F ≤ K' + U' := by
  filter_upwards [hb, h𝒞.isState, h𝒞.strain_mem] with F hbF hstate hmem K' U' h
  refine csInf_le (hbF.mono ?_) ⟨_, hmem ϱ hϱ, K', U', h, rfl⟩
  rintro _ ⟨σ, hσ, K₁, U₁, h₁, rfl⟩
  exact ⟨σ, K₁, U₁, hstate σ hσ, by simp, h₁, rfl⟩

private lemma tendsto_dilation : Tendsto (fun a : ℝ ↦ a⁻¹ • (1 : E3 →L[ℝ] E3)) (𝓝 1) (𝓝 1) := by
  have h : ContinuousAt (fun a : ℝ ↦ a⁻¹ • (1 : E3 →L[ℝ] E3)) 1 := (continuousAt_inv₀ one_ne_zero).smul continuousAt_const
  simpa [ContinuousAt] using h

/-- In the statements of the theorems the strain `F` under `hb` is read as a function near `1` in the topology of pointwise
convergence. This contains the continuous linear maps near `1`, and only they are used. -/
private lemma eventually_linear {p : (E3 → E3) → Prop} (h : ∀ᶠ F in 𝓝 ((1 : E3 →L[ℝ] E3) : E3 → E3), p F) :
    ∀ᶠ F : E3 →L[ℝ] E3 in 𝓝 1, p F :=
  have hcont : Continuous fun F : E3 →L[ℝ] E3 ↦ (F : E3 → E3) := continuous_pi fun x ↦ (ContinuousLinearMap.apply ℝ E3 x).continuous
  hcont.continuousAt.eventually h

/-- The whole proof, before the numbers are inserted: `t` is `tr T / V`. -/
private lemma shear_bounds (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hspec : κ = .relativistic → SpectralTheorem sys)
    (hb : ∀ᶠ F : E3 →L[ℝ] E3 in 𝓝 1, BddBelow (energies κ sys (F '' Ω) 0))
    (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) (h𝒞 : IsStrainClass sys Ω S 𝒞)
    {E : (E3 →L[ℝ] E3) → ℝ} (hdef : E = strainEnergy κ sys Ω 𝒞) (h2 : StrainTwiceDiff E)
    {ϱ : MixedState N sys.d} (hϱ : ϱ ∈ 𝒞 1) {K U : ℝ} (hKU : HasEnergies κ sys Ω ϱ K U) (hmin : E 1 = K + U)
    {V P : ℝ} (hVdef : V = volume.real Ω) (hP : P = pressure (dilationCurve E V) V) :
    ∃ t p : ℝ, 3 * P = 2 * t + U / V ∧ longitudinalModulus E V ≤ 2 * t + 4 / 15 * (U / V) ∧
      shearModulus E V ≤ 2 / 3 * t - 2 / 15 * (U / V) ∧ 3 * P = p + U / V ∧ p ≤ 2 * (K / V) ∧
      bulkModulus (dilationCurve E V) V ≤ 2 * P - 2 / 9 * (K / V + U / V) ∧ (κ = .nonrelativistic → p = 2 * (K / V)) := by
  have hV : 0 < V := by
    rw [hVdef]
    exact ENNReal.toReal_pos (hΩ.measure_pos volume hne).ne' hbd.measure_lt_top.ne
  have hstate : IsState sys Ω ϱ := by
    have h := h𝒞.isState.self_of_nhds ϱ hϱ
    have himage : (1 : E3 →L[ℝ] E3) '' Ω = Ω := image_id Ω
    rwa [himage] at h
  have hbound := strainEnergy_le κ sys Ω hb S 𝒞 h𝒞 hϱ
  rw [← hdef] at hbound
  obtain ⟨T, hsymm, hT⟩ := energies_strain κ sys hspec hΩ hbd hstate hKU
  obtain ⟨Uf, C, -, hUf, hC, hC1, hC2, hC3⟩ := coulomb_strain sys Ω ϱ hstate U hKU.2
  have hstrain : ∀ᶠ F : E3 →L[ℝ] E3 in 𝓝 1, ∀ U', IsCoulombEnergy sys (strainState F ϱ) U' →
      E F ≤ K + strainForm F T - T.trace + U' := by
    filter_upwards [hbound, det_ne_zero_near_one] with F hF hdet U' hU'
    obtain ⟨K', hK', hle⟩ := hT F hdet U' hU'
    linarith [hF K' U' hK']
  obtain ⟨hlong, hshear⟩ := waves_of_bound h2 hV hmin hsymm
    (by filter_upwards [hstrain, det_ne_zero_near_one] with F hF hdet using hF _ (hUf F hdet)) hC hC1 hC2 hC3
  have hpos : ∀ᶠ a in 𝓝 (1 : ℝ), 0 < a := eventually_gt_nhds one_pos
  have hPt : 3 * P = 2 * T.trace / V + U / V := by
    rw [hP]
    refine pressure_of_bound (Kf := fun a ↦ K + (a ^ 2 - 1) * T.trace) h2 hV hmin (by ring) ?_ ?_
    · have h := (((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).mul_const T.trace).const_add K
      exact h.congr_deriv (by norm_num)
    · filter_upwards [tendsto_dilation.eventually hstrain, hpos] with a h ha
      have h' := h (a * U) (coulomb_dilation sys ϱ U a ha hKU.2)
      rw [strainForm_dilation T a ha] at h'
      linarith
  obtain ⟨Kf, hK1, hKf, hconc, -, ⟨pv, hpv, hpv2⟩, hnr⟩ := state_curve κ sys Ω ϱ hstate K U hKU
  have hcurve : ∀ᶠ a in 𝓝 (1 : ℝ), E (a⁻¹ • 1) ≤ Kf a + a * U := by
    filter_upwards [tendsto_dilation.eventually hbound, hpos] with a h ha
    refine h (Kf a) (a * U) ?_
    rw [image_smul_one]
    exact (hKf a ha).2
  refine ⟨T.trace / V, pv / V, by rw [hPt]; ring, hlong, hshear, ?_, ?_, ?_, fun hκ ↦ ?_⟩
  · rw [hP]
    exact pressure_of_bound h2 hV hmin hK1 hpv hcurve
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hpv2 hV.le
  · rw [hP, ← add_div]
    exact bulk_of_bound h2 hV hmin hK1 hconc hcurve
  · have hsq : HasDerivAt Kf (2 * K) 1 := by
      have h := (hasDerivAt_pow 2 (1 : ℝ)).mul_const K
      norm_num at h
      exact h.congr_of_eventuallyEq (hpos.mono fun a ha ↦ (hnr hκ).2 a ha)
    rw [hpv.unique hsq, mul_div_assoc]

theorem prove_thm_shear (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hspec : κ = .relativistic → SpectralTheorem sys)
    (hb : ∀ᶠ F in 𝓝 (1 : E3 →L[ℝ] E3), BddBelow (energies κ sys (F '' Ω) 0))
    (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) (h𝒞 : IsStrainClass sys Ω S 𝒞)
    (h2 : StrainTwiceDiff (strainEnergy κ sys Ω 𝒞)) (ϱ : MixedState N sys.d) (hϱ : ϱ ∈ 𝒞 1) (K U : ℝ)
    (hKU : HasEnergies κ sys Ω ϱ K U) (hmin : strainEnergy κ sys Ω 𝒞 1 = K + U) :
    let V := volume.real Ω
    let E := strainEnergy κ sys Ω 𝒞
    let P := pressure (dilationCurve E V) V
    let B := bulkModulus (dilationCurve E V) V
    B ≤ 5 / 3 * P - 1 / 9 * (U / V) ∧ shearModulus E V ≤ P - 7 / 15 * (U / V) ∧
      longitudinalModulus E V ≤ 3 * P - 11 / 15 * (U / V) ∧ B ≤ 2 * P - 2 / 9 * ((K + U) / V) := by
  intro V E P B
  obtain ⟨t, p, hPt, hM, hμ, hPp, hp, hB, -⟩ := shear_bounds κ sys Ω hΩ hbd hne hspec (eventually_linear hb) S 𝒞 h𝒞 (E := E) rfl h2 hϱ hKU hmin
    (V := V) (P := P) rfl rfl
  have hB' : B ≤ 2 * P - 2 / 9 * (K / V + U / V) := hB
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  rwa [add_div]

theorem prove_thm_shear_nonrelativistic (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hb : ∀ᶠ F in 𝓝 (1 : E3 →L[ℝ] E3), BddBelow (energies .nonrelativistic sys (F '' Ω) 0))
    (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState N sys.d)) (h𝒞 : IsStrainClass sys Ω S 𝒞)
    (h2 : StrainTwiceDiff (strainEnergy .nonrelativistic sys Ω 𝒞)) (ϱ : MixedState N sys.d) (hϱ : ϱ ∈ 𝒞 1) (K U : ℝ)
    (hKU : HasEnergies .nonrelativistic sys Ω ϱ K U) (hmin : strainEnergy .nonrelativistic sys Ω 𝒞 1 = K + U) :
    let V := volume.real Ω
    let E := strainEnergy .nonrelativistic sys Ω 𝒞
    let P := pressure (dilationCurve E V) V
    let u := E 1 / V
    U / V = 2 * u - 3 * P ∧ bulkModulus (dilationCurve E V) V ≤ 2 * P - 2 / 9 * u ∧
      shearModulus E V ≤ 12 / 5 * P - 14 / 15 * u ∧ longitudinalModulus E V ≤ 26 / 5 * P - 22 / 15 * u := by
  intro V E P u
  obtain ⟨t, p, hPt, hM, hμ, hPp, -, hB, hp⟩ := shear_bounds .nonrelativistic sys Ω hΩ hbd hne (fun h ↦ nomatch h) (eventually_linear hb) S 𝒞 h𝒞
    (E := E) rfl h2 hϱ hKU hmin (V := V) (P := P) rfl rfl
  have hp' := hp rfl
  have hu : u = K / V + U / V := by rw [← add_div, ← hmin]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩


end StiffnessLimit
