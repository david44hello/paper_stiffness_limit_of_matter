/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Shear

/-! # Equality in Theorem 2.7 when the state follows the strain -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### Gradients are unique -/

private lemma se_tendsto {f : ℕ → Config N → ℂ} {f0 : Config N → ℂ} (χ : Config N → ℝ) (hχ : MemLp χ 2 volume)
    (hf : ∀ n, MemLp (f n) 2 volume) (hf0 : MemLp f0 2 volume)
    (h : Tendsto (fun n ↦ eLpNorm (f n - f0) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, χ x • f n x) atTop (𝓝 (∫ x, χ x • f0 x)) := by
  refine tendsto_integral_of_L1' (fun x ↦ χ x • f0 x)
    (Eventually.of_forall fun n ↦ memLp_one_iff_integrable.1 (hχ.smul (hf n))) ?_
  have h1 : Tendsto (fun n ↦ eLpNorm χ 2 volume * eLpNorm (f n - f0) 2 volume) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h (Or.inr hχ.eLpNorm_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
  have h2 : ((fun x ↦ χ x • f n x) - fun x ↦ χ x • f0 x) = χ • (f n - f0) := by
    funext x
    exact (smul_sub (χ x) (f n x) (f0 x)).symm
  dsimp only
  rw [h2]
  exact eLpNorm_smul_le_mul_eLpNorm hχ.aestronglyMeasurable
    ((hf n).aestronglyMeasurable.sub hf0.aestronglyMeasurable)

/-- The gradient is the weak derivative. -/
private lemma se_weak {D : Set E3} {i : Fin N} {ψ : Wave N d} {g : Fin 3 → Wave N d} (h : IsGradient D i ψ g) (α : Fin 3)
    (s : Fin N → Fin d) (χ : Config N → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∫ x, χ x • g α s x = -∫ x, fderiv ℝ χ x (Pi.single i (EuclideanSpace.single α 1)) • ψ s x := by
  obtain ⟨hψ, hg, φ, hφ, h1, h2⟩ := h
  have hdχ : Continuous fun x ↦ fderiv ℝ χ x (Pi.single i (EuclideanSpace.single α 1)) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdχc : HasCompactSupport fun x ↦ fderiv ℝ χ x (Pi.single i (EuclideanSpace.single α 1)) :=
    hc.fderiv_apply ℝ _
  have hdφ : ∀ n, Continuous fun x ↦ fderiv ℝ (φ n s) x (Pi.single i (EuclideanSpace.single α 1)) := fun n ↦
    ((hφ n s).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ2 : ∀ n, MemLp (φ n s) 2 volume := fun n ↦ (hφ n s).1.continuous.memLp_of_hasCompactSupport (hφ n s).2.1
  have hdφ2 : ∀ n, MemLp (partialD i α (φ n) s) 2 volume := fun n ↦
    (hdφ n).memLp_of_hasCompactSupport ((hφ n s).2.1.fderiv_apply ℝ _)
  have t1 := se_tendsto (fun x ↦ fderiv ℝ χ x (Pi.single i (EuclideanSpace.single α 1)))
    (hdχ.memLp_of_hasCompactSupport hdχc) hφ2 (hψ s) (h1 s)
  have t2 := se_tendsto χ (hχ.continuous.memLp_of_hasCompactSupport hc) hdφ2 (hg α s) (h2 α s)
  refine tendsto_nhds_unique t2 (t1.neg.congr fun n ↦ ?_)
  exact (integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((hdχ.smul (hφ n s).1.continuous).integrable_of_hasCompactSupport hdχc.smul_right)
    ((hχ.continuous.smul (hdφ n)).integrable_of_hasCompactSupport hc.smul_right)
    ((hχ.continuous.smul (hφ n s).1.continuous).integrable_of_hasCompactSupport hc.smul_right)
    (fun x _ ↦ hχ.differentiable (by simp) x) (fun x _ ↦ (hφ n s).1.differentiable (by simp) x)).symm


/-- The gradient of a wave function is unique. -/
theorem isGradient_unique (D : Set E3) (i : Fin N) (ψ : Wave N d) (g g' : Fin 3 → Wave N d) (h : IsGradient D i ψ g)
    (h' : IsGradient D i ψ g') : ∀ α s, g α s =ᵐ[volume] g' α s := by
  intro α s
  refine ae_eq_of_integral_contDiff_smul_eq ((h.2.1 α s).locallyIntegrable one_le_two)
    ((h'.2.1 α s).locallyIntegrable one_le_two) fun χ hχ hc ↦ ?_
  rw [se_weak h α s χ hχ hc, se_weak h' α s χ hχ hc]

/-! ### The energies of a state are unique -/

private lemma se_normSq_congr {φ ψ : Wave N d} (h : ∀ s, φ s =ᵐ[volume] ψ s) : normSq φ = normSq ψ := by
  unfold normSq
  refine Finset.sum_congr rfl fun s _ ↦ integral_congr_ae ?_
  filter_upwards [h s] with x hx
  rw [hx]

private lemma se_kinetic_unique {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} {i : Fin N} {K K' : ℝ}
    (h : IsKineticEnergy .nonrelativistic sys D ϱ i K) (h' : IsKineticEnergy .nonrelativistic sys D ϱ i K') : K = K' := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨g', hg', hs'⟩ := h'
  have e : ∀ k α, normSq (g k α) = normSq (g' k α) := fun k α ↦
    se_normSq_congr (isGradient_unique D i (ϱ.wave k) (g k) (g' k) (hg k) (hg' k) α)
  simp only [e] at hs
  exact hs.unique hs'

private lemma se_coulomb_unique {sys : Matter N} {ϱ : MixedState N sys.d} {U U' : ℝ} (h : IsCoulombEnergy sys ϱ U)
    (h' : IsCoulombEnergy sys ϱ U') : U = U' := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨A', hA', rfl⟩ := h'
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(hA i j (Finset.mem_Ioi.1 hj)).2.unique (hA' i j (Finset.mem_Ioi.1 hj)).2]

private lemma se_energies_unique {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} {K U K' U' : ℝ}
    (h : HasEnergies .nonrelativistic sys D ϱ K U) (h' : HasEnergies .nonrelativistic sys D ϱ K' U') : K = K' ∧ U = U' := by
  obtain ⟨⟨k, hk, rfl⟩, hU⟩ := h
  obtain ⟨⟨k', hk', rfl⟩, hU'⟩ := h'
  exact ⟨Finset.sum_congr rfl fun i _ ↦ se_kinetic_unique (hk i) (hk' i), se_coulomb_unique hU hU'⟩

/-- The least energy of a class with one state is the energy of this state. -/
private lemma se_strainEnergy {sys : Matter N} {Ω : Set E3} {ϱ : MixedState N sys.d} {F : E3 →L[ℝ] E3} {K U : ℝ}
    (h : HasEnergies .nonrelativistic sys (F '' Ω) (strainState F ϱ) K U) :
    strainEnergy .nonrelativistic sys Ω (fun F ↦ {strainState F ϱ}) F = K + U := by
  have e : {e | ∃ ϱ' ∈ ({strainState F ϱ} : Set (MixedState N sys.d)), ∃ K U,
      HasEnergies .nonrelativistic sys (F '' Ω) ϱ' K U ∧ e = K + U} = {K + U} := by
    ext e
    constructor
    · rintro ⟨ϱ', hϱ', K', U', h', rfl⟩
      rw [mem_singleton_iff] at hϱ'
      subst hϱ'
      obtain ⟨rfl, rfl⟩ := se_energies_unique h h'
      exact mem_singleton _
    · intro he
      exact ⟨strainState F ϱ, mem_singleton _, K, U, h, he⟩
  unfold strainEnergy
  rw [e, csInf_singleton]

/-! ### Algebra of the tensors -/

private lemma se_strainForm_sum (F : E3 →L[ℝ] E3) (T : Fin N → Matrix (Fin 3) (Fin 3) ℝ) :
    strainForm F (∑ i, T i) = ∑ i, strainForm F (T i) := by
  unfold strainForm
  simp only [Matrix.sum_apply, Finset.mul_sum]
  symm
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun α _ ↦ ?_)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  exact Finset.sum_comm

private lemma se_quad_add (M M' : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (c : ℝ) (Y : E3 →L[ℝ] E3) :
    quad (fun a b e f ↦ c * (M a b e f + M' a b e f)) Y = c * (quad M Y + quad M' Y) := by
  unfold quad
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  ring

private lemma se_sum_add (f g : Fin 3 → Fin 3 → ℝ) (c : ℝ) :
    ∑ a, ∑ b, c * (f a b + g a b) = c * (∑ a, ∑ b, f a b + ∑ a, ∑ b, g a b) := by
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]

/-- The energy of the strained state is a quadratic form of the inverse strain plus the Coulomb energy. -/
private lemma se_energy_form (sys : Matter N) (Ω : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys Ω ϱ) (K U : ℝ)
    (hKU : HasEnergies .nonrelativistic sys Ω ϱ K U) :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (Uf : (E3 →L[ℝ] E3) → ℝ) (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ),
      T.IsSymm ∧ T.trace = K ∧ Uf 1 = U ∧ (∀ a : ℝ, 0 < a → Uf (a⁻¹ • 1) = a * U) ∧
      (∀ F : E3 →L[ℝ] E3, F.det ≠ 0 →
        strainEnergy .nonrelativistic sys Ω (fun F ↦ {strainState F ϱ}) F = strainForm F T + Uf F) ∧
      (∀ Y : E3 →L[ℝ] E3, Tendsto (fun ε : ℝ ↦ (Uf (1 + ε • Y) + Uf (1 + (-ε) • Y) - 2 * U) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quad M Y))) ∧
      ∑ a, ∑ b, M a b a b = 0 ∧ ∑ a, ∑ b, M a a b b = 2 * U ∧ ∑ a, ∑ b, M a b b a = 2 * U := by
  obtain ⟨⟨k, hk, hK⟩, hU⟩ := hKU
  choose T hTs hTt hTF using fun i ↦ kinetic_strain_nr sys Ω ϱ hϱ i (k i) (hk i)
  obtain ⟨Uf, M, hU1, hUF, hUt, hM⟩ := coulomb_strain sys Ω ϱ hϱ U hU
  refine ⟨∑ i, T i, Uf, M, ?_, ?_, hU1, ?_, ?_, hUt, hM⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hTs i
  · rw [Matrix.trace_sum, hK]
    exact Finset.sum_congr rfl fun i _ ↦ hTt i
  · intro a ha
    exact se_coulomb_unique (hUF _ (det_smul_one_ne_zero a⁻¹ (inv_pos.2 ha))) (coulomb_dilation sys ϱ U a ha hU)
  · intro F hF
    exact se_strainEnergy ⟨⟨fun i ↦ strainForm F (T i), fun i ↦ hTF i F hF, se_strainForm_sum F T⟩, hUF F hF⟩

/-! ### Second derivatives and the virial theorem -/

private lemma se_tendsto_one (Y : E3 →L[ℝ] E3) (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ (1 : E3 →L[ℝ] E3) + (c * ε) • Y) (𝓝[≠] 0) (𝓝 1) := by
  have h : Continuous fun ε : ℝ ↦ (1 : E3 →L[ℝ] E3) + (c * ε) • Y := by fun_prop
  have e : (1 : E3 →L[ℝ] E3) + (c * 0) • Y = 1 := by
    rw [mul_zero]
    exact (congrArg (fun Z : E3 →L[ℝ] E3 ↦ 1 + Z) (zero_smul ℝ Y)).trans (add_zero _)
  have h1 : Tendsto (fun ε : ℝ ↦ (1 : E3 →L[ℝ] E3) + (c * ε) • Y) (𝓝 0) (𝓝 (1 + (c * 0) • Y)) := h.tendsto 0
  rw [e] at h1
  exact h1.mono_left nhdsWithin_le_nhds

/-- The second derivatives of a function that is `strainForm F T + Uf F` near `1`. -/
private lemma se_second (E Uf : (E3 →L[ℝ] E3) → ℝ) (hE : StrainTwiceDiff E) (T : Matrix (Fin 3) (Fin 3) ℝ) (hT : T.IsSymm)
    (M : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (U : ℝ) (hU : Uf 1 = U)
    (hEF : ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → E F = strainForm F T + Uf F)
    (hM : ∀ Y : E3 →L[ℝ] E3, Tendsto (fun ε : ℝ ↦ (Uf (1 + ε • Y) + Uf (1 + (-ε) • Y) - 2 * U) / ε ^ 2) (𝓝[≠] 0) (𝓝 (quad M Y)))
    (Y : E3 →L[ℝ] E3) : iteratedDeriv 2 (fun ε : ℝ ↦ E (1 + ε • Y)) 0 = quad (kineticTensor T) Y + quad M Y := by
  obtain ⟨ME, hME⟩ := strain_second E hE
  rw [(hME Y).1]
  refine tendsto_nhds_unique (hME Y).2 (((strainForm_second T hT Y).add (hM Y)).congr' ?_)
  have h1 := (se_tendsto_one Y 1).eventually det_ne_zero_near_one
  have h2 := (se_tendsto_one Y (-1)).eventually det_ne_zero_near_one
  have h3 : E 1 = T.trace + U := by
    rw [hEF 1 det_ne_zero_near_one.self_of_nhds, strainForm_one, hU]
  filter_upwards [h1, h2] with ε e1 e2
  rw [one_mul] at e1
  rw [neg_one_mul] at e2
  rw [hEF _ e1, hEF _ e2, h3]
  ring

private lemma se_dilation_arg (V a : ℝ) (hV : 0 < V) (ha : 0 < a) : (V * a ^ (-3 : ℝ) / V) ^ (1 / 3 : ℝ) = a⁻¹ := by
  rw [mul_div_cancel_left₀ _ hV.ne', ← Real.rpow_mul ha.le, ← Real.rpow_neg_one]
  norm_num

/-- The virial theorem for the strained states. -/
private lemma se_virial (E Uf : (E3 →L[ℝ] E3) → ℝ) (hE : StrainTwiceDiff E) (T : Matrix (Fin 3) (Fin 3) ℝ) (V U : ℝ) (hV : 0 < V)
    (hU : ∀ a : ℝ, 0 < a → Uf (a⁻¹ • 1) = a * U)
    (hEF : ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → E F = strainForm F T + Uf F) :
    3 * pressure (dilationCurve E V) V * V = 2 * T.trace + U := by
  have hcurve : ∀ a : ℝ, 0 < a → dilationCurve E V (V * a ^ (-3 : ℝ)) = a ^ 2 * T.trace + a * U := by
    intro a ha
    unfold dilationCurve
    rw [se_dilation_arg V a hV ha, hEF _ (det_smul_one_ne_zero a⁻¹ (inv_pos.2 ha)), strainForm_dilation T a ha, hU a ha]
  have hd : DifferentiableAt ℝ (dilationCurve E V) V := by
    have h1 : DifferentiableAt ℝ (fun v : ℝ ↦ (v / V) ^ (1 / 3 : ℝ) • (1 : E3 →L[ℝ] E3)) V := by
      refine DifferentiableAt.smul_const ?_ _
      refine DifferentiableAt.rpow_const (differentiableAt_id.div_const V) (Or.inl ?_)
      exact div_ne_zero hV.ne' hV.ne'
    have h2 : DifferentiableAt ℝ E ((V / V) ^ (1 / 3 : ℝ) • (1 : E3 →L[ℝ] E3)) := by
      rw [div_self hV.ne', Real.one_rpow, one_smul]
      exact hE.1.self_of_nhds
    exact h2.comp V h1
  have hK : HasDerivAt (fun a : ℝ ↦ a ^ 2 * T.trace) (2 * T.trace) 1 := by
    have h := (hasDerivAt_pow 2 (1 : ℝ)).mul_const T.trace
    simpa using h
  refine virial_of_touch (dilationCurve E V) (fun a ↦ a ^ 2 * T.trace) V U (2 * T.trace) hV hd hK ?_ ?_
  · filter_upwards [Ioi_mem_nhds zero_lt_one] with a ha
    exact (hcurve a ha).le
  · have h := hcurve 1 one_pos
    rw [Real.one_rpow, mul_one, one_mul] at h
    exact h

private lemma se_volume_pos (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    0 < volume.real Ω :=
  ENNReal.toReal_pos (hΩ.measure_pos volume hne).ne' hbd.measure_lt_top.ne


/-- "Two cases of equality": in case (NR), if the only admitted state of the strained piece is the image of the state, as in an ideal gas whose particles do not
collide during the strain, then the limits for the shear modulus and for the modulus of longitudinal sound are reached. Without charges they are `μ = P` and `M = 3P`. -/
theorem prove_shear_equality (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (ϱ : MixedState N sys.d) (hϱ : IsState sys Ω ϱ) (K U : ℝ) (hKU : HasEnergies .nonrelativistic sys Ω ϱ K U)
    (h2 : StrainTwiceDiff (strainEnergy .nonrelativistic sys Ω fun F ↦ {strainState F ϱ})) :
    let V := volume.real Ω
    let E := strainEnergy .nonrelativistic sys Ω fun F ↦ {strainState F ϱ}
    let P := pressure (dilationCurve E V) V
    shearModulus E V = P - 7 / 15 * (U / V) ∧ longitudinalModulus E V = 3 * P - 11 / 15 * (U / V) := by
  intro V E P
  have hV : 0 < V := se_volume_pos Ω hΩ hbd hne
  obtain ⟨T, Uf, M, hTs, hTt, hU1, hUa, hEF, hM, m1, m2, m3⟩ := se_energy_form sys Ω ϱ hϱ K U hKU
  have hvir : 3 * P * V = 2 * K + U := by
    rw [← hTt]
    exact se_virial E Uf h2 T V U hV hUa hEF
  have hwave : ∀ m n : E3, waveModulus E V m n =
      quad (fun a b e f ↦ (1 / V) * (kineticTensor T a b e f + M a b e f)) (dyad m n) := by
    intro m n
    rw [se_quad_add]
    unfold waveModulus
    rw [se_second E Uf h2 T hTs M U hU1 hEF hM (dyad m n)]
  obtain ⟨k1, k2, k3⟩ := kineticTensor_sums T
  rw [hTt] at k1 k2 k3
  have hP : P = (2 * K + U) / (3 * V) := by
    rw [← hvir]
    field_simp
  have s1 := se_sum_add (fun a b ↦ kineticTensor T a b a b) (fun a b ↦ M a b a b) (1 / V)
  have s2 := se_sum_add (fun a b ↦ kineticTensor T a a b b) (fun a b ↦ M a a b b) (1 / V)
  have s3 := se_sum_add (fun a b ↦ kineticTensor T a b b a) (fun a b ↦ M a b b a) (1 / V)
  rw [k1, m1] at s1
  rw [k2, m2] at s2
  rw [k3, m3] at s3
  constructor
  · unfold shearModulus
    simp only [hwave]
    rw [pairAverage_quad]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at s1 s2 s3 ⊢
    rw [s1, s2, s3, hP]
    field_simp
    ring
  · unfold longitudinalModulus
    simp only [hwave]
    rw [dirAverage_quad]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at s1 s2 s3 ⊢
    rw [s1, s2, s3, hP]
    field_simp
    ring


end StiffnessLimit
