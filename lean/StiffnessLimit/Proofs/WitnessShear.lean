/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.ShearEqual
public import StiffnessLimit.Proofs.Witness

/-! # An example that satisfies the hypotheses of Theorem 2.7 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-! ### One free particle in a smooth state -/

/-- One free particle, all constants one. -/
private def wsSys : Matter 1 where
  hbar := 1
  kB := 1
  c := 1
  G := 0
  d := 1
  kind := fun _ ↦ 0
  mass := fun _ ↦ 1
  charge := fun _ ↦ 0
  spinStates := fun _ ↦ 1
  fermion := fun _ ↦ false
  hbar_pos := one_pos
  kB_pos := one_pos
  c_pos := one_pos
  G_nonneg := le_rfl
  mass_pos := fun _ ↦ one_pos
  spinStates_pos := fun _ ↦ one_pos
  spinStates_le := fun _ ↦ le_rfl

/-- The unit ball. -/
private def wsΩ : Set E3 := Metric.ball 0 1

/-- A smooth bump around the origin. -/
private def wsBump : ContDiffBump (0 : Config 1) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma ws_sq_pos : 0 < ∫ x : Config 1, wsBump x ^ 2 := by
  refine (wsBump.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) ?_
    (fun x ↦ sq_nonneg _) ?_
  · exact wsBump.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  · have h : wsBump (0 : Config 1) = 1 := wsBump.one_of_mem_closedBall (Metric.mem_closedBall_self wsBump.rIn_pos.le)
    simp only [h]
    norm_num

/-- The constant that gives the norm one. -/
private def wsC : ℝ := (√(∫ x : Config 1, wsBump x ^ 2))⁻¹

private lemma wsC_pos : 0 < wsC := inv_pos.2 (Real.sqrt_pos.2 ws_sq_pos)

private lemma wsC_sq : wsC ^ 2 * ∫ x : Config 1, wsBump x ^ 2 = 1 := by
  unfold wsC
  rw [inv_pow, Real.sq_sqrt ws_sq_pos.le]
  exact inv_mul_cancel₀ ws_sq_pos.ne'

/-- The normalised bump function. -/
private def wsFun (x : Config 1) : ℂ := ((wsC * wsBump x : ℝ) : ℂ)

private lemma wsFun_contDiff : ContDiff ℝ ∞ wsFun :=
  Complex.ofRealCLM.contDiff.comp (contDiff_const.mul wsBump.contDiff)

private lemma wsFun_support : Function.support wsFun ⊆ Metric.closedBall 0 (1 / 2) := by
  intro x hx
  by_contra hc
  rw [Metric.mem_closedBall, not_le] at hc
  refine hx ?_
  have h : wsBump x = 0 := wsBump.zero_of_le_dist hc.le
  simp [wsFun, h]

private lemma wsFun_tsupport : tsupport wsFun ⊆ Metric.closedBall 0 (1 / 2) :=
  closure_minimal wsFun_support Metric.isClosed_closedBall

private lemma wsFun_compact : HasCompactSupport wsFun :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) wsFun_support

private lemma ws_ball_box : Metric.closedBall (0 : Config 1) (1 / 2) ⊆ box 1 wsΩ := by
  intro x hx i
  rw [mem_closedBall_zero_iff] at hx
  refine mem_ball_zero_iff.2 (((norm_le_pi_norm x i).trans hx).trans_lt ?_)
  norm_num

/-- The wave function: the bump for the one spin label. -/
private def wsWave : Wave 1 1 := fun _ ↦ wsFun

private lemma wsWave_test : IsTest wsΩ wsWave := fun _ ↦
  ⟨wsFun_contDiff, wsFun_compact, wsFun_tsupport.trans ws_ball_box⟩

private lemma ws_test_isL2 {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) : IsL2 φ := fun s ↦
  (hφ s).1.continuous.memLp_of_hasCompactSupport (hφ s).2.1

private lemma ws_partialD_continuous {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (α : Fin 3) (s : Fin N → Fin d) :
    Continuous (partialD i α φ s) :=
  ((hφ s).1.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma ws_partialD_compact {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) (α : Fin 3) (s : Fin N → Fin d) :
    HasCompactSupport (partialD i α φ s) :=
  (hφ s).2.1.fderiv_apply ℝ _

/-- A test function is in the form domain. -/
private lemma ws_test_gradient {D : Set E3} {φ : Wave N d} (hφ : IsTest D φ) (i : Fin N) :
    IsGradient D i φ (fun α ↦ partialD i α φ) := by
  refine ⟨ws_test_isL2 hφ, fun α s ↦ (ws_partialD_continuous hφ i α s).memLp_of_hasCompactSupport (ws_partialD_compact hφ i α s),
    fun _ ↦ φ, fun _ ↦ hφ, fun s ↦ ?_, fun α s ↦ ?_⟩
  · simp
  · simp

private lemma ws_ip : ip wsWave wsWave = 1 := by
  have h : ∀ x : Config 1, conj (wsFun x) * wsFun x = ((wsC ^ 2 * wsBump x ^ 2 : ℝ) : ℂ) := by
    intro x
    unfold wsFun
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    ring
  unfold ip wsWave
  simp only [h]
  rw [Fintype.sum_unique, integral_complex_ofReal, integral_const_mul, wsC_sq, Complex.ofReal_one]

/-- The bump, followed by zero functions. -/
private def wsList (k : ℕ) : Wave 1 1 := if k = 0 then wsWave else 0

private lemma wsList_test (k : ℕ) : IsTest wsΩ (wsList k) := by
  unfold wsList
  split_ifs
  · exact wsWave_test
  · exact fun s ↦ ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩

/-- The pure state of the bump. -/
private def wsState : MixedState 1 wsSys.d where
  weight := fun k ↦ if k = 0 then 1 else 0
  wave := wsList

private lemma wsState_isState : IsState wsSys wsΩ wsState where
  weight_nonneg := fun k ↦ by
    unfold wsState
    dsimp only
    split_ifs <;> norm_num
  weight_sum := hasSum_ite_eq 0 1
  isL2 := fun k ↦ ws_test_isL2 (wsList_test k)
  orthonormal := fun k l hk hl ↦ by
    have h : ∀ n, wsState.weight n ≠ 0 → n = 0 := fun n hn ↦ by
      by_contra hc
      exact hn (ite_eq_right hc)
    rw [ite_eq_left ((h k hk).trans (h l hl).symm), h k hk, h l hl]
    exact ws_ip
  support := fun k s ↦ ae_of_all _ fun x hx ↦ by
    by_contra hc
    exact hx ((wsList_test k s).2.2 (subset_tsupport _ hc))
  spin := fun _ s ⟨i, hi⟩ ↦ absurd (s i).isLt (not_lt.2 hi)
  exchange := fun _ i j hij ↦ absurd (Subsingleton.elim i j) hij
  zero := fun k hk ↦ by
    have h : k ≠ 0 := by rintro rfl; simp [wsState] at hk
    exact if_neg h

/-! ### The kinetic energy is positive -/

private lemma ws_clm_zero (L : Config 1 →L[ℝ] ℂ) (h : ∀ α : Fin 3, L (Pi.single 0 (EuclideanSpace.single α 1)) = 0) : L = 0 := by
  ext v
  have hv : v = ∑ α : Fin 3, v 0 α • (Pi.single 0 (EuclideanSpace.single α (1 : ℝ)) : Config 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    ext β
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp [h]

private lemma ws_partial_ne : ∃ (α : Fin 3) (x : Config 1), partialD 0 α wsWave 0 x ≠ 0 := by
  by_contra hc
  push Not at hc
  have h0 : ∀ x, fderiv ℝ wsFun x = 0 := fun x ↦ ws_clm_zero _ fun α ↦ hc α x
  have h1 : wsFun 0 ≠ 0 := by
    have h : wsBump (0 : Config 1) = 1 := wsBump.one_of_mem_closedBall (Metric.mem_closedBall_self wsBump.rIn_pos.le)
    simp [wsFun, h, wsC_pos.ne']
  let y : Config 1 := fun _ ↦ EuclideanSpace.single 0 1
  have h2 : wsFun y = 0 := by
    by_contra hy
    have h3 := mem_closedBall_zero_iff.1 (wsFun_support hy)
    have h4 := (norm_le_pi_norm y 0).trans h3
    have h5 : ‖y 0‖ = 1 := (PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ) 0 (1 : ℝ)).trans norm_one
    rw [h5] at h4
    norm_num at h4
  exact h1 ((is_const_of_fderiv_eq_zero (wsFun_contDiff.differentiable (by simp)) h0 0 y).trans h2)

/-- The mean kinetic energy. -/
private def wsK : ℝ := wsSys.hbar ^ 2 * (∑ α, normSq (partialD 0 α wsWave)) / (2 * wsSys.m 0)

private lemma ws_normSq_nonneg (φ : Wave N d) : 0 ≤ normSq φ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma wsK_pos : 0 < wsK := by
  obtain ⟨α, x, hx⟩ := ws_partial_ne
  have h1 : 0 < normSq (partialD 0 α wsWave) := by
    unfold normSq
    refine Finset.sum_pos' (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩
    refine ((ws_partialD_continuous wsWave_test 0 α 0).norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) ?_
      (fun _ ↦ sq_nonneg _) ?_
    · exact (ws_partialD_compact wsWave_test 0 α 0).comp_left (g := fun z : ℂ ↦ ‖z‖ ^ 2) (by simp)
    · exact pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have h2 : 0 < ∑ α, normSq (partialD 0 α wsWave) :=
    Finset.sum_pos' (fun _ _ ↦ ws_normSq_nonneg _) ⟨α, Finset.mem_univ _, h1⟩
  unfold wsK
  exact div_pos (mul_pos (pow_pos wsSys.hbar_pos 2) h2) (mul_pos two_pos (wsSys.mass_pos _))

private lemma ws_kinetic : IsKineticEnergy .nonrelativistic wsSys wsΩ wsState 0 wsK := by
  refine ⟨fun k α ↦ partialD 0 α (wsList k), fun k ↦ ws_test_gradient (wsList_test k) 0, ?_⟩
  have h : (fun k ↦ wsState.weight k * (wsSys.hbar ^ 2 * (∑ α, normSq (partialD 0 α (wsList k))) / (2 * wsSys.m 0))) =
      fun k ↦ if k = 0 then wsK else 0 := by
    funext k
    by_cases hk : k = 0
    · subst hk
      change (1 : ℝ) * wsK = _
      simp
    · change (if k = 0 then (1 : ℝ) else 0) * _ = _
      simp [hk]
  exact h ▸ hasSum_ite_eq 0 wsK

/-! ### The energy of one particle that follows the strain -/

/-- One particle has no pairs, so its Coulomb energy is zero. -/
private lemma ws_coulomb_iff (sys : Matter 1) (ϱ : MixedState 1 sys.d) (U : ℝ) : IsCoulombEnergy sys ϱ U ↔ U = 0 := by
  have h : ∀ A : Fin 1 → Fin 1 → ℝ, ∑ i, ∑ j ∈ Finset.Ioi i, sys.coupling i j * A i j = 0 := fun A ↦
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ absurd (Finset.mem_Ioi.1 hj) (by simp [Subsingleton.elim i j])
  constructor
  · rintro ⟨A, -, hU⟩
    exact hU.trans (h A)
  · intro hU
    exact ⟨fun _ _ ↦ 0, fun i j hij ↦ absurd hij (by simp [Subsingleton.elim i j]), hU.trans (h _).symm⟩

private lemma ws_energies_iff (sys : Matter 1) (D : Set E3) (ϱ : MixedState 1 sys.d) (K U : ℝ) :
    HasEnergies .nonrelativistic sys D ϱ K U ↔ IsKineticEnergy .nonrelativistic sys D ϱ 0 K ∧ U = 0 := by
  unfold HasEnergies
  rw [ws_coulomb_iff]
  refine and_congr_left fun _ ↦ ⟨?_, fun h ↦ ⟨fun _ ↦ K, fun i ↦ ?_, by simp⟩⟩
  · rintro ⟨k, hk, rfl⟩
    simpa using hk 0
  · rw [Subsingleton.elim i 0]
    exact h

private lemma ws_normSq_congr {φ ψ : Wave N d} (h : ∀ s, φ s =ᵐ[volume] ψ s) : normSq φ = normSq ψ := by
  unfold normSq
  refine Finset.sum_congr rfl fun s _ ↦ integral_congr_ae ?_
  filter_upwards [h s] with x hx
  rw [hx]

private lemma ws_kinetic_unique {sys : Matter N} {D : Set E3} {ϱ : MixedState N sys.d} {i : Fin N} {K K' : ℝ}
    (h : IsKineticEnergy .nonrelativistic sys D ϱ i K) (h' : IsKineticEnergy .nonrelativistic sys D ϱ i K') : K = K' := by
  obtain ⟨g, hg, hs⟩ := h
  obtain ⟨g', hg', hs'⟩ := h'
  have e : ∀ k α, normSq (g k α) = normSq (g' k α) := fun k α ↦
    ws_normSq_congr (isGradient_unique D i (ϱ.wave k) (g k) (g' k) (hg k) (hg' k) α)
  simp only [e] at hs
  exact hs.unique hs'

/-- The least energy of a class with one state is the energy of this state. -/
private lemma ws_strainEnergy {sys : Matter 1} {Ω : Set E3} {ϱ : MixedState 1 sys.d} {F : E3 →L[ℝ] E3} {K : ℝ}
    (h : IsKineticEnergy .nonrelativistic sys (F '' Ω) (strainState F ϱ) 0 K) :
    strainEnergy .nonrelativistic sys Ω (fun F ↦ {strainState F ϱ}) F = K := by
  have e : {e | ∃ ϱ' ∈ ({strainState F ϱ} : Set (MixedState 1 sys.d)), ∃ K U,
      HasEnergies .nonrelativistic sys (F '' Ω) ϱ' K U ∧ e = K + U} = {K} := by
    ext e
    constructor
    · rintro ⟨ϱ', hϱ', K', U', h', rfl⟩
      rw [mem_singleton_iff] at hϱ'
      subst hϱ'
      obtain ⟨h1, rfl⟩ := (ws_energies_iff _ _ _ _ _).1 h'
      rw [ws_kinetic_unique h1 h, add_zero]
      exact mem_singleton _
    · intro he
      exact ⟨strainState F ϱ, mem_singleton _, K, 0, (ws_energies_iff _ _ _ _ _).2 ⟨h, rfl⟩, by rw [add_zero]; exact he⟩
  unfold strainEnergy
  rw [e, csInf_singleton]

/-! ### The energy is a smooth function of the strain -/

private lemma ws_strainForm_contDiffAt (T : Matrix (Fin 3) (Fin 3) ℝ) (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    ContDiffAt ℝ 2 (fun F ↦ strainForm F T) F := by
  have h1 : ContDiffAt ℝ 2 (fun F : E3 →L[ℝ] E3 ↦ F.inverse) F := by
    have h := contDiffAt_map_inverse (𝕜 := ℝ) (n := 2) (F.toContinuousLinearEquivOfDetNeZero hF)
    rwa [F.coe_toContinuousLinearEquivOfDetNeZero hF] at h
  have h2 : ∀ α β : Fin 3, ContDiffAt ℝ 2 (fun F : E3 →L[ℝ] E3 ↦ F.inverse (EuclideanSpace.single α (1 : ℝ)) β) F := fun α β ↦
    (EuclideanSpace.proj (𝕜 := ℝ) β).contDiff.contDiffAt.comp F (h1.clm_apply contDiffAt_const)
  unfold strainForm
  exact ContDiffAt.sum fun α _ ↦ ContDiffAt.sum fun β _ ↦ ContDiffAt.sum fun γ _ ↦ ((h2 α β).mul (h2 α γ)).mul contDiffAt_const

private lemma ws_twice (E G : (E3 →L[ℝ] E3) → ℝ) (hEG : ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → E F = G F)
    (hG : ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → ContDiffAt ℝ 2 G F) : StrainTwiceDiff E := by
  have h : ∀ᶠ F in 𝓝 (1 : E3 →L[ℝ] E3), E =ᶠ[𝓝 F] G :=
    (det_ne_zero_near_one.mono hEG).eventually_nhds
  constructor
  · filter_upwards [h, det_ne_zero_near_one] with F h1 h2
    exact h1.differentiableAt_iff.2 ((hG F h2).differentiableAt (by norm_num))
  · refine h.self_of_nhds.fderiv.differentiableAt_iff.2 ?_
    exact ((hG 1 det_ne_zero_near_one.self_of_nhds).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma ws_strainState_one (ϱ : MixedState N d) : strainState 1 ϱ = ϱ := by
  have hd : (1 : E3 →L[ℝ] E3).det = 1 := LinearMap.det_id
  have hi : (1 : E3 →L[ℝ] E3).inverse = 1 := ContinuousLinearMap.inverse_id
  have hw : ∀ ψ : Wave N d, strainWave 1 ψ = ψ := fun ψ ↦ by
    funext s x
    simp [strainWave, hd, hi]
  unfold strainState
  simp only [hw]

/-- The hypotheses of Theorem 2.7 can hold together, here for one free particle whose state follows the strain. -/
theorem witness_shear : ∃ (sys : Matter 1) (Ω : Set E3) (S : ℝ) (𝒞 : (E3 →L[ℝ] E3) → Set (MixedState 1 sys.d)) (ϱ : MixedState 1 sys.d) (K U : ℝ),
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsStrainClass sys Ω S 𝒞 ∧ StrainTwiceDiff (strainEnergy .nonrelativistic sys Ω 𝒞) ∧ ϱ ∈ 𝒞 1 ∧
      HasEnergies .nonrelativistic sys Ω ϱ K U ∧ strainEnergy .nonrelativistic sys Ω 𝒞 1 = K + U ∧ 0 < K := by
  obtain ⟨T, -, hT, hTF⟩ := kinetic_strain_nr wsSys wsΩ wsState wsState_isState 0 wsK ws_kinetic
  have hE : ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 →
      strainEnergy .nonrelativistic wsSys wsΩ (fun F ↦ {strainState F wsState}) F = strainForm F T := fun F hF ↦
    ws_strainEnergy (hTF F hF)
  refine ⟨wsSys, wsΩ, 0, fun F ↦ {strainState F wsState}, wsState, wsK, 0, Metric.isOpen_ball, Metric.isBounded_ball,
    ⟨0, Metric.mem_ball_self one_pos⟩, ⟨?_, ?_, ?_⟩, ws_twice _ _ hE (ws_strainForm_contDiffAt T), ?_,
    (ws_energies_iff _ _ _ _ _).2 ⟨ws_kinetic, rfl⟩, ?_, wsK_pos⟩
  · filter_upwards [det_ne_zero_near_one] with F hF ϱ hϱ
    rw [mem_singleton_iff.1 hϱ]
    exact isState_strain wsSys wsΩ wsState F hF wsState_isState
  · refine Eventually.of_forall fun F ϱ _ ↦ ?_
    rw [ENNReal.ofReal_zero]
    exact zero_le
  · refine Eventually.of_forall fun F ϱ hϱ ↦ ?_
    rw [mem_singleton_iff.1 hϱ, ws_strainState_one]
    exact mem_singleton _
  · exact mem_singleton_iff.2 (ws_strainState_one wsState).symm
  · rw [hE 1 det_ne_zero_near_one.self_of_nhds, strainForm_one, hT, add_zero]


end StiffnessLimit
