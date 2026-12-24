/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StateCurve

/-! # Examples that satisfy the hypotheses -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private def witnessSys : Matter 2 where
  hbar := 1
  kB := 1
  c := 1
  G := 0
  d := 1
  kind := fun i ↦ i.val
  mass := fun _ ↦ 1
  charge := fun _ ↦ 1
  spinStates := fun _ ↦ 1
  fermion := fun _ ↦ false
  hbar_pos := zero_lt_one
  kB_pos := zero_lt_one
  c_pos := zero_lt_one
  G_nonneg := le_rfl
  mass_pos := fun _ ↦ zero_lt_one
  spinStates_pos := fun _ ↦ zero_lt_one
  spinStates_le := fun _ ↦ le_rfl

private theorem isTest_zero (D : Set E3) : IsTest D (0 : Wave N d) := by
  intro s
  refine ⟨contDiff_const, ?_, ?_⟩
  · change IsCompact (tsupport (0 : Config N → ℂ))
    rw [tsupport_zero]
    exact isCompact_empty
  · change tsupport (0 : Config N → ℂ) ⊆ box N D
    rw [tsupport_zero]
    exact empty_subset _

private theorem partialD_zero (i : Fin N) (α : Fin 3) :
    partialD i α (0 : Wave N d) = 0 := by
  funext s x
  change fderiv ℝ (fun _ : Config N ↦ (0 : ℂ)) x (Pi.single i (EuclideanSpace.single α (1 : ℝ))) = 0
  simp

private theorem isGradient_of_isTest (D : Set E3) (i : Fin N) (φ : Wave N d) (hφ : IsTest D φ) :
    IsGradient D i φ (fun α ↦ partialD i α φ) := by
  refine ⟨?_, ?_, fun _ ↦ φ, fun _ ↦ hφ, ?_, ?_⟩
  · intro s
    exact (hφ s).1.continuous.memLp_of_hasCompactSupport (hφ s).2.1
  · intro α s
    have hcont : Continuous (partialD i α φ s) := by
      have h1 : ContDiff ℝ 1 (φ s) := (hφ s).1.of_le (by simp)
      exact (h1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hsupp : HasCompactSupport (partialD i α φ s) := by
      have hsub : Function.support (partialD i α φ s) ⊆ tsupport (φ s) := by
        intro x hx
        by_contra hx'
        have hev : φ s =ᶠ[𝓝 x] (fun _ ↦ (0 : ℂ)) := by
          filter_upwards [(isClosed_tsupport (φ s)).isOpen_compl.mem_nhds hx'] with y hy
          by_contra hne
          exact hy (subset_closure (show y ∈ Function.support (φ s) from hne))
        have hfd : fderiv ℝ (φ s) x = 0 := by
          rw [hev.fderiv_eq]
          simp
        exact hx (by simp [partialD, hfd])
      exact IsCompact.of_isClosed_subset (hφ s).2.1 (isClosed_tsupport (partialD i α φ s))
        (closure_minimal hsub (isClosed_tsupport (φ s)))
    exact hcont.memLp_of_hasCompactSupport hsupp
  · intro s
    simp [tendsto_const_nhds]
  · intro α s
    simp [tendsto_const_nhds]

/-- The assumptions of Theorem 2.1 can hold, for two particles that do interact, and states with finite energies exist. -/
theorem witness_matter : ∃ (sys : Matter 2) (Ω : Set E3), IsOpen Ω ∧ Bornology.IsBounded Ω ∧ volume Ω = 1 ∧
    IsBoundedBelow .nonrelativistic sys Ω ∧ (energies .nonrelativistic sys Ω 0).Nonempty ∧ sys.coupling 0 1 ≠ 0 := by
  let V₁ : ℝ := (volume (Metric.ball (0 : E3) 1)).toReal
  have hV₁_pos_enn : 0 < volume (Metric.ball (0 : E3) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hV₁_lt_top : volume (Metric.ball (0 : E3) 1) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : E3) 1).measure_lt_top
  have hV₁_pos : 0 < V₁ := ENNReal.toReal_pos hV₁_pos_enn.ne' hV₁_lt_top.ne
  let R : ℝ := V₁⁻¹ ^ (1 / 3 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (inv_pos.mpr hV₁_pos) _
  have hR_cube : R ^ 3 = V₁⁻¹ := by
    dsimp only [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hV₁_pos.le)]
    have h3 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
    rw [h3, Real.rpow_one]
  let Ω : Set E3 := Metric.ball (0 : E3) R
  have hvol : volume Ω = 1 := by
    dsimp only [Ω]
    rw [volume.addHaar_ball (0 : E3) hR_pos.le, finrank_euclideanSpace_fin, hR_cube]
    have hV₁_eq : volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal V₁ :=
      (ENNReal.ofReal_toReal hV₁_lt_top.ne).symm
    rw [hV₁_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV₁_pos.le),
      inv_mul_cancel₀ hV₁_pos.ne', ENNReal.ofReal_one]
  have hbdd : IsBoundedBelow .nonrelativistic witnessSys Ω := by
    intro L _
    refine ⟨0, ?_⟩
    rintro e ⟨ϱ, K, U, hϱ, _, hE, rfl⟩
    have hK_nonneg : 0 ≤ K := by
      rcases hE.1 with ⟨k, hk, rfl⟩
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rcases hk i with ⟨g, _, hsum⟩
      refine ge_of_tendsto' hsum fun t ↦ Finset.sum_nonneg fun n _ ↦ ?_
      refine mul_nonneg (hϱ.weight_nonneg n) ?_
      refine div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun α _ ↦ ?_))
        (by dsimp [Matter.m, witnessSys]; norm_num)
      exact Finset.sum_nonneg fun s _ ↦ integral_nonneg fun x ↦ sq_nonneg _
    have hU_nonneg : 0 ≤ U := by
      rcases hE.2 with ⟨A, hA, rfl⟩
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦ ?_
      have hc : 0 ≤ witnessSys.coupling i j := by
        simp [Matter.coupling, Matter.q, Matter.m, witnessSys]
      have hA_nonneg : 0 ≤ A i j := by
        refine ge_of_tendsto' (hA i j (Finset.mem_Ioi.mp hj)).2 fun t ↦ ?_
        refine Finset.sum_nonneg fun k _ ↦ ?_
        refine mul_nonneg (hϱ.weight_nonneg k) ?_
        refine Finset.sum_nonneg fun s _ ↦ ?_
        exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (norm_nonneg _)
      exact mul_nonneg hc hA_nonneg
    linarith
  have hcoup : witnessSys.coupling 0 1 ≠ 0 := by
    simp [Matter.coupling, Matter.q, Matter.m, witnessSys]
  let e₀ : E3 := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  let c₁ : E3 := (R / 2) • e₀
  let c₂ : E3 := -c₁
  have hc₁_norm : ‖c₁‖ = R / 2 := by
    dsimp only [c₁]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
  have hc₂_norm : ‖c₂‖ = R / 2 := by
    dsimp only [c₂]
    rw [norm_neg, hc₁_norm]
  have hc_dist : dist c₁ c₂ = R := by
    rw [dist_eq_norm]
    have hsub : c₁ - c₂ = (2 : ℝ) • c₁ := by
      dsimp only [c₂]
      rw [sub_neg_eq_add, two_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num), hc₁_norm]
    ring
  have hB₁_sub : Metric.closedBall c₁ (R / 4) ⊆ Ω := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have htri := dist_triangle x c₁ 0
    simp only [dist_zero_right, hc₁_norm] at htri ⊢
    linarith
  have hB₂_sub : Metric.closedBall c₂ (R / 4) ⊆ Ω := by
    intro x hx
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have htri := dist_triangle x c₂ 0
    simp only [dist_zero_right, hc₂_norm] at htri ⊢
    linarith
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by
    rintro ⟨_ | _ | n, hn⟩
    · left; rfl
    · right; rfl
    · omega
  let b₁ : ContDiffBump c₁ := ⟨R / 8, R / 4, by positivity, by linarith⟩
  let b₂ : ContDiffBump c₂ := ⟨R / 8, R / 4, by positivity, by linarith⟩
  let φ₀ : Config 2 → ℝ := fun x ↦ b₁ (x 0) * b₂ (x 1)
  let K₀ : Set (Config 2) :=
    Set.univ.pi fun i : Fin 2 ↦
      match i.val with
      | 0 => Metric.closedBall c₁ (R / 4)
      | _ => Metric.closedBall c₂ (R / 4)
  have hK₀_mem : ∀ x : Config 2,
      x ∈ K₀ ↔ x 0 ∈ Metric.closedBall c₁ (R / 4) ∧ x 1 ∈ Metric.closedBall c₂ (R / 4) := by
    intro x
    exact ⟨fun hx ↦ ⟨hx 0 (mem_univ 0), hx 1 (mem_univ 1)⟩, fun ⟨h0, h1⟩ i _ ↦ by
      rcases hfin2 i with rfl | rfl
      · exact h0
      · exact h1⟩
  have hK₀_compact : IsCompact K₀ :=
    isCompact_univ_pi fun i ↦ by
      rcases hfin2 i with rfl | rfl <;> exact isCompact_closedBall _ _
  have hK₀_sub_box : K₀ ⊆ box 2 Ω := by
    intro x hx i
    rcases (hK₀_mem x).mp hx with ⟨h0, h1⟩
    rcases hfin2 i with rfl | rfl
    · exact hB₁_sub h0
    · exact hB₂_sub h1
  have hK₀_sep : ∀ x ∈ K₀, R / 2 ≤ ‖x 0 - x 1‖ := by
    intro x hx
    rcases (hK₀_mem x).mp hx with ⟨h0, h1⟩
    rw [Metric.mem_closedBall] at h0 h1
    rw [← dist_eq_norm]
    have ht1 := dist_triangle c₁ (x 0) c₂
    have ht2 := dist_triangle (x 0) (x 1) c₂
    rw [hc_dist, dist_comm c₁ (x 0)] at ht1
    linarith
  have hφ₀_supp_sub : Function.support φ₀ ⊆ K₀ := by
    intro x hx
    have hne : b₁ (x 0) ≠ 0 ∧ b₂ (x 1) ≠ 0 := mul_ne_zero_iff.mp hx
    refine (hK₀_mem x).mpr ⟨?_, ?_⟩
    · have hmem : x 0 ∈ Metric.ball c₁ b₁.rOut := by
        rw [← b₁.support_eq]
        exact hne.1
      exact Metric.ball_subset_closedBall hmem
    · have hmem : x 1 ∈ Metric.ball c₂ b₂.rOut := by
        rw [← b₂.support_eq]
        exact hne.2
      exact Metric.ball_subset_closedBall hmem
  have hproj0 : ContDiff ℝ ∞ (fun x : Config 2 ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) : Config 2 →L[ℝ] E3).contDiff
  have hproj1 : ContDiff ℝ ∞ (fun x : Config 2 ↦ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2) : Config 2 →L[ℝ] E3).contDiff
  have hφ₀_contDiff : ContDiff ℝ ∞ φ₀ :=
    (b₁.contDiff.comp hproj0).mul (b₂.contDiff.comp hproj1)
  have hφ₀_sq_supp : HasCompactSupport (fun x : Config 2 ↦ (φ₀ x) ^ 2) := by
    have hsub : Function.support (fun x : Config 2 ↦ (φ₀ x) ^ 2) ⊆ K₀ := by
      intro x hx
      apply hφ₀_supp_sub
      intro h0
      exact hx (by simp [h0])
    exact IsCompact.of_isClosed_subset hK₀_compact (isClosed_tsupport _)
      (closure_minimal hsub hK₀_compact.isClosed)
  have hφ₀_sq_int : Integrable (fun x : Config 2 ↦ (φ₀ x) ^ 2) volume :=
    (hφ₀_contDiff.continuous.pow 2).integrable_of_hasCompactSupport hφ₀_sq_supp
  let U₀ : Set (Config 2) :=
    Set.univ.pi fun i : Fin 2 ↦
      match i.val with
      | 0 => Metric.ball c₁ (R / 8)
      | _ => Metric.ball c₂ (R / 8)
  have hU₀_mem : ∀ x : Config 2,
      x ∈ U₀ ↔ x 0 ∈ Metric.ball c₁ (R / 8) ∧ x 1 ∈ Metric.ball c₂ (R / 8) := by
    intro x
    exact ⟨fun hx ↦ ⟨hx 0 (mem_univ 0), hx 1 (mem_univ 1)⟩, fun ⟨h0, h1⟩ i _ ↦ by
      rcases hfin2 i with rfl | rfl
      · exact h0
      · exact h1⟩
  have hU₀_open : IsOpen U₀ :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ by
      rcases hfin2 i with rfl | rfl <;> exact Metric.isOpen_ball
  have hU₀_nonempty : U₀.Nonempty := by
    refine ⟨fun i ↦ match i.val with | 0 => c₁ | _ => c₂, (hU₀_mem _).mpr ⟨?_, ?_⟩⟩
    · exact Metric.mem_ball_self (by positivity)
    · exact Metric.mem_ball_self (by positivity)
  have hU₀_sub_K₀ : U₀ ⊆ K₀ := by
    intro x hx
    rcases (hU₀_mem x).mp hx with ⟨h0, h1⟩
    exact (hK₀_mem x).mpr
      ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) h0),
       Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) h1)⟩
  have hU₀_pos : 0 < volume U₀ := hU₀_open.measure_pos volume hU₀_nonempty
  have hU₀_lt_top : volume U₀ < ⊤ :=
    lt_of_le_of_lt (measure_mono hU₀_sub_K₀) hK₀_compact.measure_lt_top
  have hφ₀_one : ∀ x ∈ U₀, φ₀ x = 1 := by
    intro x hx
    rcases (hU₀_mem x).mp hx with ⟨h0, h1⟩
    dsimp only [φ₀]
    rw [b₁.one_of_mem_closedBall (Metric.ball_subset_closedBall h0),
      b₂.one_of_mem_closedBall (Metric.ball_subset_closedBall h1), mul_one]
  let I₀ : ℝ := ∫ x : Config 2, (φ₀ x) ^ 2
  have hI_pos : 0 < I₀ := by
    haveI : IsFiniteMeasure (volume.restrict U₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hU₀_lt_top⟩
    have h1 : (0 : ℝ) < ∫ _ in U₀, (1 : ℝ) := by
      rw [integral_const]
      simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos hU₀_pos.ne' hU₀_lt_top.ne
    have h2 : ∫ _ in U₀, (1 : ℝ) ≤ ∫ x in U₀, (φ₀ x) ^ 2 := by
      refine integral_mono_ae (integrable_const (1 : ℝ)) hφ₀_sq_int.integrableOn ?_
      filter_upwards [ae_restrict_mem hU₀_open.measurableSet] with x hx
      rw [hφ₀_one x hx]
      norm_num
    have h3 : ∫ x in U₀, (φ₀ x) ^ 2 ≤ I₀ :=
      setIntegral_le_integral hφ₀_sq_int (ae_of_all _ fun x ↦ sq_nonneg _)
    linarith
  let a₀ : ℝ := (Real.sqrt I₀)⁻¹
  have ha₀_sq : a₀ ^ 2 * I₀ = 1 := by
    dsimp only [a₀]
    rw [inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ hI_pos.ne']
  let ψ : Wave 2 witnessSys.d := fun _ x ↦ ((a₀ * φ₀ x : ℝ) : ℂ)
  have hψ_supp_sub : ∀ s, Function.support (ψ s) ⊆ K₀ := by
    intro s x hx
    apply hφ₀_supp_sub
    intro h0
    exact hx (by simp [ψ, h0])
  have hψ_test : IsTest Ω ψ := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hφ₀_contDiff)
    · exact IsCompact.of_isClosed_subset hK₀_compact (isClosed_tsupport _)
        (closure_minimal (hψ_supp_sub s) hK₀_compact.isClosed)
    · exact (closure_minimal (hψ_supp_sub s) hK₀_compact.isClosed).trans hK₀_sub_box
  have hψ_cont : ∀ s, Continuous (ψ s) := fun s ↦ (hψ_test s).1.continuous
  have hψ_ip : ip ψ ψ = 1 := by
    unfold ip
    let s₀ : Fin 2 → Fin witnessSys.d := fun _ ↦ ⟨0, by dsimp [witnessSys]; omega⟩
    have hsum : (∑ s : Fin 2 → Fin witnessSys.d, ∫ x : Config 2, conj (ψ s x) * ψ s x) =
        ∫ x : Config 2, conj (ψ s₀ x) * ψ s₀ x := by
      refine Finset.sum_eq_single s₀ ?_ (by simp)
      intro s _ hs
      exfalso
      apply hs
      funext i
      apply Fin.ext
      have hlt := (s i).isLt
      dsimp [witnessSys] at hlt
      dsimp [s₀]
      omega
    rw [hsum]
    have hpoint : ∀ x : Config 2, conj (ψ s₀ x) * ψ s₀ x =
        Complex.ofRealCLM (a₀ ^ 2 * (φ₀ x) ^ 2) := by
      intro x
      dsimp only [ψ]
      rw [Complex.ofRealCLM_apply, Complex.conj_ofReal]
      push_cast
      ring
    simp_rw [hpoint]
    have hint_eq : (∫ x : Config 2, Complex.ofRealCLM (a₀ ^ 2 * (φ₀ x) ^ 2)) =
        Complex.ofRealCLM (∫ x : Config 2, a₀ ^ 2 * (φ₀ x) ^ 2) := by
      first
      | exact Complex.ofRealCLM.integral_comp_comm (hφ₀_sq_int.const_mul (a₀ ^ 2))
      | exact (Complex.ofRealCLM.integral_comp_comm (hφ₀_sq_int.const_mul (a₀ ^ 2))).symm
    rw [hint_eq, integral_const_mul, Complex.ofRealCLM_apply]
    change ((a₀ ^ 2 * I₀ : ℝ) : ℂ) = 1
    rw [ha₀_sq]
    norm_num
  let ϱ : MixedState 2 witnessSys.d :=
    { weight := fun k ↦ if k = 0 then 1 else 0
      wave := fun k ↦ if k = 0 then ψ else 0 }
  have hϱ_state : IsState witnessSys Ω ϱ := by
    refine
      { weight_nonneg := fun k ↦ by dsimp only [ϱ]; split_ifs <;> norm_num
        weight_sum := by
          have h := hasSum_single (0 : ℕ) (f := ϱ.weight) (fun k hk ↦ by simp [ϱ, hk])
          simpa [ϱ] using h
        isL2 := fun k s ↦ by
          by_cases hk : k = 0
          · subst hk
            have h0 : ϱ.wave 0 = ψ := by dsimp only [ϱ]; exact if_pos rfl
            rw [h0]
            exact (hψ_cont s).memLp_of_hasCompactSupport (hψ_test s).2.1
          · have h0 : ϱ.wave k = (0 : Wave 2 witnessSys.d) := by dsimp only [ϱ]; exact if_neg hk
            rw [h0]
            exact (isTest_zero Ω s).1.continuous.memLp_of_hasCompactSupport (isTest_zero Ω s).2.1
        orthonormal := fun k l hk hl ↦ by
          have hk0 : k = 0 := by
            by_contra hne
            exact hk (by simp [ϱ, hne])
          have hl0 : l = 0 := by
            by_contra hne
            exact hl (by simp [ϱ, hne])
          subst hk0; subst hl0
          have h0 : ϱ.wave 0 = ψ := by dsimp only [ϱ]; exact if_pos rfl
          rw [h0, if_pos rfl]
          exact hψ_ip
        support := fun k s ↦ ae_of_all _ fun x hx ↦ by
          by_cases hk : k = 0
          · subst hk
            have h0 : ϱ.wave 0 = ψ := by dsimp only [ϱ]; exact if_pos rfl
            rw [h0]
            by_contra hne
            exact hx (hK₀_sub_box (hψ_supp_sub s hne))
          · have h0 : ϱ.wave k = (0 : Wave 2 witnessSys.d) := by dsimp only [ϱ]; exact if_neg hk
            rw [h0]
            rfl
        spin := fun _ s ⟨i, hi⟩ ↦ by
          exfalso
          have hlt := (s i).isLt
          dsimp [witnessSys] at hi hlt
          omega
        exchange := fun _ i j hij hkind ↦ by
          dsimp [witnessSys] at hkind
          exact absurd (Fin.ext hkind) hij
        zero := fun k hk ↦ by
          have hk0 : k ≠ 0 := by rintro rfl; simp [ϱ] at hk
          dsimp only [ϱ]
          exact if_neg hk0 }
  let Kvec : Fin 2 → ℝ := fun i ↦
    witnessSys.hbar ^ 2 * (∑ α, normSq (partialD i α ψ)) / (2 * witnessSys.m i)
  have hK : ∀ i : Fin 2, IsKineticEnergy .nonrelativistic witnessSys Ω ϱ i (Kvec i) := by
    intro i
    let g : ℕ → Fin 3 → Wave 2 witnessSys.d := fun k α ↦ if k = 0 then partialD i α ψ else 0
    refine ⟨g, ?_, ?_⟩
    · intro k
      by_cases hk : k = 0
      · subst hk
        have h1 : ϱ.wave 0 = ψ := by dsimp only [ϱ]; exact if_pos rfl
        have h2 : g 0 = fun α ↦ partialD i α ψ := by
          funext α
          dsimp only [g]
          exact if_pos rfl
        rw [h1, h2]
        exact isGradient_of_isTest Ω i ψ hψ_test
      · have h1 : ϱ.wave k = (0 : Wave 2 witnessSys.d) := by dsimp only [ϱ]; exact if_neg hk
        have h2 : g k = fun α ↦ partialD i α (0 : Wave 2 witnessSys.d) := by
          funext α
          dsimp only [g]
          rw [if_neg hk, partialD_zero]
        rw [h1, h2]
        exact isGradient_of_isTest Ω i 0 (isTest_zero Ω)
    · have h := hasSum_single (0 : ℕ)
        (f := fun k ↦ ϱ.weight k *
          (witnessSys.hbar ^ 2 * (∑ α, normSq (g k α)) / (2 * witnessSys.m i)))
        (fun k hk ↦ by simp [ϱ, hk])
      have h0 : ϱ.weight 0 *
          (witnessSys.hbar ^ 2 * (∑ α, normSq (g 0 α)) / (2 * witnessSys.m i)) = Kvec i := by
        have h1 : ϱ.weight 0 = 1 := by dsimp only [ϱ]; exact if_pos rfl
        have h2 : ∀ α, g 0 α = partialD i α ψ := fun α ↦ by dsimp only [g]; exact if_pos rfl
        dsimp only [Kvec]
        simp_rw [h2]
        rw [h1, one_mul]
      rwa [h0] at h
  let Amat : Fin 2 → Fin 2 → ℝ := fun i j ↦
    ∑ s : Fin 2 → Fin witnessSys.d, ∫ x : Config 2, ‖ψ s x‖ ^ 2 / ‖x i - x j‖
  let Uval : ℝ := ∑ i : Fin 2, ∑ j ∈ Finset.Ioi i, witnessSys.coupling i j * Amat i j
  have hU : IsCoulombEnergy witnessSys ϱ Uval := by
    refine ⟨Amat, ?_, rfl⟩
    intro i j hij
    have hi : i = 0 := by
      rcases hfin2 i with rfl | rfl
      · rfl
      · rcases hfin2 j with rfl | rfl <;> exact absurd hij (by decide)
    have hj : j = 1 := by
      subst hi
      rcases hfin2 j with rfl | rfl
      · exact absurd hij (by decide)
      · rfl
    subst hi; subst hj
    refine ⟨?_, ?_⟩
    · intro k s
      by_cases hk : k = 0
      · subst hk
        have hfun : (fun x : Config 2 ↦ ‖ϱ.wave 0 s x‖ ^ 2 / ‖x 0 - x 1‖) =
            (fun x : Config 2 ↦ ‖ψ s x‖ ^ 2 / ‖x 0 - x 1‖) := by
          have h0 : ϱ.wave 0 = ψ := by dsimp only [ϱ]; exact if_pos rfl
          rw [h0]
        rw [hfun]
        have hdom : Integrable (fun x : Config 2 ↦ ‖ψ s x‖ ^ 2 / (R / 2)) volume := by
          have hcont : Continuous (fun x : Config 2 ↦ ‖ψ s x‖ ^ 2 / (R / 2)) :=
            ((hψ_cont s).norm.pow 2).div_const (R / 2)
          have hsupp : HasCompactSupport (fun x : Config 2 ↦ ‖ψ s x‖ ^ 2 / (R / 2)) := by
            have hsub : Function.support (fun x : Config 2 ↦ ‖ψ s x‖ ^ 2 / (R / 2)) ⊆ K₀ := by
              intro x hx
              apply hψ_supp_sub s
              intro h0
              exact hx (by simp [h0])
            exact IsCompact.of_isClosed_subset hK₀_compact (isClosed_tsupport _)
              (closure_minimal hsub hK₀_compact.isClosed)
          exact hcont.integrable_of_hasCompactSupport hsupp
        refine hdom.mono' ?_ ?_
        · exact (((hψ_cont s).norm.pow 2).measurable.div
            (((continuous_apply (0 : Fin 2)).sub (continuous_apply (1 : Fin 2))).norm.measurable)).aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (norm_nonneg _))]
          by_cases hx : x ∈ K₀
          · have hdist : R / 2 ≤ ‖x 0 - x 1‖ := hK₀_sep x hx
            have hR2 : 0 < R / 2 := by positivity
            rw [div_le_div_iff₀ (lt_of_lt_of_le hR2 hdist) hR2]
            exact mul_le_mul_of_nonneg_left hdist (sq_nonneg _)
          · have h0 : ψ s x = 0 := by
              by_contra hne
              exact hx (hψ_supp_sub s hne)
            simp [h0]
      · have hzero : (fun x : Config 2 ↦ ‖ϱ.wave k s x‖ ^ 2 / ‖x 0 - x 1‖) = fun _ ↦ (0 : ℝ) := by
          funext x
          have h0 : ϱ.wave k = (0 : Wave 2 witnessSys.d) := by dsimp only [ϱ]; exact if_neg hk
          rw [h0]
          change ‖(0 : ℂ)‖ ^ 2 / ‖x 0 - x 1‖ = 0
          simp
        rw [hzero]
        exact integrable_zero _ _ _
    · have h := hasSum_single (0 : ℕ)
        (f := fun k ↦ ϱ.weight k * ∑ s, ∫ x : Config 2, ‖ϱ.wave k s x‖ ^ 2 / ‖x 0 - x 1‖)
        (fun k hk ↦ by simp [ϱ, hk])
      have h0 : ϱ.weight 0 *
          (∑ s : Fin 2 → Fin witnessSys.d, ∫ x : Config 2, ‖ϱ.wave 0 s x‖ ^ 2 / ‖x 0 - x 1‖) =
          Amat 0 1 := by
        have h1 : ϱ.weight 0 = 1 := by dsimp only [ϱ]; exact if_pos rfl
        have h2 : ϱ.wave 0 = ψ := by dsimp only [ϱ]; exact if_pos rfl
        dsimp only [Amat]
        rw [h1, h2, one_mul]
      rwa [h0] at h
  have hne : (energies .nonrelativistic witnessSys Ω 0).Nonempty :=
    ⟨(∑ i : Fin 2, Kvec i) + Uval, ϱ, ∑ i : Fin 2, Kvec i, Uval,
      hϱ_state, by simp, ⟨⟨Kvec, hK, rfl⟩, hU⟩, rfl⟩
  exact ⟨witnessSys, Ω, Metric.isOpen_ball, Metric.isBounded_ball, hvol, hbdd, hne, hcoup⟩

/-- The assumptions of Theorem 3.1 can hold: a sphere of uniform density made of an ideal gas. -/
theorem witness_star : ∃ st : Star, st.IsEquilibrium ∧ (∀ r ∈ Ioo 0 st.R, st.B r ≤ 2 * st.P r - 2 / 9 * st.u r) ∧
    ∀ r ∈ Ioo 0 st.R, st.u r ≤ 3 * st.P r := by
  let st : Star :=
    { R := 1
      G := 1
      ρ := fun _ ↦ 1
      P := fun r ↦ 2 * Real.pi / 3 * (1 - r ^ 2)
      u := fun r ↦ Real.pi * (1 - r ^ 2)
      B := fun r ↦ 10 * Real.pi / 9 * (1 - r ^ 2)
      μ := fun _ ↦ 0 }
  have hmass : ∀ r : ℝ, st.massInside r = 4 * Real.pi / 3 * r ^ 3 := by
    intro r
    unfold Star.massInside
    dsimp only [st]
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) r,
        HasDerivAt (fun t : ℝ ↦ 4 * Real.pi / 3 * t ^ 3) (4 * Real.pi * s ^ 2 * 1) s := by
      intro s _
      have hpow3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * s ^ 2) s := by
        simpa using hasDerivAt_pow 3 s
      convert hpow3.const_mul (4 * Real.pi / 3) using 1
      ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ 4 * Real.pi * s ^ 2 * 1) volume 0 r :=
      (((continuous_const.mul (continuous_id.pow 2)).mul continuous_const)).intervalIntegrable 0 r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  refine ⟨st, ?_, ?_, ?_⟩
  · exact
      { R_pos := zero_lt_one
        G_pos := zero_lt_one
        density := ⟨⟨1, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ zero_lt_one, ⟨∅, by dsimp only [st]; exact continuousOn_const⟩⟩
        bulk :=
          ⟨⟨10 * Real.pi / 9, fun r _ ↦ by
              dsimp only [st]
              have hpi : 0 < 10 * Real.pi / 9 := by linarith [Real.pi_pos]
              nlinarith [sq_nonneg r]⟩,
            fun r hr ↦ by
              dsimp only [st] at hr ⊢
              have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
              have hpi : 0 < 10 * Real.pi / 9 := by linarith [Real.pi_pos]
              exact mul_pos hpi h1,
            ⟨∅, by
              dsimp only [st]
              exact (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).continuousOn⟩⟩
        pressure_continuous := by
          dsimp only [st]
          exact (continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).continuousOn
        hydrostatic := by
          refine ⟨∅, fun r hr _ ↦ ?_⟩
          have hr0 : r ≠ 0 := hr.1.ne'
          have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
          rw [hmass r]
          dsimp only [st]
          have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
            simpa using hasDerivAt_pow 2 r
          convert (((hasDerivAt_const r (1 : ℝ)).sub hpow2).const_mul (2 * Real.pi / 3)) using 1
          rw [neg_eq_iff_eq_neg, div_eq_iff hr2]
          ring
        surface := by dsimp only [st]; ring
        energy_integrable := by
          dsimp only [st]
          exact ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2))).mul
            (continuous_id.pow 2)).intervalIntegrable 0 1
        shear_nonneg := fun _ _ ↦ le_rfl
        shear_bounded := ⟨0, fun _ _ ↦ le_rfl⟩
        shear_measurable := by dsimp only [st]; exact aestronglyMeasurable_const }
  · intro r _
    dsimp only [st]
    exact le_of_eq (by ring)
  · intro r hr
    dsimp only [st] at hr ⊢
    have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have h2 : 0 < Real.pi * (1 - r ^ 2) := mul_pos Real.pi_pos h1
    have h3 : 3 * (2 * Real.pi / 3 * (1 - r ^ 2)) = 2 * (Real.pi * (1 - r ^ 2)) := by ring
    linarith

end StiffnessLimit
