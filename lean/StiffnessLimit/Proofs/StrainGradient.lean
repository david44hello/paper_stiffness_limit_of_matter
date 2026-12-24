/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainBasic

/-! # Gradients of strained wave functions -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-- The strained wave function is a constant times the composition with a continuous linear map. -/
private theorem strain_form (F : E3 →L[ℝ] E3) : ∃ (C : ℂ) (Φ : Config N →L[ℝ] Config N),
    (∀ x i, Φ x i = F.inverse (x i)) ∧
      ∀ (φ : Wave N d) (s : Fin N → Fin d), strainWave F φ s = fun y ↦ C * φ s (Φ y) :=
  ⟨((|F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ),
    ContinuousLinearMap.pi fun i ↦ F.inverse.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ E3) i),
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

private theorem exists_equiv (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) :
    ∃ e : E3 ≃L[ℝ] E3, (e : E3 →L[ℝ] E3) = F :=
  ⟨F.toContinuousLinearEquivOfDetNeZero hF, F.coe_toContinuousLinearEquivOfDetNeZero hF⟩

theorem isTest_strain (D : Set E3) (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (φ : Wave N d) (h : IsTest D φ) :
    IsTest (F '' D) (strainWave F φ) := by
  obtain ⟨e, he⟩ := exists_equiv F hF
  have hinv : F.inverse = (e.symm : E3 →L[ℝ] E3) := by
    rw [← he]
    exact ContinuousLinearMap.inverse_equiv e
  obtain ⟨C, Φ, hΦ, hw⟩ := strain_form (N := N) (d := d) F
  have hfix : ∀ (x : Config N) (i : Fin N), F (Φ x i) = x i := by
    intro x i
    rw [hΦ, hinv, ← he]
    exact e.apply_symm_apply (x i)
  let Ψ : Config N ≃L[ℝ] Config N := ContinuousLinearEquiv.piCongrRight fun _ ↦ e.symm
  have hΨ : (Φ : Config N → Config N) = Ψ.toHomeomorph := by
    funext x i
    rw [hΦ, hinv]
    rfl
  intro s
  obtain ⟨h1, h2, h3⟩ := h s
  have hcs : HasCompactSupport (φ s ∘ Φ) := by
    rw [hΨ]
    exact h2.comp_homeomorph Ψ.toHomeomorph
  rw [hw φ s]
  refine ⟨contDiff_const.mul (h1.comp Φ.contDiff), ?_, ?_⟩
  · exact HasCompactSupport.mul_left (f := fun _ ↦ C) hcs
  · intro x hx
    have hx1 : x ∈ tsupport (φ s ∘ Φ) :=
      tsupport_mul_subset_right (f := fun _ ↦ C) (g := φ s ∘ Φ) hx
    have hx2 : Φ x ∈ tsupport (φ s) := tsupport_comp_subset_preimage (φ s) Φ.continuous hx1
    have hx3 : ∀ i, Φ x i ∈ D := h3 hx2
    show ∀ i, x i ∈ F '' D
    exact fun i ↦ ⟨Φ x i, hx3 i, hfix x i⟩

private theorem expand_basis (v : E3) : v = ∑ β, v β • (EuclideanSpace.single β (1 : ℝ) : E3) := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] at h
  exact h.symm

theorem partialD_strain (D : Set E3) (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (φ : Wave N d) (h : IsTest D φ) (i : Fin N) (α : Fin 3) :
    partialD i α (strainWave F φ) = strainGrad F (fun β ↦ partialD i β φ) α := by
  obtain ⟨C, Φ, hΦ, hw⟩ := strain_form (N := N) (d := d) F
  have hv : Φ (Pi.single i (EuclideanSpace.single α (1 : ℝ))) =
      ∑ β, (F.inverse (EuclideanSpace.single α (1 : ℝ)) β) •
        (Pi.single i (EuclideanSpace.single β (1 : ℝ)) : Config N) := by
    funext j
    rw [hΦ, Finset.sum_apply]
    by_cases hj : j = i
    · subst hj
      simp only [Pi.smul_apply, Pi.single_eq_same]
      exact expand_basis _
    · simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, map_zero, smul_zero, Finset.sum_const_zero]
  funext s x
  have hd : HasFDerivAt (φ s) (fderiv ℝ (φ s) (Φ x)) (Φ x) :=
    ((h s).1.differentiable (by simp) (Φ x)).hasFDerivAt
  have hc : HasFDerivAt (fun y ↦ C * φ s (Φ y)) (C • (fderiv ℝ (φ s) (Φ x)).comp Φ) x :=
    (hd.comp x Φ.hasFDerivAt).const_mul C
  have h1 : partialD i α (strainWave F φ) s x =
      C * fderiv ℝ (φ s) (Φ x) (Φ (Pi.single i (EuclideanSpace.single α (1 : ℝ)))) := by
    show fderiv ℝ (strainWave F φ s) x (Pi.single i (EuclideanSpace.single α (1 : ℝ))) = _
    rw [hw φ s]
    exact DFunLike.congr_fun hc.fderiv _
  have h2 : strainGrad F (fun β ↦ partialD i β φ) α s x =
      C * ∑ β, ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * partialD i β φ s (Φ x) :=
    congrFun (hw (fun s x ↦ ∑ β, ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) *
      partialD i β φ s x) s) x
  rw [h1, h2, hv, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [map_smul, Complex.real_smul]
  rfl

private theorem isL2_test {D : Set E3} {φ : Wave N d} (h : IsTest D φ) : IsL2 φ :=
  fun s ↦ (h s).1.continuous.memLp_of_hasCompactSupport (h s).2.1

private theorem isL2_partialD {D : Set E3} {φ : Wave N d} (h : IsTest D φ) (i : Fin N) (β : Fin 3) :
    IsL2 (partialD i β φ) := by
  intro s
  have hc : Continuous fun x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single β (1 : ℝ))) :=
    ((h s).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport
      fun x ↦ fderiv ℝ (φ s) x (Pi.single i (EuclideanSpace.single β (1 : ℝ))) :=
    HasCompactSupport.fderiv_apply ℝ (h s).2.1 _
  exact hc.memLp_of_hasCompactSupport hs

private theorem const_sq (a : ℝ) (ha : 0 < a) (N : ℕ) : a ^ N * (a ^ (-(N : ℝ) / 2)) ^ 2 = 1 := by
  have h1 : (a ^ (-(N : ℝ) / 2)) ^ 2 = a ^ (-(N : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul ha.le]
    congr 1
    ring
  rw [h1, Real.rpow_neg ha.le, Real.rpow_natCast]
  exact mul_inv_cancel₀ (pow_pos ha N).ne'

private theorem integral_sq_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (χ : Wave N d)
    (s : Fin N → Fin d) : ∫ x, ‖strainWave F χ s x‖ ^ 2 = ∫ x, ‖χ s x‖ ^ 2 := by
  have e1 : ∀ x : Config N, ‖strainWave F χ s x‖ ^ 2 =
      (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 * ‖χ s (fun i ↦ F.inverse (x i))‖ ^ 2 := by
    intro x
    show ‖((|F.det| ^ (-(N : ℝ) / 2) : ℝ) : ℂ) * χ s (fun i ↦ F.inverse (x i))‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc ∫ x, ‖strainWave F χ s x‖ ^ 2
      = ∫ x : Config N, (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 * ‖χ s (fun i ↦ F.inverse (x i))‖ ^ 2 :=
        integral_congr_ae (Eventually.of_forall e1)
    _ = (|F.det| ^ N) • ∫ x : Config N, (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 * ‖χ s x‖ ^ 2 :=
        integral_strain F hF fun x ↦ (|F.det| ^ (-(N : ℝ) / 2)) ^ 2 * ‖χ s x‖ ^ 2
    _ = ∫ x, ‖χ s x‖ ^ 2 := by
        rw [integral_const_mul, smul_eq_mul, ← mul_assoc, const_sq _ (abs_pos.mpr hF), one_mul]

private theorem eLpNorm_two {f : Config N → ℂ} (hf : MemLp f 2 volume) :
    eLpNorm f 2 volume = ENNReal.ofReal ((∫ x, ‖f x‖ ^ 2) ^ (2 : ℝ)⁻¹) := by
  have h := hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

private theorem eLpNorm_strain (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (χ : Wave N d) (h : IsL2 χ)
    (s : Fin N → Fin d) : eLpNorm (strainWave F χ s) 2 volume = eLpNorm (χ s) 2 volume := by
  rw [eLpNorm_two (isL2_strain F hF χ h s), eLpNorm_two (h s), integral_sq_strain F hF χ s]

private theorem eLpNorm_combo (w : Fin 3 → ℂ) (q : Fin 3 → Config N → ℂ) :
    eLpNorm (fun x ↦ ∑ β, w β * q β x) 2 volume ≤ ∑ β, ‖w β‖ₑ * eLpNorm (q β) 2 volume := by
  have e : (fun x ↦ ∑ β, w β * q β x) = ∑ β, w β • q β := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [e]
  exact (eLpNorm_sum_le one_le_two).trans
    (le_of_eq (Finset.sum_congr rfl fun β _ ↦ eLpNorm_const_smul (w β) (q β) 2 volume))

private theorem strain_sub (F : E3 →L[ℝ] E3) (a b : Wave N d) (s : Fin N → Fin d) :
    strainWave F a s - strainWave F b s = strainWave F (a - b) s := by
  funext x
  simp only [strainWave, Pi.sub_apply, mul_sub]

theorem isGradient_strain (D : Set E3) (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (i : Fin N) (ψ : Wave N d) (g : Fin 3 → Wave N d)
    (h : IsGradient D i ψ g) : IsGradient (F '' D) i (strainWave F ψ) (strainGrad F g) := by
  obtain ⟨hψ, hg, φ, hφ, hlim, hglim⟩ := h
  refine ⟨isL2_strain F hF ψ hψ, fun α ↦ ?_, fun n ↦ strainWave F (φ n),
    fun n ↦ isTest_strain D F hF (φ n) (hφ n), fun s ↦ ?_, fun α s ↦ ?_⟩
  · exact isL2_strain F hF
      (fun s x ↦ ∑ β, ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x)
      (fun s ↦ memLp_finsetSum _ fun β _ ↦ (hg β s).const_mul _)
  · have h1 : ∀ n, eLpNorm (φ n s - ψ s) 2 volume =
        eLpNorm (strainWave F (φ n) s - strainWave F ψ s) 2 volume := by
      intro n
      rw [strain_sub]
      exact (eLpNorm_strain F hF (φ n - ψ) (fun s ↦ (isL2_test (hφ n) s).sub (hψ s)) s).symm
    exact (hlim s).congr h1
  · obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℂ,
        ∀ β, w β = ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) := ⟨_, fun _ ↦ rfl⟩
    have h2 : ∀ n, eLpNorm (partialD i α (strainWave F (φ n)) s - strainGrad F g α s) 2 volume ≤
        ∑ β, ‖w β‖ₑ * eLpNorm (partialD i β (φ n) s - g β s) 2 volume := by
      intro n
      have hL : IsL2 (fun (s : Fin N → Fin d) (x : Config N) ↦
          ∑ β, w β * (partialD i β (φ n) s - g β s) x) := fun s ↦
        memLp_finsetSum _ fun β _ ↦ ((isL2_partialD (hφ n) i β s).sub (hg β s)).const_mul (w β)
      have e1 : partialD i α (strainWave F (φ n)) s - strainGrad F g α s =
          strainWave F (fun s x ↦ ∑ β, w β * (partialD i β (φ n) s - g β s) x) s := by
        rw [partialD_strain D F hF (φ n) (hφ n) i α]
        funext x
        simp only [strainGrad, strainWave, hw, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [e1, eLpNorm_strain F hF _ hL s]
      exact eLpNorm_combo w fun β ↦ partialD i β (φ n) s - g β s
    have h3 : Tendsto (fun n ↦ ∑ β, ‖w β‖ₑ * eLpNorm (partialD i β (φ n) s - g β s) 2 volume)
        atTop (𝓝 0) := by
      have h4 : ∀ β ∈ (Finset.univ : Finset (Fin 3)), Tendsto
          (fun n ↦ ‖w β‖ₑ * eLpNorm (partialD i β (φ n) s - g β s) 2 volume) atTop (𝓝 0) := by
        intro β _
        have h5 := ENNReal.Tendsto.const_mul (a := ‖w β‖ₑ) (hglim β s) (Or.inr enorm_ne_top)
        rwa [mul_zero] at h5
      have h6 := tendsto_finsetSum (Finset.univ : Finset (Fin 3)) h4
      rwa [Finset.sum_const_zero] at h6
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3
      (fun _ ↦ zero_le) h2

end StiffnessLimit
