/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainBasic

/-! # The norm of a strained gradient -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private theorem norm_sq_comb (a : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    ‖∑ β, ((a β : ℝ) : ℂ) * z β‖ ^ 2 = ∑ β, ∑ γ, a β * a γ * (conj (z β) * z γ).re := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

private theorem integrable_conj_mul (g h : Wave N d) (hg : IsL2 g) (hh : IsL2 h) (s : Fin N → Fin d) :
    Integrable (fun x ↦ conj (g s x) * h s x) volume :=
  (MemLp.star (hg s)).integrable_mul (hh s)

private theorem integrable_norm_sq (g : Wave N d) (hg : IsL2 g) (s : Fin N → Fin d) :
    Integrable (fun x ↦ ‖g s x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm (hg s).aestronglyMeasurable).1 (hg s)

/-- The square of the norm of a real linear combination of three wave functions. -/
private theorem normSq_comb (a : Fin 3 → ℝ) (g : Fin 3 → Wave N d) (hg : ∀ α, IsL2 (g α)) :
    normSq (fun s x ↦ ∑ β, ((a β : ℝ) : ℂ) * g β s x) = ∑ β, ∑ γ, a β * a γ * (ip (g β) (g γ)).re := by
  have hi : ∀ β γ s, Integrable (fun x ↦ conj (g β s x) * g γ s x) volume := fun β γ s ↦
    integrable_conj_mul (g β) (g γ) (hg β) (hg γ) s
  have hr : ∀ β γ s, ∫ x, (conj (g β s x) * g γ s x).re = (∫ x, conj (g β s x) * g γ s x).re := fun β γ s ↦
    integral_re (hi β γ s)
  have hre : ∀ β γ s, Integrable (fun x ↦ a β * a γ * (conj (g β s x) * g γ s x).re) volume := fun β γ s ↦
    Integrable.const_mul (Integrable.re (hi β γ s)) (a β * a γ)
  have h1 : normSq (fun s x ↦ ∑ β, ((a β : ℝ) : ℂ) * g β s x) =
      ∑ s, ∫ x, ∑ β, ∑ γ, a β * a γ * (conj (g β s x) * g γ s x).re := by
    unfold normSq
    refine Finset.sum_congr rfl fun s _ ↦ integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    exact norm_sq_comb a (fun β ↦ g β s x)
  have h2 : ∀ s, ∫ x, ∑ β, ∑ γ, a β * a γ * (conj (g β s x) * g γ s x).re =
      ∑ β, ∑ γ, a β * a γ * (∫ x, conj (g β s x) * g γ s x).re := by
    intro s
    refine Eq.trans (integral_finsetSum Finset.univ fun β _ ↦
      integrable_finsetSum Finset.univ fun γ _ ↦ hre β γ s) ?_
    refine Finset.sum_congr rfl fun β _ ↦ Eq.trans (integral_finsetSum Finset.univ fun γ _ ↦ hre β γ s) ?_
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    exact (integral_const_mul (a β * a γ) _).trans (congrArg (fun t ↦ a β * a γ * t) (hr β γ s))
  rw [h1, Finset.sum_congr rfl fun s _ ↦ h2 s]
  unfold ip
  simp only [Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm)

private theorem normSq_const_mul (c : ℝ) (ψ : Wave N d) :
    normSq (fun s x ↦ (c : ℂ) * ψ s x) = c ^ 2 * normSq ψ := by
  unfold normSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  refine Eq.trans ?_ (integral_const_mul (c ^ 2) fun x ↦ ‖ψ s x‖ ^ 2)
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  change ‖(c : ℂ) * ψ s x‖ ^ 2 = c ^ 2 * ‖ψ s x‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem inverse_smul_one_apply (L : ℝ) (hL : 0 < L) (α β : Fin 3) :
    (L • (1 : E3 →L[ℝ] E3)).inverse (EuclideanSpace.single α (1 : ℝ)) β = L⁻¹ * if β = α then 1 else 0 := by
  rw [inverse_smul_one L hL]
  have h : (L⁻¹ • (1 : E3 →L[ℝ] E3)) (EuclideanSpace.single α (1 : ℝ)) β =
      L⁻¹ * (EuclideanSpace.single α (1 : ℝ) : E3) β := by
    first
      | rfl
      | simp
  rw [h]
  first
    | rw [PiLp.single_apply]
    | simp [PiLp.single_apply]
    | simp [Pi.single_apply]

/-- `∑_α |(F⁻ᵀ g)_α|²` in the mean is the form `strainForm` of the matrix of the inner products of the components of `g`. -/
theorem normSq_strainGrad (F : E3 →L[ℝ] E3) (hF : F.det ≠ 0) (g : Fin 3 → Wave N d) (hg : ∀ α, IsL2 (g α)) :
    ∑ α, normSq (strainGrad F g α) = strainForm F (fun β γ ↦ (ip (g β) (g γ)).re) := by
  unfold strainForm
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have h1 : normSq (strainGrad F g α) =
      normSq (fun s x ↦ ∑ β, ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x) :=
    normSq_strain F hF (fun s x ↦ ∑ β, ((F.inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x)
  exact h1.trans (normSq_comb (fun β ↦ F.inverse (EuclideanSpace.single α (1 : ℝ)) β) g hg)

theorem normSq_strainGrad_dilation (L : ℝ) (hL : 0 < L) (g : Fin 3 → Wave N d) :
    ∑ α, normSq (strainGrad (L • 1) g α) = (∑ α, normSq (g α)) / L ^ 2 := by
  have key : ∀ α, normSq (strainGrad (L • 1) g α) = L⁻¹ ^ 2 * normSq (g α) := by
    intro α
    have h1 : normSq (strainGrad (L • 1) g α) = normSq (fun s x ↦
        ∑ β, (((L • (1 : E3 →L[ℝ] E3)).inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x) :=
      normSq_strain (L • (1 : E3 →L[ℝ] E3)) (det_smul_one_ne_zero L hL) (fun s x ↦
        ∑ β, (((L • (1 : E3 →L[ℝ] E3)).inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x)
    have h2 : (fun s x ↦
        ∑ β, (((L • (1 : E3 →L[ℝ] E3)).inverse (EuclideanSpace.single α (1 : ℝ)) β : ℝ) : ℂ) * g β s x) =
        (fun s x ↦ ((L⁻¹ : ℝ) : ℂ) * g α s x : Wave N d) := by
      funext s x
      rw [Finset.sum_eq_single α]
      · rw [inverse_smul_one_apply L hL, ite_eq_left rfl, mul_one]
      · intro β _ hβ
        rw [inverse_smul_one_apply L hL, ite_eq_right hβ, mul_zero, Complex.ofReal_zero, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ α) h
    rw [h1, h2]
    exact normSq_const_mul L⁻¹ (g α)
  rw [Finset.sum_congr rfl fun α _ ↦ key α, ← Finset.mul_sum, inv_pow, div_eq_mul_inv, mul_comm]

theorem abs_ip_re_le (g h : Wave N d) (hg : IsL2 g) (hh : IsL2 h) : |(ip g h).re| ≤ (normSq g + normSq h) / 2 := by
  have key : ∀ s, ‖∫ x, conj (g s x) * h s x‖ ≤ ((∫ x, ‖g s x‖ ^ 2) + ∫ x, ‖h s x‖ ^ 2) / 2 := by
    intro s
    have hI : Integrable (fun x ↦ (‖g s x‖ ^ 2 + ‖h s x‖ ^ 2) / 2) volume :=
      Integrable.div_const (Integrable.add (integrable_norm_sq g hg s) (integrable_norm_sq h hh s)) 2
    have e : ∫ x, (‖g s x‖ ^ 2 + ‖h s x‖ ^ 2) / 2 = ((∫ x, ‖g s x‖ ^ 2) + ∫ x, ‖h s x‖ ^ 2) / 2 :=
      (integral_div (2 : ℝ) _).trans
        (congrArg (fun t : ℝ ↦ t / 2) (integral_add (integrable_norm_sq g hg s) (integrable_norm_sq h hh s)))
    refine le_trans (norm_integral_le_of_norm_le hI (ae_of_all _ fun x ↦ ?_)) (le_of_eq e)
    rw [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖g s x‖ - ‖h s x‖)]
  calc |(ip g h).re| ≤ ‖ip g h‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ s, ‖∫ x, conj (g s x) * h s x‖ := norm_sum_le _ _
    _ ≤ ∑ s, ((∫ x, ‖g s x‖ ^ 2) + ∫ x, ‖h s x‖ ^ 2) / 2 := Finset.sum_le_sum fun s _ ↦ key s
    _ = (normSq g + normSq h) / 2 := by
      unfold normSq
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]

end StiffnessLimit
