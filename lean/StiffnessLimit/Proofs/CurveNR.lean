/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.StrainGradient
public import StiffnessLimit.Proofs.StrainNorm

/-! # The nonrelativistic kinetic energy under dilations and strains -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma normSq_nonneg (ψ : Wave N d) : 0 ≤ normSq ψ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

private lemma conj_mul_self_eq (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have him : (conj z * z).im = 0 := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hre : 0 ≤ (conj z * z).re := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have h1 : z.re * z.re - -z.im * z.im = z.re ^ 2 + z.im ^ 2 := by ring
    rw [h1]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hcast : conj z * z = (((conj z * z).re : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [him])
  have hnorm : (conj z * z).re = ‖z‖ ^ 2 := by
    calc (conj z * z).re
        = |(conj z * z).re| := (abs_of_nonneg hre).symm
      _ = ‖(((conj z * z).re : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖conj z * z‖ := by rw [← hcast]
      _ = ‖conj z‖ * ‖z‖ := norm_mul _ _
      _ = ‖z‖ * ‖z‖ := by rw [RCLike.norm_conj]
      _ = ‖z‖ ^ 2 := (sq _).symm
  rw [hcast, hnorm]

private lemma ip_conj (φ ψ : Wave N d) : conj (ip φ ψ) = ip ψ φ := by
  simp only [ip, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← integral_conj]
  refine congrArg (integral volume) (funext fun x ↦ ?_)
  simp [mul_comm]

private lemma ip_re_symm (φ ψ : Wave N d) : (ip φ ψ).re = (ip ψ φ).re := by
  rw [← ip_conj φ ψ, Complex.conj_re]

private lemma ip_self_re (ψ : Wave N d) : (ip ψ ψ).re = normSq ψ := by
  have h : ip ψ ψ = RCLike.ofReal (normSq ψ) := by
    simp only [ip, normSq, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfun : (fun x ↦ conj (ψ s x) * ψ s x) = (fun x ↦ RCLike.ofReal (‖ψ s x‖ ^ 2)) :=
      funext fun x ↦ (conj_mul_self_eq (ψ s x)).trans (Complex.ext (by simp) (by simp))
    rw [hfun]
    exact integral_ofReal
  rw [h]
  simp

theorem kinetic_curve_nr (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (i : Fin N) (K : ℝ)
    (h : IsKineticEnergy .nonrelativistic sys D ϱ i K) :
    0 ≤ K ∧ ∀ a : ℝ, 0 < a → IsKineticEnergy .nonrelativistic sys (a⁻¹ • D) (strainState (a⁻¹ • 1) ϱ) i (a ^ 2 * K) := by
  rcases h with ⟨g, hg, hsum⟩
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [← hsum.tsum_eq]
    exact tsum_nonneg fun k ↦
      mul_nonneg (hϱ.weight_nonneg k)
        (div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun α _ ↦ normSq_nonneg _)) (by linarith))
  · have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
    refine ⟨fun k ↦ strainGrad (a⁻¹ • 1) (g k), fun k ↦ ?_, ?_⟩
    · have hgrad := isGradient_strain D (a⁻¹ • 1) (det_smul_one_ne_zero a⁻¹ ha_inv) i (ϱ.wave k) (g k) (hg k)
      rwa [image_smul_one] at hgrad
    · have heq : (fun k ↦ ϱ.weight k *
          (sys.hbar ^ 2 * (∑ α, normSq (strainGrad (a⁻¹ • 1) (g k) α)) / (2 * sys.m i))) =
          fun k ↦ a ^ 2 * (ϱ.weight k * (sys.hbar ^ 2 * (∑ α, normSq (g k α)) / (2 * sys.m i))) := by
        ext k
        rw [normSq_strainGrad_dilation a⁻¹ ha_inv (g k), inv_pow, div_inv_eq_mul]
        ring
      change HasSum (fun k ↦ ϱ.weight k *
        (sys.hbar ^ 2 * (∑ α, normSq (strainGrad (a⁻¹ • 1) (g k) α)) / (2 * sys.m i))) (a ^ 2 * K)
      rw [heq]
      exact hsum.mul_left (a ^ 2)

theorem kinetic_strain_nr (sys : Matter N) (D : Set E3) (ϱ : MixedState N sys.d) (hϱ : IsState sys D ϱ) (i : Fin N) (K : ℝ)
    (h : IsKineticEnergy .nonrelativistic sys D ϱ i K) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ, T.IsSymm ∧ T.trace = K ∧
      ∀ F : E3 →L[ℝ] E3, F.det ≠ 0 → IsKineticEnergy .nonrelativistic sys (F '' D) (strainState F ϱ) i (strainForm F T) := by
  rcases h with ⟨g, hg, hsum⟩
  have hm : 0 < sys.m i := sys.mass_pos (sys.kind i)
  have hsum_f : Summable (fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (∑ α, normSq (g k α)) / (2 * sys.m i))) :=
    hsum.summable
  have hT_summable : ∀ β γ : Fin 3,
      Summable (fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (ip (g k β) (g k γ)).re / (2 * sys.m i))) := fun β γ ↦ by
    refine hsum_f.of_norm_bounded fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (hϱ.weight_nonneg k), abs_of_nonneg (sq_nonneg sys.hbar),
      abs_of_pos (by linarith : 0 < 2 * sys.m i)]
    have h1 : |(ip (g k β) (g k γ)).re| ≤ (normSq (g k β) + normSq (g k γ)) / 2 :=
      abs_ip_re_le (g k β) (g k γ) ((hg k).2.1 β) ((hg k).2.1 γ)
    have h2 : normSq (g k β) ≤ ∑ α, normSq (g k α) :=
      Finset.single_le_sum (fun α _ ↦ normSq_nonneg _) (Finset.mem_univ β)
    have h3 : normSq (g k γ) ≤ ∑ α, normSq (g k α) :=
      Finset.single_le_sum (fun α _ ↦ normSq_nonneg _) (Finset.mem_univ γ)
    have h4 : |(ip (g k β) (g k γ)).re| ≤ ∑ α, normSq (g k α) := by linarith
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (sq_nonneg _)) (by linarith))
      (hϱ.weight_nonneg k)
  let T : Matrix (Fin 3) (Fin 3) ℝ := fun β γ ↦
    ∑' k, ϱ.weight k * (sys.hbar ^ 2 * (ip (g k β) (g k γ)).re / (2 * sys.m i))
  have hT_symm : T.IsSymm := by
    show T.transpose = T
    ext β γ
    rw [Matrix.transpose_apply]
    dsimp only [T]
    refine tsum_congr fun k ↦ ?_
    rw [ip_re_symm]
  have hT_trace : T.trace = K := by
    have htrace_sum : HasSum (fun k ↦ ∑ α : Fin 3,
        ϱ.weight k * (sys.hbar ^ 2 * (ip (g k α) (g k α)).re / (2 * sys.m i))) (∑ α : Fin 3, T α α) :=
      hasSum_sum fun α _ ↦ (hT_summable α α).hasSum
    have heq : (fun k ↦ ∑ α : Fin 3,
        ϱ.weight k * (sys.hbar ^ 2 * (ip (g k α) (g k α)).re / (2 * sys.m i))) =
        fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (∑ α : Fin 3, normSq (g k α)) / (2 * sys.m i)) := by
      ext k
      simp_rw [ip_self_re]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
    rw [heq] at htrace_sum
    exact htrace_sum.unique hsum
  refine ⟨T, hT_symm, hT_trace, fun F hF ↦ ?_⟩
  refine ⟨fun k ↦ strainGrad F (g k), fun k ↦ isGradient_strain D F hF i (ϱ.wave k) (g k) (hg k), ?_⟩
  have hsf : HasSum (fun k ↦ ∑ α, ∑ β, ∑ γ,
      F.inverse (EuclideanSpace.single α (1 : ℝ)) β *
      F.inverse (EuclideanSpace.single α (1 : ℝ)) γ *
      (ϱ.weight k * (sys.hbar ^ 2 * (ip (g k β) (g k γ)).re / (2 * sys.m i)))) (strainForm F T) := by
    unfold strainForm
    refine hasSum_sum fun α _ ↦ hasSum_sum fun β _ ↦ hasSum_sum fun γ _ ↦ ?_
    exact ((hT_summable β γ).hasSum).mul_left _
  have heq : (fun k ↦ ϱ.weight k * (sys.hbar ^ 2 * (∑ α, normSq (strainGrad F (g k) α)) / (2 * sys.m i))) =
      fun k ↦ ∑ α, ∑ β, ∑ γ,
        F.inverse (EuclideanSpace.single α (1 : ℝ)) β *
        F.inverse (EuclideanSpace.single α (1 : ℝ)) γ *
        (ϱ.weight k * (sys.hbar ^ 2 * (ip (g k β) (g k γ)).re / (2 * sys.m i))) := by
    ext k
    rw [normSq_strainGrad F hF (g k) (hg k).2.1]
    simp only [strainForm, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    ring
  change HasSum (fun k ↦ ϱ.weight k *
    (sys.hbar ^ 2 * (∑ α, normSq (strainGrad F (g k) α)) / (2 * sys.m i))) (strainForm F T)
  rw [heq]
  exact hsf

end StiffnessLimit
