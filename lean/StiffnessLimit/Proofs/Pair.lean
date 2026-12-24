/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.FreeFinite
public import StiffnessLimit.Proofs.StateCurve
public import StiffnessLimit.Proofs.Stiff

/-! # Corollary 2.6 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma freeEnergy_le_of_dilation (sys : Matter N) (Ω : Set E3)
    (T V W a K U s : ℝ) (ha : 0 < a)
    (hscale : W ^ (1 / 3 : ℝ) = a⁻¹ * V ^ (1 / 3 : ℝ))
    (hbd : BddBelow (freeEnergies .nonrelativistic sys (W ^ (1 / 3 : ℝ) • Ω) T))
    (ϱ : MixedState N sys.d)
    (hstate : IsState sys (V ^ (1 / 3 : ℝ) • Ω) ϱ)
    (hen : HasEnergies .nonrelativistic sys (V ^ (1 / 3 : ℝ) • Ω) ϱ K U)
    (hs_nn : 0 ≤ s) (hs : entropy sys ϱ = ENNReal.ofReal s) :
    freeEnergy .nonrelativistic sys Ω T W ≤ a ^ 2 * K + a * U - T * s := by
  obtain ⟨Kf, _, hstep, _, _, _, hnr⟩ :=
    state_curve .nonrelativistic sys (V ^ (1 / 3 : ℝ) • Ω) ϱ hstate K U hen
  obtain ⟨hstate', hen'⟩ := hstep a ha
  have hKf : Kf a = a ^ 2 * K := (hnr rfl).2 a ha
  rw [hKf] at hen'
  have hD : a⁻¹ • (V ^ (1 / 3 : ℝ) • Ω) = W ^ (1 / 3 : ℝ) • Ω := by
    rw [smul_smul, ← hscale]
  rw [hD] at hstate' hen'
  exact csInf_le hbd ⟨strainState (a⁻¹ • 1) ϱ, a ^ 2 * K, a * U, s, hstate', hs_nn,
    by rw [entropy_strain, hs], hen', rfl⟩

theorem prove_cor_pair (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (T₁ T₂ V₁ V₂ K₁ K₂ U₁ U₂ : ℝ) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) (ϱ₁ ϱ₂ : MixedState N sys.d)
    (h₁ : IsEquilibriumState .nonrelativistic sys Ω T₁ V₁ ϱ₁ K₁ U₁) (h₂ : IsEquilibriumState .nonrelativistic sys Ω T₂ V₂ ϱ₂ K₂ U₂) :
    let a₁ := V₁ ^ (-(1 / 3) : ℝ)
    let a₂ := V₂ ^ (-(1 / 3) : ℝ)
    (a₁ ^ 2 / T₁ - a₂ ^ 2 / T₂) * (K₁ / a₁ ^ 2 - K₂ / a₂ ^ 2) + (a₁ / T₁ - a₂ / T₂) * (U₁ / a₁ - U₂ / a₂) ≤ 0 := by
  intro a₁ a₂
  obtain ⟨hstate₁, hen₁, s₁, hs₁_nn, hs₁, hleast₁⟩ := h₁
  obtain ⟨hstate₂, hen₂, s₂, hs₂_nn, hs₂, hleast₂⟩ := h₂
  have hbd₁ := hleast₁.bddBelow
  have hbd₂ := hleast₂.bddBelow
  have hF₁ : freeEnergy .nonrelativistic sys Ω T₁ V₁ = K₁ + U₁ - T₁ * s₁ := hleast₁.csInf_eq
  have hF₂ : freeEnergy .nonrelativistic sys Ω T₂ V₂ = K₂ + U₂ - T₂ * s₂ := hleast₂.csInf_eq
  have ha₁ : 0 < a₁ := Real.rpow_pos_of_pos hV₁ _
  have ha₂ : 0 < a₂ := Real.rpow_pos_of_pos hV₂ _
  have hV₁_pow : V₁ ^ (1 / 3 : ℝ) = a₁⁻¹ := by
    dsimp only [a₁]
    rw [Real.rpow_neg hV₁.le, inv_inv]
  have hV₂_pow : V₂ ^ (1 / 3 : ℝ) = a₂⁻¹ := by
    dsimp only [a₂]
    rw [Real.rpow_neg hV₂.le, inv_inv]
  have hscale₁ : V₁ ^ (1 / 3 : ℝ) = (a₁ / a₂)⁻¹ * V₂ ^ (1 / 3 : ℝ) := by
    rw [hV₁_pow, hV₂_pow]
    field_simp <;> ring
  have hscale₂ : V₂ ^ (1 / 3 : ℝ) = (a₂ / a₁)⁻¹ * V₁ ^ (1 / 3 : ℝ) := by
    rw [hV₁_pow, hV₂_pow]
    field_simp <;> ring
  have hineq₁ : K₁ + U₁ - T₁ * s₁ ≤ (a₁ / a₂) ^ 2 * K₂ + (a₁ / a₂) * U₂ - T₁ * s₂ := by
    rw [← hF₁]
    exact freeEnergy_le_of_dilation sys Ω T₁ V₂ V₁ (a₁ / a₂) K₂ U₂ s₂ (div_pos ha₁ ha₂)
      hscale₁ hbd₁ ϱ₂ hstate₂ hen₂ hs₂_nn hs₂
  have hineq₂ : K₂ + U₂ - T₂ * s₂ ≤ (a₂ / a₁) ^ 2 * K₁ + (a₂ / a₁) * U₁ - T₂ * s₁ := by
    rw [← hF₂]
    exact freeEnergy_le_of_dilation sys Ω T₂ V₁ V₂ (a₂ / a₁) K₁ U₁ s₁ (div_pos ha₂ ha₁)
      hscale₂ hbd₂ ϱ₁ hstate₁ hen₁ hs₁_nn hs₁
  have hle₁ : (K₁ + U₁ - T₁ * s₁) / T₁ ≤ ((a₁ / a₂) ^ 2 * K₂ + (a₁ / a₂) * U₂ - T₁ * s₂) / T₁ :=
    div_le_div_of_nonneg_right hineq₁ hT₁.le
  have hle₂ : (K₂ + U₂ - T₂ * s₂) / T₂ ≤ ((a₂ / a₁) ^ 2 * K₁ + (a₂ / a₁) * U₁ - T₂ * s₁) / T₂ :=
    div_le_div_of_nonneg_right hineq₂ hT₂.le
  have heq : (a₁ ^ 2 / T₁ - a₂ ^ 2 / T₂) * (K₁ / a₁ ^ 2 - K₂ / a₂ ^ 2) +
      (a₁ / T₁ - a₂ / T₂) * (U₁ / a₁ - U₂ / a₂) =
      (K₁ + U₁ - T₁ * s₁) / T₁ + (K₂ + U₂ - T₂ * s₂) / T₂ -
      (((a₁ / a₂) ^ 2 * K₂ + (a₁ / a₂) * U₂ - T₁ * s₂) / T₁ +
        ((a₂ / a₁) ^ 2 * K₁ + (a₂ / a₁) * U₁ - T₂ * s₁) / T₂) := by
    field_simp <;> ring
  rw [heq]
  linarith [hle₁, hle₂]

theorem prove_equilibrium_virial (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (T V K U : ℝ) (hT : 0 < T) (hV : 0 < V) (ϱ : MixedState N sys.d)
    (h : IsEquilibriumState .nonrelativistic sys Ω T V ϱ K U) (hd : DifferentiableAt ℝ (freeEnergy .nonrelativistic sys Ω T) V) :
    K = 3 * pressure (freeEnergy .nonrelativistic sys Ω T) V * V - (K + U) ∧
      U = 2 * (K + U) - 3 * pressure (freeEnergy .nonrelativistic sys Ω T) V * V := by
  have hb := free_energy_bounded_below .nonrelativistic sys Ω hbd (by simp)
  obtain ⟨hstate, hen, s, hs_nn, hs, hleast⟩ := h
  have hF : freeEnergy .nonrelativistic sys Ω T V = K + U - T * s := hleast.csInf_eq
  let E : ℝ → ℝ := fun v ↦ freeEnergy .nonrelativistic sys Ω T v + T * s
  let Kf : ℝ → ℝ := fun a ↦ a ^ 2 * K
  have hE : DifferentiableAt ℝ E V := hd.add (differentiableAt_const (T * s))
  have hK : HasDerivAt Kf (2 * K) 1 := by
    convert (hasDerivAt_pow 2 (1 : ℝ)).mul_const K using 1
    norm_num <;> ring
  have hle : ∀ᶠ a in 𝓝 (1 : ℝ), E (V * a ^ (-3 : ℝ)) ≤ Kf a + a * U := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with a ha
    have ha : 0 < a := ha
    have hW : 0 < V * a ^ (-3 : ℝ) := mul_pos hV (Real.rpow_pos_of_pos ha _)
    have hscale : (V * a ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) = a⁻¹ * V ^ (1 / 3 : ℝ) := by
      have hmul : (-3 : ℝ) * (1 / 3 : ℝ) = -1 := by norm_num
      rw [Real.mul_rpow hV.le (Real.rpow_nonneg ha.le _), ← Real.rpow_mul ha.le, hmul,
        Real.rpow_neg ha.le 1, Real.rpow_one, mul_comm]
    have hstep := freeEnergy_le_of_dilation sys Ω T V (V * a ^ (-3 : ℝ)) a K U s ha hscale
      (hb T (V * a ^ (-3 : ℝ)) hT hW) ϱ hstate hen hs_nn hs
    dsimp only [E, Kf]
    linarith
  have heq : E V = Kf 1 + U := by
    dsimp only [E, Kf]
    rw [hF]
    ring
  have hvir : 3 * pressure E V * V = 2 * K + U :=
    virial_of_touch E Kf V U (2 * K) hV hE hK hle heq
  have hP : pressure E V = pressure (freeEnergy .nonrelativistic sys Ω T) V := by
    unfold pressure
    have hderiv : deriv E V = deriv (freeEnergy .nonrelativistic sys Ω T) V :=
      (hd.hasDerivAt.add_const (T * s)).deriv
    rw [hderiv]
  rw [hP] at hvir
  exact ⟨by linarith, by linarith⟩

end StiffnessLimit
