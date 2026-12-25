/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Band
public import StiffnessLimit.Proofs.Best
public import StiffnessLimit.Proofs.CoulombForm
public import StiffnessLimit.Proofs.Feasible
public import StiffnessLimit.Proofs.LowerBound
public import StiffnessLimit.Proofs.Ninth
public import StiffnessLimit.Proofs.Poincare
public import StiffnessLimit.Proofs.StarLower
public import StiffnessLimit.Proofs.StarMode

/-! # Forms of the theorems that follow from the ones before -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

/-- The Hamiltonian is bounded below: proved in case (NR), assumed in case (R). -/
theorem bounded_below (κ : Kinetic) (sys : Matter N) (Ω : Set E3) (hb : κ = .relativistic → IsBoundedBelow κ sys Ω) : IsBoundedBelow κ sys Ω := by
  cases κ with
  | nonrelativistic => exact prove_nonrelativistic_bounded_below sys Ω
  | relativistic => exact hb rfl

theorem bounded_below_strained (κ : Kinetic) (sys : Matter N) (Ω : Set E3)
    (hb : κ = .relativistic → ∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), BddBelow (energies κ sys (F '' Ω) 0)) :
    ∀ᶠ (F : E3 →L[ℝ] E3) in 𝓝 (1 : E3 →L[ℝ] E3), BddBelow (energies κ sys (F '' Ω) 0) := by
  cases κ with
  | nonrelativistic =>
    refine Eventually.of_forall fun F ↦ ?_
    have h := prove_nonrelativistic_bounded_below sys (F '' Ω) 1 one_pos
    rwa [one_smul] at h
  | relativistic => exact hb rfl

theorem one_rpow_smul (Ω : Set E3) : ((1 : ℝ) ^ (1 / 3 : ℝ)) • Ω = Ω := by
  rw [Real.one_rpow, one_smul]

theorem nonempty_of_volume (Ω : Set E3) (hvol : volume Ω = 1) : Ω.Nonempty := by
  rw [nonempty_iff_ne_empty]
  rintro rfl
  simp at hvol

/-- The least kinetic energy in a bounded region is positive. -/
theorem idealEnergy_pos (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hbd : Bornology.IsBounded Ω) (S : ℝ)
    (hne : (energies .nonrelativistic sys Ω S).Nonempty) : 0 < idealEnergy sys Ω S 1 := by
  obtain ⟨k₀, hk₀, hk⟩ := kinetic_lower_bound sys hN Ω hbd
  refine lt_of_lt_of_le hk₀ ?_
  unfold idealEnergy
  rw [one_rpow_smul]
  refine le_csInf ?_ ?_
  · obtain ⟨e, ϱ, K, U, h₁, h₂, h₃, -⟩ := hne
    exact ⟨K, ϱ, U, h₁, h₂, h₃⟩
  · rintro K ⟨ϱ, U, h₁, -, h₃⟩
    exact hk ϱ K U h₁ h₃

/-- The energy of the ideal gas is positive. -/
theorem ideal_gas_energy_pos (sys : Matter N) (Ω : Set E3) (hbd : Bornology.IsBounded Ω)
    (hfree : ∀ i j, i < j → sys.coupling i j = 0) (S : ℝ) (hN : 0 < N) (hne : (energies .nonrelativistic sys Ω S).Nonempty) :
    0 < energy .nonrelativistic sys Ω S 1 := by
  obtain ⟨k₀, hk₀, hk⟩ := kinetic_lower_bound sys hN Ω hbd
  refine lt_of_lt_of_le hk₀ ?_
  unfold energy
  rw [one_rpow_smul]
  refine le_csInf hne ?_
  rintro e ⟨ϱ, K, U, h₁, -, h₃, rfl⟩
  have hU : U = 0 := by
    obtain ⟨-, A, -, rfl⟩ := h₃
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    rw [hfree i j (Finset.mem_Ioi.mp hj), zero_mul]
  rw [hU, add_zero]
  exact hk ϱ K U h₁ h₃

/-- At high density the pressure of nonrelativistic matter is positive. -/
theorem pressure_pos_high_density (sys : Matter N) (hN : 0 < N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω)
    (hvol : volume Ω = 1) (hb : IsBoundedBelow .nonrelativistic sys Ω) (S : ℝ) (hne : (energies .nonrelativistic sys Ω S).Nonempty) :
    ∃ W, 0 < W ∧ ∀ V, 0 < V → V < W → DifferentiableAt ℝ (energy .nonrelativistic sys Ω S) V →
      0 < pressure (energy .nonrelativistic sys Ω S) V := by
  set k := idealEnergy sys Ω S 1 with hkdef
  have hk : 0 < k := idealEnergy_pos sys hN Ω hbd S hne
  set c := energy .nonrelativistic sys Ω S 1 with hc
  set X := (|c| + k) / k with hX
  have hX1 : 1 ≤ X := by
    rw [hX, le_div_iff₀ hk]
    have := abs_nonneg c
    linarith
  have hX0 : 0 < X := by linarith
  refine ⟨(X ^ 3)⁻¹, by positivity, fun V hV hVW hd ↦ ?_⟩
  have hX3 : (1 : ℝ) ≤ X ^ 3 := one_le_pow₀ hX1
  have hV1 : V ≤ 1 := hVW.le.trans (inv_le_one_of_one_le₀ hX3)
  have h := prove_cor_band_lower sys Ω hΩ hbd hvol hb S V 1 k hV hV1 hne (by rw [div_one]) hd
  rw [div_one, ← hc] at h
  refine lt_of_lt_of_le ?_ h
  have hy : 0 < 1 / V := by positivity
  have hyX : X ≤ (1 / V) ^ (1 / 3 : ℝ) := by
    have h1 : X ^ 3 ≤ 1 / V := by
      rw [le_div_iff₀ hV]
      have := mul_le_mul_of_nonneg_left hVW.le (by positivity : (0 : ℝ) ≤ X ^ 3)
      rwa [mul_inv_cancel₀ (by positivity)] at this
    calc X = (X ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hsplit : (1 / V) ^ (5 / 3 : ℝ) = (1 / V) ^ (4 / 3 : ℝ) * (1 / V) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hy]; norm_num
  rw [hsplit]
  have hp : 0 < (1 / V) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hy _
  have hkX : k * X = |c| + k := by rw [hX]; field_simp
  have h2 : |c| + k ≤ k * (1 / V) ^ (1 / 3 : ℝ) := hkX ▸ mul_le_mul_of_nonneg_left hyX hk.le
  have h3 : 0 < 2 / 3 * (k * (1 / V) ^ (1 / 3 : ℝ)) + 1 / 3 * (c - k) := by
    have := neg_abs_le c
    have := abs_nonneg c
    linarith
  calc (0 : ℝ) < (1 / V) ^ (4 / 3 : ℝ) * (2 / 3 * (k * (1 / V) ^ (1 / 3 : ℝ)) + 1 / 3 * (c - k)) := mul_pos hp h3
    _ = _ := by ring

/-- The remark after Proposition 2.3, with a positive pressure. -/
theorem one_ninth_positive_pressure (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hb : IsBoundedBelow .nonrelativistic sys Ω) (k w : ℝ) (hw : 0 < w)
    (hk : ∀ ϱ K U, IsState sys Ω ϱ → HasEnergies .nonrelativistic sys Ω ϱ K U → k ≤ K)
    (ϱ₀ : MixedState N sys.d) (h₀ : IsState sys Ω ϱ₀) (hE₀ : HasEnergies .nonrelativistic sys Ω ϱ₀ k (-w))
    (c : ℝ) (hc : c < 1 / 9) (V₀ : ℝ) (hV₀ : 0 < V₀) :
    ∃ V B, 0 < V ∧ V < V₀ ∧ DifferentiableAt ℝ (energy .nonrelativistic sys Ω 0) V ∧ 0 < pressure (energy .nonrelativistic sys Ω 0) V ∧
      HasDerivAt (fun W ↦ -derivWithin (energy .nonrelativistic sys Ω 0) (Ioi W) W) (-(B / V)) V ∧
      5 / 3 * pressure (energy .nonrelativistic sys Ω 0) V -
        c * ((2 * energy .nonrelativistic sys Ω 0 V - 3 * pressure (energy .nonrelativistic sys Ω 0) V * V) / V) < B := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | h
    · obtain ⟨-, A, -, hA⟩ := hE₀
      simp at hA
      linarith
    · exact h
  obtain ⟨W, hW, hWp⟩ := pressure_pos_high_density sys hN Ω hΩ hbd hvol hb 0
    ⟨_, ϱ₀, k, -w, h₀, by simp, hE₀, rfl⟩
  obtain ⟨V, B, hV, hVV, hd, hB, hlt⟩ := prove_one_ninth_is_best sys Ω hΩ hbd hvol hb k w hw hk ϱ₀ h₀ hE₀ c hc (min V₀ W)
    (lt_min hV₀ hW)
  exact ⟨V, B, hV, hVV.trans_le (min_le_left _ _), hd, hWp V hV (hVV.trans_le (min_le_right _ _)) hd, hB, hlt⟩


end StiffnessLimit
