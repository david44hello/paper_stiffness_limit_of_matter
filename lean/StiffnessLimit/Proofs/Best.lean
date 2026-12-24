/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import StiffnessLimit.Proofs.Stiff
public import StiffnessLimit.Proofs.StateCurve

/-! # Proposition 2.3 -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace ComplexConjugate Pointwise

noncomputable section

namespace StiffnessLimit

variable {N d : ℕ}

private lemma hasDerivAt_const_mul_rpow (A q V : ℝ) (hV : 0 < V) :
    HasDerivAt (fun W : ℝ ↦ A * W ^ q) (A * (q * V ^ (q - 1))) V :=
  (Real.hasDerivAt_rpow_const (Or.inl hV.ne')).const_mul A

private lemma pressure_rpow (A q V : ℝ) (hV : 0 < V) :
    pressure (fun W : ℝ ↦ A * W ^ q) V = -(A * q) * V ^ (q - 1) := by
  rw [pressure, (hasDerivAt_const_mul_rpow A q V hV).deriv]
  ring

private lemma bulkModulus_rpow (A q V : ℝ) (hV : 0 < V) :
    bulkModulus (fun W : ℝ ↦ A * W ^ q) V = A * q * (q - 1) * V ^ (q - 1) := by
  have heq : pressure (fun W : ℝ ↦ A * W ^ q) =ᶠ[𝓝 V] fun W : ℝ ↦ -(A * q) * W ^ (q - 1) := by
    filter_upwards [Ioi_mem_nhds hV] with W hW
    exact pressure_rpow A q W hW
  rw [bulkModulus, heq.deriv_eq, (hasDerivAt_const_mul_rpow (-(A * q)) (q - 1) V hV).deriv]
  have hpow : V * V ^ (q - 1 - 1) = V ^ (q - 1) := by
    calc V * V ^ (q - 1 - 1)
        = V ^ (1 : ℝ) * V ^ (q - 1 - 1) := by rw [Real.rpow_one]
      _ = V ^ (1 + (q - 1 - 1)) := by rw [Real.rpow_add hV]
      _ = V ^ (q - 1) := by rw [show (1 : ℝ) + (q - 1 - 1) = q - 1 by ring]
  calc -V * (-(A * q) * ((q - 1) * V ^ (q - 1 - 1)))
      = A * q * (q - 1) * (V * V ^ (q - 1 - 1)) := by ring
    _ = A * q * (q - 1) * V ^ (q - 1) := by rw [hpow]

theorem prove_prop_best (α β A₁ A₂ A₃ : ℝ) (h₁ : 0 < A₁) (h₂ : 0 < A₂) (h₃ : 0 < A₃)
    (gas : ∀ V, 0 < V → bulkModulus (fun W ↦ A₁ * W ^ (-(2 / 3) : ℝ)) V ≤
      α * pressure (fun W ↦ A₁ * W ^ (-(2 / 3) : ℝ)) V - β * (A₁ * V ^ (-(2 / 3) : ℝ) / V))
    (radiation : ∀ V, 0 < V → bulkModulus (fun W ↦ A₂ * W ^ (-(1 / 3) : ℝ)) V ≤
      α * pressure (fun W ↦ A₂ * W ^ (-(1 / 3) : ℝ)) V - β * (A₂ * V ^ (-(1 / 3) : ℝ) / V))
    (crystal : ∀ V, 0 < V → bulkModulus (fun W ↦ -A₃ * W ^ (-(1 / 3) : ℝ)) V ≤
      α * pressure (fun W ↦ -A₃ * W ^ (-(1 / 3) : ℝ)) V - β * (-A₃ * V ^ (-(1 / 3) : ℝ) / V)) :
    2 / 9 ≤ β ∧ α = 4 / 3 + 3 * β ∧
      ∀ E : ℝ → ℝ, ObeysLaw E → ∀ V, 0 < V → DifferentiableAt ℝ E V →
        2 * pressure E V - 2 / 9 * (E V / V) ≤ α * pressure E V - β * (E V / V) := by
  have hgas_ineq : 10 / 9 ≤ 2 / 3 * α - β := by
    have hgas := gas 1 zero_lt_one
    rw [bulkModulus_rpow A₁ (-(2 / 3)) 1 zero_lt_one, pressure_rpow A₁ (-(2 / 3)) 1 zero_lt_one] at hgas
    simp only [Real.one_rpow] at hgas
    have hgas' : A₁ * (10 / 9) ≤ A₁ * (2 / 3 * α - β) := by
      calc A₁ * (10 / 9)
          = A₁ * -(2 / 3) * (-(2 / 3) - 1) * 1 := by ring
        _ ≤ α * (-(A₁ * -(2 / 3)) * 1) - β * (A₁ * 1 / 1) := hgas
        _ = A₁ * (2 / 3 * α - β) := by ring
    exact le_of_mul_le_mul_left hgas' h₁
  have hrad_ineq : 4 / 9 ≤ 1 / 3 * α - β := by
    have hrad := radiation 1 zero_lt_one
    rw [bulkModulus_rpow A₂ (-(1 / 3)) 1 zero_lt_one, pressure_rpow A₂ (-(1 / 3)) 1 zero_lt_one] at hrad
    simp only [Real.one_rpow] at hrad
    have hrad' : A₂ * (4 / 9) ≤ A₂ * (1 / 3 * α - β) := by
      calc A₂ * (4 / 9)
          = A₂ * -(1 / 3) * (-(1 / 3) - 1) * 1 := by ring
        _ ≤ α * (-(A₂ * -(1 / 3)) * 1) - β * (A₂ * 1 / 1) := hrad
        _ = A₂ * (1 / 3 * α - β) := by ring
    exact le_of_mul_le_mul_left hrad' h₂
  have hcry_ineq : 1 / 3 * α - β ≤ 4 / 9 := by
    have hcry := crystal 1 zero_lt_one
    rw [bulkModulus_rpow (-A₃) (-(1 / 3)) 1 zero_lt_one, pressure_rpow (-A₃) (-(1 / 3)) 1 zero_lt_one] at hcry
    simp only [Real.one_rpow] at hcry
    have hcry' : -(A₃ * (4 / 9)) ≤ -(A₃ * (1 / 3 * α - β)) := by
      calc -(A₃ * (4 / 9))
          = -A₃ * -(1 / 3) * (-(1 / 3) - 1) * 1 := by ring
        _ ≤ α * (-(-A₃ * -(1 / 3)) * 1) - β * (-A₃ * 1 / 1) := hcry
        _ = -(A₃ * (1 / 3 * α - β)) := by ring
    exact le_of_mul_le_mul_left (neg_le_neg_iff.mp hcry') h₃
  have hβ : 2 / 9 ≤ β := by linarith
  have hα : α = 4 / 3 + 3 * β := by linarith
  refine ⟨hβ, hα, fun E hE V hV hdiff ↦ ?_⟩
  have hderiv : HasDerivAt E (-pressure E V) V := by
    simpa [pressure] using hdiff.hasDerivAt
  have h3p : 0 ≤ 3 * pressure E V - E V / V :=
    (prove_cor_stiff_one_sided E hE).2.2 V (pressure E V) hV (Or.inl hderiv.hasDerivWithinAt)
  have hdiff_nonneg : 0 ≤ (β - 2 / 9) * (3 * pressure E V - E V / V) :=
    mul_nonneg (sub_nonneg.mpr hβ) h3p
  have hident : α * pressure E V - β * (E V / V) - (2 * pressure E V - 2 / 9 * (E V / V)) =
      (β - 2 / 9) * (3 * pressure E V - E V / V) := by
    rw [hα]
    ring
  rw [← hident] at hdiff_nonneg
  linarith

private lemma coulomb_eq_zero (sys : Matter N) (hfree : ∀ i j, i < j → sys.coupling i j = 0)
    (ϱ : MixedState N sys.d) (U : ℝ) (hU : IsCoulombEnergy sys ϱ U) : U = 0 := by
  rcases hU with ⟨A, _, rfl⟩
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  rw [hfree i j (Finset.mem_Ioi.mp hj), zero_mul]

private lemma energies_dilation_subset (sys : Matter N) (hfree : ∀ i j, i < j → sys.coupling i j = 0)
    (D : Set E3) (S a : ℝ) (ha : 0 < a) :
    (a ^ 2) • energies .nonrelativistic sys D S ⊆ energies .nonrelativistic sys (a⁻¹ • D) S := by
  intro x hx
  rcases Set.mem_smul_set.mp hx with ⟨e, he, rfl⟩
  rcases he with ⟨ϱ, K, U, hϱ, hS, hE, rfl⟩
  have hU0 : U = 0 := coulomb_eq_zero sys hfree ϱ U hE.2
  obtain ⟨Kf, _, hstep, _, _, _, hnr⟩ := state_curve .nonrelativistic sys D ϱ hϱ K U hE
  obtain ⟨_, hKf⟩ := hnr rfl
  obtain ⟨hϱ', hE'⟩ := hstep a ha
  refine ⟨strainState (a⁻¹ • 1) ϱ, Kf a, a * U, hϱ', ?_, hE', ?_⟩
  · rwa [entropy_strain]
  · rw [smul_eq_mul, hKf a ha, hU0]
    ring

private lemma energies_dilation (sys : Matter N) (hfree : ∀ i j, i < j → sys.coupling i j = 0)
    (D : Set E3) (S a : ℝ) (ha : 0 < a) :
    energies .nonrelativistic sys (a⁻¹ • D) S = (a ^ 2) • energies .nonrelativistic sys D S := by
  apply Set.Subset.antisymm
  · intro e he
    have hsub := energies_dilation_subset sys hfree (a⁻¹ • D) S a⁻¹ (inv_pos.mpr ha)
    have hD : (a⁻¹)⁻¹ • (a⁻¹ • D) = D := by
      rw [inv_inv, smul_smul, mul_inv_cancel₀ ha.ne', one_smul ℝ]
    rw [hD] at hsub
    have hmem : a⁻¹ ^ 2 • e ∈ energies .nonrelativistic sys D S :=
      hsub (Set.smul_mem_smul_set he)
    refine Set.mem_smul_set.mpr ⟨a⁻¹ ^ 2 • e, hmem, ?_⟩
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_smul ℝ]
  · exact energies_dilation_subset sys hfree D S a ha

theorem prove_ideal_gas_curve (sys : Matter N) (Ω : Set E3) (hΩ : IsOpen Ω) (hbd : Bornology.IsBounded Ω) (hvol : volume Ω = 1)
    (hfree : ∀ i j, i < j → sys.coupling i j = 0) (S : ℝ) :
    (∀ V, 0 < V → energy .nonrelativistic sys Ω S V = energy .nonrelativistic sys Ω S 1 * V ^ (-(2 / 3) : ℝ)) ∧
      ∀ V, 0 < V → bulkModulus (energy .nonrelativistic sys Ω S) V =
        2 * pressure (energy .nonrelativistic sys Ω S) V - 2 / 9 * (energy .nonrelativistic sys Ω S V / V) := by
  have hscale : ∀ V, 0 < V → energy .nonrelativistic sys Ω S V = energy .nonrelativistic sys Ω S 1 * V ^ (-(2 / 3) : ℝ) := by
    intro V hV
    have hL : 0 < V ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hV (1 / 3)
    have hL2 : (V ^ (1 / 3 : ℝ))⁻¹ ^ 2 = V ^ (-(2 / 3) : ℝ) := by
      rw [inv_pow, ← Real.rpow_two (V ^ (1 / 3 : ℝ)), ← Real.rpow_mul hV.le, ← Real.rpow_neg hV.le]
      congr 1
      norm_num
    have hset : energies .nonrelativistic sys (V ^ (1 / 3 : ℝ) • Ω) S =
        (V ^ (-(2 / 3) : ℝ)) • energies .nonrelativistic sys Ω S := by
      have h := energies_dilation sys hfree Ω S (V ^ (1 / 3 : ℝ))⁻¹ (inv_pos.mpr hL)
      rwa [inv_inv, hL2] at h
    have hE1 : energy .nonrelativistic sys Ω S 1 = sInf (energies .nonrelativistic sys Ω S) := by
      rw [energy, Real.one_rpow, one_smul ℝ]
    rw [energy, hset, Real.sInf_smul_of_nonneg (Real.rpow_nonneg hV.le (-(2 / 3))), hE1, smul_eq_mul, mul_comm]
  refine ⟨hscale, fun V hV ↦ ?_⟩
  set A := energy .nonrelativistic sys Ω S 1
  have hP_eq : ∀ W, 0 < W →
      pressure (energy .nonrelativistic sys Ω S) W = pressure (fun U : ℝ ↦ A * U ^ (-(2 / 3) : ℝ)) W := by
    intro W hW
    have hEW : energy .nonrelativistic sys Ω S =ᶠ[𝓝 W] fun U : ℝ ↦ A * U ^ (-(2 / 3) : ℝ) := by
      filter_upwards [Ioi_mem_nhds hW] with U hU
      exact hscale U hU
    rw [pressure, pressure, hEW.deriv_eq]
  have hP_ev : pressure (energy .nonrelativistic sys Ω S) =ᶠ[𝓝 V]
      pressure (fun U : ℝ ↦ A * U ^ (-(2 / 3) : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hV] with W hW
    exact hP_eq W hW
  have hB_eq : bulkModulus (energy .nonrelativistic sys Ω S) V =
      bulkModulus (fun U : ℝ ↦ A * U ^ (-(2 / 3) : ℝ)) V := by
    rw [bulkModulus, bulkModulus, hP_ev.deriv_eq]
  rw [hB_eq, hP_eq V hV, hscale V hV,
    bulkModulus_rpow A (-(2 / 3)) V hV, pressure_rpow A (-(2 / 3)) V hV,
    Real.rpow_sub hV, Real.rpow_one]
  ring

end StiffnessLimit
